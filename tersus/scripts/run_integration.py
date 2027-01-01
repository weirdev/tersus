#!/usr/bin/env python3
"""Run the native integration suites in CI order, one CI bucket at a time."""

import argparse
import os
import shlex
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[1]


class Suite(NamedTuple):
    name: str
    argv: list[str]
    expect_zero_line: bool = False
    expect_marker: str | None = None


class Lane(NamedTuple):
    workers: int
    suites: list[Suite]


class Bucket(NamedTuple):
    name: str
    lanes: list[Lane]
    warm_proof: bool = False


def manifest(compiler):
    mir = ('data', 'mir', 'compiler')

    def native(name, packages=(), args=(), *, checked=True, opt=True, entry_finish=False, expect_marker=None):
        argv = [compiler]
        if opt:
            argv.append('-O1')
        for package in packages:
            path = {'compiler': ROOT / 'compiler', 'testrun': ROOT / 'tools/test'}.get(
                package, ROOT / 'lib' / package)
            argv.extend(['--package-root', f'{package}={path}'])
        if checked:
            argv.append('--freestanding-checked')
        argv.extend(['run', f'tests/integration/{name}.tersus', *args])
        # `run` prints a normal Int return; rtEntryFinish exits with it instead.
        return Suite(
            name + (':checked' if checked else ':fast'),
            argv,
            expect_zero_line=not entry_finish,
            expect_marker=expect_marker,
        )

    def both(name, checked_args=(), fast_args=(), *, entry_finish=False):
        return (native(name, args=checked_args, entry_finish=entry_finish),
                native(name, args=fast_args, checked=False, opt=False, entry_finish=entry_finish))

    def python(name, *, env=()):
        argv = ['env', *env] if env else []
        return Suite(name, [*argv, 'python3', f'tests/integration/{name}.py', compiler])

    def patterns(part):
        return Suite(f'flat-patterns-{part}', [
            'bash', 'scripts/check-flat-pattern-integration.sh', f'--part={part}', compiler,
        ])

    # Lanes run concurrently; each lane runs its suites in order.
    return [
        Bucket('integration-heavy-a', [
            Lane(4, [
                native('mir_passes_and_cli', mir, entry_finish=True),
                python('check_pack_origins'),
            ]),
        ]),
        Bucket('integration-heavy-b1', [
            Lane(2, [
                python('native_declarations'),
                python('opt_replay'),
                python('counted_loops'),
                Suite('hrtb-pr1', ['bash', 'scripts/check-hrtb-pr1.sh', compiler]),
                Suite('hrtb-pr2', ['bash', 'scripts/check-hrtb-pr2.sh', compiler]),
            ]),
            Lane(2, [
                native('selected_imports', mir, checked=False, entry_finish=True),
            ]),
        ]),
        Bucket('integration-heavy-b2', [
            Lane(4, [native('mir_passes_cli_subproc', mir, entry_finish=True)]),
        ]),
        Bucket('integration-proof-helper', [
            Lane(1, [
                python('validation_sites'),
                python('proofedit_overlay'),
                native('parser_unicode', ('data', 'parser'), entry_finish=True),
                python('formatter_cli'),
                python('check_format'),
                Suite('unit', ['env', 'TERSUS_INTEGRATION_WORKER_ACTIVE=1', compiler, '--freestanding-checked', 'test', '--unit']),
                Suite('test_ir_coverage', ['env', f'TERSUS_BIN={compiler}', 'python3', '-B', 'scripts/testing/test_ir_coverage.py']),
                Suite('test_mutations', ['python3', '-B', 'scripts/testing/test_mutations.py']),
                Suite('mutation_baselines', [
                    'python3', '-B', 'scripts/testing/mutations.py', '--compiler', compiler, '--baseline', 'cli_flags',
                ]),
                Suite('differential_backends', ['python3', '-B', 'scripts/testing/differential.py', compiler, '--suite', 'backends']),
                Suite('differential_codec', ['python3', '-B', 'scripts/testing/differential.py', compiler, '--suite', 'codec']),
            ]),
            Lane(1, [
                python('proof_entry_provenance'),
                python('proof_helper'),
                native('elf_audit_test', ('compiler',), entry_finish=True),
                python('direct_loop_guards'),
                python('clone_elision'),
                python('owned_row_keys'),
                python('worker_wire'),
                Suite('unit-data', [
                    'env', 'TERSUS_INTEGRATION_WORKER_ACTIVE=1', compiler, '--freestanding-checked', 'test', '--unit',
                    'lib/data/validator/verdict.tersus',
                    'lib/data/validator/decimal.tersus',
                    'lib/data/pathnames/pathnames.tersus',
                    'lib/data/patternkeys/patternkeys.tersus',
                    'lib/data/meta/meta.tersus',
                ]),
            ]),
            # Part C inherits four workers for setup, then runs D3 with two.
            Lane(4, [patterns('c')]),
        ], warm_proof=True),
        Bucket('integration-proof-cache', [
            Lane(2, [
                python('proof_program_cache'),
                python('ghost_validation_modes'),
                python('validation_state_local_laws'),
                native('parallel_passes_regression'),
                native('property_models'),
                *both('inproc_workers'),
                *both('os_linux_freestanding'),
                native('failure_workers', mir),
            ]),
            Lane(2, [
                native('native_interfaces', mir, checked=False, entry_finish=True),
                native('native_lib_build', mir, checked=False, entry_finish=True),
            ]),
        ]),
        Bucket('integration-patterns-a', [
            Lane(2, [
                patterns('a'),
                Suite('impl-headers', ['bash', 'scripts/check-impl-header-integration.sh', compiler]),
            ]),
            Lane(2, [
                native('d2a_partition_stripe', mir, expect_marker='D2A_PARTITION_STRIPE_OK'),
                *both('native_threads'),
            ]),
        ]),
        Bucket('integration-patterns-b1', [
            Lane(2, [
                patterns('b1'),
                python('profile_build', env=('TERSUS_THINLTO_JOBS=2',)),
                python('profile_entry', env=('TERSUS_THINLTO_JOBS=2',)),
            ]),
            Lane(2, [
                native('mir_passes_and_cli_p2', mir, entry_finish=True),
                python('alloc_attribution'),
                Suite('validator_observation_launcher', [
                    'bash', 'tests/integration/check_validator_observation_launcher.sh',
                    compiler, str(ROOT), os.environ.get('RUNNER_TEMP') or tempfile.gettempdir(),
                ]),
                Suite('loop_observation', [
                    'python3', '-O', 'tests/integration/loop_observation.py',
                    compiler, str(ROOT), os.environ.get('RUNNER_TEMP') or tempfile.gettempdir(),
                ]),
            ]),
        ]),
        Bucket('integration-patterns-b2', [
            Lane(2, [
                patterns('b2b'),
                python('native_build_options', env=('TERSUS_THINLTO_JOBS=2',)),
            ]),
            Lane(2, [
                Suite('check_max_flow_certificate', ['bash', 'tests/integration/check_max_flow_certificate.sh', compiler]),
                python('source_fixtures'),
                python('protected_payloads'),
                native('protected_payload_units', ('data', 'mir'), entry_finish=True),
                Suite('unit-parser-fmt', [
                    'env', 'TERSUS_INTEGRATION_WORKER_ACTIVE=1', compiler,
                    '--package-root', f'data={ROOT / "lib/data"}',
                    '--freestanding-checked', 'test', '--unit',
                    'lib/parser/format/conditionals.tersus',
                    'lib/parser/format/contracts.tersus',
                    'lib/parser/format/headers.tersus',
                    'lib/parser/format/imports.tersus',
                    'lib/parser/format/lists.tersus',
                    'lib/parser/format/marker.tersus',
                ]),
            ]),
        ]),
        Bucket('integration-runtime-a', [
            Lane(2, [
                native('worker_pack_origins', mir, (compiler,), entry_finish=True),
                Suite('raw-task-source', ['python3', 'scripts/update_raw_task_source.py', '--check']),
                python('test_supervisor'),
            ]),
            Lane(2, [
                native('cache_and_seed_refusal', ('compiler',), entry_finish=True),
                python('failure_stages'),
                python('test_reports'),
                native('test_schedule', ('testrun',)),
                Suite('test_weights', ['python3', 'tests/integration/test_weights.py']),
                Suite('test_integration_worker', ['python3', '-B', 'scripts/test_integration_worker.py']),
                python('layout_offsets_step1'),
                Suite('unit-parser-core', [
                    'env', 'TERSUS_INTEGRATION_WORKER_ACTIVE=1', compiler,
                    '--package-root', f'data={ROOT / "lib/data"}',
                    '--freestanding-checked', 'test', '--unit',
                    'lib/parser/lexer/lexer.tersus',
                    'lib/parser/marker/marker.tersus',
                    'lib/parser/format/source.tersus',
                    'lib/parser/format/formatter.tersus',
                ]),
            ]),
        ]),
        Bucket('integration-runtime-b', [
            Lane(2, [
                *both('process_freestanding', entry_finish=True),
                *both('timers_freestanding'),
                native('freestanding_sys', entry_finish=True),
                native('fs_freestanding'),
                *both('env_time_freestanding', ('alpha', '', 'beta'), ('one', 'two')),
                native('pool_freestanding'),
                native('thread_launch_failure'),
                python('thread_launch_ir'),
                native('positioned_io_freestanding', expect_marker='POSITIONED_IO_OK'),
                Suite('owned-blocking', ['bash', 'scripts/check-owned-blocking-integration.sh', compiler]),
                native('async_fs_freestanding', expect_marker='ASYNC_FS_FREESTANDING_OK'),
                Suite('async_file_copy_cli', ['bash', 'tests/integration/async_file_copy_cli.sh', compiler]),
                *both('os_threads'),
                native('os_threads_posix', checked=False, opt=False),
                native('io_pool_teardown'),
                *both('io_pool_teardown_posix'),
            ]),
            Lane(2, [
                Suite('check-alloc', ['python3', 'scripts/perf_guard.py', 'check-alloc', compiler]),
                python('test_selection'),
                *both('mt_alloc_cache'),
                *both('alloc_reclaim_freestanding', entry_finish=True),
                patterns('b2a'),
            ]),
        ]),
    ]


def select(buckets, bucket_name, names):
    if bucket_name is not None:
        buckets = [b for b in buckets if b.name == bucket_name]
        if not buckets:
            raise ValueError(f'unknown bucket: {bucket_name}')
    available = {s.name for b in buckets for lane in b.lanes for s in lane.suites}
    missing = set(names) - available - {name.partition(':')[0] for name in available}
    if missing:
        raise ValueError('unknown suite in selection: ' + ', '.join(sorted(missing)))

    result = []
    for bucket in buckets:
        if not 1 <= len(bucket.lanes) <= 3 or not all(lane.suites for lane in bucket.lanes):
            raise ValueError(f'{bucket.name}: expected one to three nonempty lanes')
        # Preserve CI lane numbers and worker counts even for a single selected suite.
        lanes = []
        for lane in bucket.lanes:
            suites = [s for s in lane.suites if not names or s.name in names or s.name.partition(':')[0] in names]
            lanes.append(Lane(lane.workers, suites))
        if any(lane.suites for lane in lanes):
            result.append(bucket._replace(lanes=lanes))
    return result


def replay_stdout(source, output, *, expect_marker=None):
    if expect_marker is not None:
        expected = f'{expect_marker}\n0\n'.encode()
        seen = bytearray()
        overflow = False
        while chunk := source.read1(65536):
            output.write(chunk)
            output.flush()
            if not overflow:
                if len(seen) + len(chunk) > len(expected):
                    overflow = True
                else:
                    seen.extend(chunk)
        return not overflow and bytes(seen) == expected
    # Only the last three bytes are needed to distinguish a line of its own from e.g. 10.
    tail = b''
    while chunk := source.read1(65536):
        output.write(chunk)
        output.flush()
        tail = (tail + chunk)[-3:]
    last = tail.removesuffix(b'\n')
    return last == b'0' or last.endswith(b'\n0')


def invoke(argv, env, log=None, *, quiet=False, expect_zero_line=False, expect_marker=None):
    print('+', shlex.join(argv), file=log, flush=True)
    stdout = subprocess.DEVNULL if quiet else log
    check_stdout = expect_zero_line or expect_marker is not None
    try:
        with subprocess.Popen(
            argv, cwd=ROOT, env=env,
            stdin=subprocess.DEVNULL if log else None,
            stdout=subprocess.PIPE if check_stdout else stdout,
            stderr=log,
        ) as child:
            valid = not check_stdout or replay_stdout(
                child.stdout, (log or sys.stdout).buffer, expect_marker=expect_marker)
            status = child.wait()
    except OSError as exc:
        print(f'{argv[0]}: {exc}', file=log or sys.stderr, flush=True)
        return 1
    if not status and not valid:
        msg = (f'Expected stdout to be exactly {expect_marker!r} followed by 0'
               if expect_marker is not None
               else 'Expected final stdout line to be exactly 0')
        print(msg, file=log or sys.stderr, flush=True)
        return 1
    return status


def run_lane(lane, env, log=None):
    env = dict(env, TERSUS_VAL_WORKERS=str(lane.workers))
    for suite in lane.suites:
        status = invoke(
            suite.argv, env, log,
            expect_zero_line=suite.expect_zero_line,
            expect_marker=suite.expect_marker,
        )
        if status:
            print(f'FAILED: {suite.name} (status {status})', file=log or sys.stderr, flush=True)
            return status
    return 0


def run_bucket(bucket, compiler, env):
    status = invoke([compiler, 'check', 'examples/hello.tersus'], env)
    if status:
        return status
    if bucket.warm_proof:
        # Build the diagnostic validator once at four workers before starting the lanes.
        status = invoke([compiler, 'proof', 'explain', 'examples/hello.tersus', '--at', '7:1', '--json'],
                        env, quiet=True)
        if status:
            return status

    count = len(bucket.lanes)
    if count == 1:
        return run_lane(bucket.lanes[0], env)

    # Keep logs on disk, even on failure, and replay them in manifest order.
    with ExitStack() as stack:
        logs = [stack.enter_context(tempfile.TemporaryFile('w+')) for _ in bucket.lanes]
        with ThreadPoolExecutor(max_workers=count) as pool:
            jobs = [pool.submit(run_lane, lane, env, log) for lane, log in zip(bucket.lanes, logs)]
        for i, log in enumerate(logs, 1):
            print(f'=== {bucket.name} bucket {i}/{count} ===', flush=True)
            log.seek(0)
            shutil.copyfileobj(log.buffer, sys.stdout.buffer)
        return int(any(job.result() for job in jobs))


class Once(argparse.Action):
    def __call__(self, parser, namespace, values, option_string=None):
        if getattr(namespace, self.dest) is not None:
            raise argparse.ArgumentError(self, 'may only be specified once')
        if not values.strip():
            raise argparse.ArgumentError(self, 'must not be blank')
        setattr(namespace, self.dest, values)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--compiler', action=Once, help='compiler path (default: ./tersus in tersus/)')
    parser.add_argument('--bucket', action=Once, help='restrict to one CI matrix shard')
    parser.add_argument('--list', action='store_true', help='show selected suites and commands without running')
    parser.add_argument('suites', nargs='*', help='exact names; omit :checked or :fast to run all variants')
    args = parser.parse_args()
    compiler = str(Path(args.compiler).resolve()) if args.compiler else './tersus'
    try:
        buckets = select(manifest(compiler), args.bucket, args.suites)
    except ValueError as exc:
        parser.error(str(exc))

    if args.list:
        for bucket in buckets:
            for i, lane in enumerate(bucket.lanes, 1):
                for suite in lane.suites:
                    print(bucket.name, f'lane={i}', f'workers={lane.workers}', suite.name, shlex.join(suite.argv))
        return 0

    env = dict(os.environ, TERSUS_ROOT=str(ROOT), TERSUS_BIN=str(ROOT / compiler), TERSUS_VAL_WORKERS='4')
    # Python suites, including those started by shell wrappers, use assert as a gate.
    env.pop('PYTHONOPTIMIZE', None)
    for bucket in buckets:
        print(f'=== {bucket.name} ===', flush=True)
        status = run_bucket(bucket, compiler, env)
        if status:
            return status if status > 0 else 128 - status
    return 0


if __name__ == '__main__':
    sys.exit(main())
