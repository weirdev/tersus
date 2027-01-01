"""Check CI coverage and exercise the integration runner without a compiler."""

import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch

import run_integration as runner


class ManifestTest(unittest.TestCase):
    def setUp(self):
        self.buckets = runner.manifest('./tersus')
        self.suites = [s for b in self.buckets for lane in b.lanes for s in lane.suites]

    def test_ci_buckets(self):
        workflow = (runner.ROOT.parent / '.github/workflows/ci.yml').read_text()
        # Both corpus plans must cover every shard with the same numeric matrix.
        matrix, = re.findall(r'^\s*shard: (\[.*\])$', workflow, re.MULTILINE)
        runners = json.loads(matrix)
        self.assertEqual(runners, list(range(1, 8)))
        count = len(runners)
        self.assertIn('--shard "${{ matrix.shard }}/%d" -j 4 --weights' % count, workflow)
        self.assertEqual(workflow.count('for i in 0 1 2 3; do'), 2)  # launch and log
        self.assertEqual(workflow.count('sub=$(( ${{ matrix.shard }} + i * %d ))' % count), 2)
        self.assertIn('--shard "${sub}/%d" tests/corpus' % (4 * count), workflow)

        shards = re.findall(r'^\s*- shard: (integration-\S+)$', workflow, re.MULTILINE)
        self.assertEqual([b.name for b in self.buckets], shards)
        self.assertEqual(len(shards), len(set(shards)))
        corpus_match = re.search(r'^\s*shard:\s*\[([^\]]+)\]', workflow, re.MULTILINE)
        self.assertIsNotNone(corpus_match)
        corpus_shards = [s.strip() for s in corpus_match.group(1).split(',') if s.strip()]
        bootstrap_units = len(re.findall(r'^\s*- unit:\s+\S+$', workflow, re.MULTILINE))
        # GitHub Actions concurrency cap is 20 runners; exceeding it adds multi-minute queue stalls.
        self.assertLessEqual(
            len(corpus_shards) + len(shards) + bootstrap_units, 20,
            f'post-prepare CI runner cap exceeded: {len(corpus_shards)} corpus + {len(shards)} integration + {bootstrap_units} bootstrap > 20',
        )
        parallel = {
            'integration-heavy-b1': [2, 2],
            'integration-proof-helper': [1, 1, 4],
            'integration-proof-cache': [2, 2],
            'integration-patterns-a': [2, 2],
            'integration-patterns-b1': [2, 2], 'integration-patterns-b2': [2, 2],
            'integration-runtime-a': [2, 2], 'integration-runtime-b': [2, 2],
        }
        self.assertEqual([b.name for b in self.buckets if b.warm_proof], ['integration-proof-helper'])
        for bucket in self.buckets:
            self.assertTrue(all(lane.suites for lane in bucket.lanes), bucket.name)
            self.assertEqual([lane.workers for lane in bucket.lanes], parallel.get(bucket.name, [4]), bucket.name)
        self.assertEqual(len(self.suites), len({s.name for s in self.suites}))
        self.assertEqual(len(self.suites), len({tuple(s.argv) for s in self.suites}))

    def test_every_integration_file_has_an_owner(self):
        direct = {Path(arg).name for s in self.suites for arg in s.argv
                  if arg.startswith('tests/integration/')}
        delegated = set()
        for script in ('scripts/check-flat-pattern-integration.sh',
                       'scripts/check-owned-blocking-integration.sh',
                       'scripts/check-impl-header-integration.sh',
                       'scripts/check-hrtb-pr1.sh',
                       'scripts/check-hrtb-pr2.sh'):
            shell = (runner.ROOT / script).read_text()
            delegated.update(re.findall(r'tests/integration/([\w.]+)(?![\w./])', shell))
        helpers = {
            'alloc_attribution.tersus', 'inspect_direct_guard.tersus',
            'proofedit_overlay.tersus', 'loop_exit_readback.tersus', 'counted_loops.tersus',
            'validation_state_local_laws.tersus',
        }
        manual = {
            'f0_lower_arena.tersus', 'f0_lower_arena.expected.mir',  # check-f0-lower-arena.sh
            'impl_header_context.tersus',  # check-impl-header-integration.sh --with-context (compiles full lib/elaborate)
            'out_serializer.tersus',  # check-out-serializer.sh (compiles full lib/elaborate)
            'hrtb_elaborate_pr1.tersus',  # check-hrtb-pr1.sh --with-elaborate (compiles full lib/elaborate)
            'hrtb_proof_engine_pr2.tersus',  # check-hrtb-pr2.sh --with-elaborate (compiles full lib/elaborate)
            'handoff_spawn_failure.py',  # strace/prlimit on an already-built MIR fixture
            # check-formatter-integration.sh (offline unit fixtures; CI keeps formatter_cli.py)
            'formatter_trivia.tersus', 'formatter_imports.tersus', 'formatter_contracts.tersus',
            'formatter_headers.tersus', 'formatter_lists.tersus', 'formatter_conditionals.tersus',
            'formatter_marker.tersus', 'formatter_source.tersus',
        }
        delegated -= manual
        files = {p.name for p in (runner.ROOT / 'tests/integration').iterdir() if p.is_file()}
        self.assertEqual(files, direct | delegated | helpers | manual)
        self.assertTrue(direct.isdisjoint(delegated | helpers | manual))
        parts = [s.argv[2] for s in self.suites if s.argv[1] == 'scripts/check-flat-pattern-integration.sh']
        self.assertEqual(parts, ['--part=c', '--part=a', '--part=b1', '--part=b2b', '--part=b2a'])

    def test_parallel_lanes_and_checks(self):
        buckets = {b.name: b for b in self.buckets}
        heavy_a = buckets['integration-heavy-a']
        heavy_b1 = buckets['integration-heavy-b1']
        heavy_b2 = buckets['integration-heavy-b2']
        proof_cache = buckets['integration-proof-cache']
        patterns_b2 = buckets['integration-patterns-b2']
        runtime_a = buckets['integration-runtime-a']
        runtime_b = buckets['integration-runtime-b']
        patterns_b1 = buckets['integration-patterns-b1']
        prof_suites = patterns_b1.lanes[0].suites[1:]
        self.assertEqual([s.name for s in prof_suites], ['profile_build', 'profile_entry'])
        for suite in prof_suites:
            self.assertEqual(suite.argv, [
                'env', 'TERSUS_THINLTO_JOBS=2', 'python3', f'tests/integration/{suite.name}.py', './tersus',
            ])
        self.assertEqual([[s.name for s in lane.suites] for lane in heavy_a.lanes], [
            ['mir_passes_and_cli:checked', 'check_pack_origins'],
        ])
        self.assertEqual([[s.name for s in lane.suites] for lane in patterns_b1.lanes], [
            ['flat-patterns-b1', 'profile_build', 'profile_entry'],
            ['mir_passes_and_cli_p2:checked', 'alloc_attribution',
             'validator_observation_launcher', 'loop_observation'],
        ])
        self.assertEqual([s.name for s in heavy_b1.lanes[0].suites],
                         ['native_declarations', 'opt_replay', 'counted_loops', 'hrtb-pr1', 'hrtb-pr2'])
        self.assertEqual([s.name for s in heavy_b1.lanes[1].suites],
                         ['selected_imports:fast'])
        self.assertEqual([[s.name for s in lane.suites] for lane in heavy_b2.lanes], [
            ['mir_passes_cli_subproc:checked'],
        ])
        proof_helper = buckets['integration-proof-helper']
        self.assertEqual([s.name for s in proof_helper.lanes[0].suites], [
            'validation_sites', 'proofedit_overlay', 'parser_unicode:checked', 'formatter_cli', 'check_format',
            'unit', 'test_ir_coverage', 'test_mutations', 'mutation_baselines',
            'differential_backends', 'differential_codec',
        ])
        self.assertEqual([s.name for s in proof_helper.lanes[1].suites], [
            'proof_entry_provenance', 'proof_helper', 'elf_audit_test:checked',
            'direct_loop_guards', 'clone_elision', 'owned_row_keys', 'worker_wire',
        ])
        self.assertEqual([[s.name for s in lane.suites] for lane in proof_cache.lanes], [
            ['proof_program_cache', 'ghost_validation_modes', 'validation_state_local_laws',
             'parallel_passes_regression:checked', 'property_models:checked',
             'inproc_workers:checked', 'inproc_workers:fast',
             'os_linux_freestanding:checked', 'os_linux_freestanding:fast',
             'failure_workers:checked'],
            ['native_interfaces:fast', 'native_lib_build:fast', 'unit-validation-b'],
        ])
        patterns_a = buckets['integration-patterns-a']
        self.assertEqual([[s.name for s in lane.suites] for lane in patterns_a.lanes], [
            ['flat-patterns-a', 'impl-headers'],
            ['d2a_partition_stripe:checked', 'native_threads:checked', 'native_threads:fast', 'unit-mir'],
        ])
        self.assertEqual([[s.name for s in lane.suites] for lane in patterns_b2.lanes], [
            ['flat-patterns-b2b', 'native_build_options'],
            ['check_max_flow_certificate', 'source_fixtures', 'protected_payloads', 'protected_payload_units:checked', 'unit-validation-a'],
        ])
        self.assertEqual(patterns_b2.lanes[0].suites[-1].argv, [
            'env', 'TERSUS_THINLTO_JOBS=2', 'python3', 'tests/integration/native_build_options.py', './tersus',
        ])
        self.assertEqual([[s.name for s in lane.suites] for lane in runtime_a.lanes], [
            ['worker_pack_origins:checked', 'raw-task-source', 'test_supervisor'],
            ['cache_and_seed_refusal:checked', 'failure_stages', 'test_reports', 'test_schedule:checked',
             'test_weights', 'test_integration_worker', 'layout_offsets_step1'],
        ])
        self.assertEqual(runtime_a.lanes[0].suites[1].argv[1:], ['scripts/update_raw_task_source.py', '--check'])
        self.assertEqual([s.name for s in runtime_b.lanes[0].suites[-2:]],
                         ['io_pool_teardown_posix:checked', 'io_pool_teardown_posix:fast'])
        self.assertEqual(runtime_b.lanes[1].suites[0].argv[1:3], ['scripts/perf_guard.py', 'check-alloc'])
        self.assertEqual([s.name for s in runtime_b.lanes[1].suites[-2:]],
                         ['alloc_reclaim_freestanding:fast', 'flat-patterns-b2a'])

    def test_ci_latency_guardrails(self):
        # 1. No CI-default integration suite may pass --with-* or compile full lib/elaborate unconditionally.
        for s in self.suites:
            self.assertFalse(
                any(a.startswith('--with-') for a in s.argv),
                f'{s.name} passes opt-in --with-* flag in CI: {s.argv}',
            )
        scripts = sorted({
            arg for s in self.suites for arg in s.argv
            if arg.endswith('.sh') and (runner.ROOT / arg).is_file()
        })
        for script in scripts:
            lines = (runner.ROOT / script).read_text().splitlines()
            in_opt_in = False
            for lineno, raw in enumerate(lines, 1):
                stripped = raw.strip()
                if stripped.startswith('#'):
                    continue
                if re.match(r'^if\b.*\$with_[a-z0-9_]+', stripped):
                    in_opt_in = True
                elif stripped == 'fi':
                    in_opt_in = False
                if ('lib/elaborate' in stripped or 'elaborate.tersus' in stripped) and not in_opt_in:
                    self.fail(
                        f'{script}:{lineno} references lib/elaborate outside an opt-in `if [[ $with_* ]]` block '
                        f'(duplicates full frontend F1 on every PR): {stripped}'
                    )
        # 2. Prevent bucket/lane pile-ups: <= 32 suites per bucket, <= 1 checked & <= 2 fast compiler+MIR builds per lane.
        for bucket in self.buckets:
            total = sum(len(lane.suites) for lane in bucket.lanes)
            self.assertLessEqual(
                total, 32,
                f'{bucket.name} has {total} suites (> 32); rebalance across lighter buckets',
            )
            for idx, lane in enumerate(bucket.lanes):
                mir_builds = [
                    s for s in lane.suites
                    if any(a.startswith('mir=') for a in s.argv)
                    and any(a.startswith('compiler=') for a in s.argv)
                ]
                heavy_checked = [s.name for s in mir_builds if '--freestanding-checked' in s.argv]
                heavy_fast = [s.name for s in mir_builds if '--freestanding-checked' not in s.argv]
                self.assertLessEqual(
                    len(heavy_checked), 1,
                    f'{bucket.name} lane {idx + 1} stacks {len(heavy_checked)} checked compiler+MIR builds: {heavy_checked}',
                )
                self.assertLessEqual(
                    len(heavy_fast), 2,
                    f'{bucket.name} lane {idx + 1} stacks {len(heavy_fast)} fast compiler+MIR builds: {heavy_fast}',
                )
        # 3. Prevent single-case corpus shard skew: every CASE in tests/corpus/*.tests must be <= 2,000 lines.
        oversized = []
        for path in sorted((runner.ROOT / 'tests/corpus').glob('*.tests')):
            lines = path.read_text(encoding='utf-8', errors='replace').splitlines()
            starts = [i for i, l in enumerate(lines) if l.startswith('CASE ')]
            starts.append(len(lines))
            for a, b in zip(starts, starts[1:]):
                if b - a > 2000:
                    oversized.append((b - a, path.name, lines[a]))
        self.assertEqual(
            oversized, [],
            f'Oversized corpus CASE (>2000 lines) skews 1-worker shards; move to a dedicated integration test: {oversized}',
        )

    def test_selection_uses_requested_compiler_in_runtime_bucket(self):
        compiler = '/tmp/alternate compiler'
        bucket, = runner.select(runner.manifest(compiler), 'integration-runtime-b', ['test_selection'])
        suite, = [s for lane in bucket.lanes for s in lane.suites]
        self.assertEqual(suite.argv, ['python3', 'tests/integration/test_selection.py', compiler])

    def test_supervisor_commands(self):
        compiler = '/tmp/alternate compiler'
        names = ['test_supervisor', 'test_reports', 'test_schedule', 'test_weights', 'test_integration_worker']
        bucket, = runner.select(runner.manifest(compiler), 'integration-runtime-a', names)
        self.assertEqual([s.argv for lane in bucket.lanes for s in lane.suites], [
            ['python3', 'tests/integration/test_supervisor.py', compiler],
            ['python3', 'tests/integration/test_reports.py', compiler],
            [compiler, '-O1', '--package-root', f'testrun={runner.ROOT}/tools/test',
             '--freestanding-checked', 'run', 'tests/integration/test_schedule.tersus'],
            ['python3', 'tests/integration/test_weights.py'],
            ['python3', '-B', 'scripts/test_integration_worker.py'],
        ])

    def test_unit_and_testing_commands_use_requested_compiler(self):
        compiler = '/tmp/alternate compiler'
        names = ['unit', 'test_ir_coverage', 'test_mutations', 'mutation_baselines',
                 'differential_backends', 'differential_codec']
        bucket, = runner.select(runner.manifest(compiler), 'integration-proof-helper', names)
        self.assertEqual([s.argv for lane in bucket.lanes for s in lane.suites], [
            ['env', 'TERSUS_INTEGRATION_WORKER_ACTIVE=1', compiler, '--freestanding-checked', 'test', '--unit'],
            ['env', f'TERSUS_BIN={compiler}', 'python3', '-B', 'scripts/testing/test_ir_coverage.py'],
            ['python3', '-B', 'scripts/testing/test_mutations.py'],
            ['python3', '-B', 'scripts/testing/mutations.py', '--compiler', compiler, '--baseline', 'cli_flags'],
            ['python3', '-B', 'scripts/testing/differential.py', compiler, '--suite', 'backends'],
            ['python3', '-B', 'scripts/testing/differential.py', compiler, '--suite', 'codec'],
        ])

    def test_package_unit_suites_use_requested_compiler_and_roots(self):
        compiler = '/tmp/alternate compiler'
        b_va, = runner.select(runner.manifest(compiler), 'integration-patterns-b2', ['unit-validation-a'])
        s_va, = [s for lane in b_va.lanes for s in lane.suites]
        self.assertEqual(s_va.argv, [
            'env', 'TERSUS_INTEGRATION_WORKER_ACTIVE=1', compiler,
            '--package-root', f'data={runner.ROOT}/lib/data',
            '--package-root', f'validation={runner.ROOT}/lib/validation',
            '--freestanding-checked', 'test', '--unit',
            'lib/validation/valint.tersus',
            'lib/validation/differences.tersus',
            'lib/validation/floatFacts.tersus',
        ])
        b_vb, = runner.select(runner.manifest(compiler), 'integration-proof-cache', ['unit-validation-b'])
        s_vb, = [s for lane in b_vb.lanes for s in lane.suites]
        self.assertEqual(s_vb.argv, [
            'env', 'TERSUS_INTEGRATION_WORKER_ACTIVE=1', compiler,
            '--package-root', f'data={runner.ROOT}/lib/data',
            '--package-root', f'validation={runner.ROOT}/lib/validation',
            '--freestanding-checked', 'test', '--unit',
            'lib/validation/relations.tersus',
            'lib/validation/hull.tersus',
        ])
        b_mir, = runner.select(runner.manifest(compiler), 'integration-patterns-a', ['unit-mir'])
        s_mir, = [s for lane in b_mir.lanes for s in lane.suites]
        self.assertEqual(s_mir.argv, [
            'env', 'TERSUS_INTEGRATION_WORKER_ACTIVE=1', compiler,
            '--package-root', f'data={runner.ROOT}/lib/data',
            '--package-root', f'mir={runner.ROOT}/lib/mir',
            '--freestanding-checked', 'test', '--unit',
            'lib/mir/support/cfg.tersus',
        ])

    def test_checked_and_fast_variants(self):
        native = [s for s in self.suites if s.argv[0] == './tersus']
        checked = {s.name.split(':')[0] for s in native if '--freestanding-checked' in s.argv}
        fast = {s.name.split(':')[0] for s in native if '--freestanding-checked' not in s.argv}
        self.assertEqual(checked & fast, {
            'mt_alloc_cache', 'alloc_reclaim_freestanding', 'inproc_workers', 'os_linux_freestanding',
            'process_freestanding', 'timers_freestanding', 'env_time_freestanding',
            'os_threads', 'io_pool_teardown_posix', 'native_threads',
        })
        self.assertEqual(fast - checked, {'native_interfaces', 'selected_imports', 'native_lib_build', 'os_threads_posix'})
        for suite in native:
            self.assertEqual('-O1' in suite.argv,
                             suite.name.endswith(':checked') or suite.name in ('native_interfaces:fast', 'selected_imports:fast', 'native_lib_build:fast'))

    def test_result_contract_matches_each_fixture_entry(self):
        for suite in self.suites:
            if suite.argv[0] != './tersus':
                self.assertFalse(suite.expect_zero_line, suite.name)
                continue
            source = runner.ROOT / suite.argv[suite.argv.index('run') + 1]
            entry = source.read_text().rstrip().splitlines()[-1]
            if suite.expect_zero_line:
                self.assertRegex(entry, r'^return (0|rc|testAll\(\));$', suite.name)
            else:
                self.assertEqual(entry, 'rtEntryFinish(testAll());', suite.name)

    def test_parallel_failure_stops_only_its_lane(self):
        bucket, = runner.select(self.buckets, 'integration-proof-helper', [])
        barrier = threading.Barrier(3, timeout=5)
        calls = []

        def invoke(argv, env, log=None, *, quiet=False, expect_zero_line=False, expect_marker=None):
            name = argv[2] if argv[0] == 'bash' else Path(argv[1]).stem
            calls.append((name, env['TERSUS_VAL_WORKERS'], quiet))
            if log:
                print(name, file=log)
            if name in ('validation_sites', 'proof_entry_provenance', '--part=c'):
                barrier.wait()
            return 7 if name == 'validation_sites' else 0

        with patch.object(runner, 'invoke', invoke), io.TextIOWrapper(io.BytesIO()) as output:
            with redirect_stdout(output):
                status = runner.run_bucket(bucket, './tersus', {'TERSUS_VAL_WORKERS': '4'})
            output.flush()
            log = output.buffer.getvalue()
        self.assertNotEqual(status, 0)
        self.assertEqual(calls[:2], [('check', '4', False), ('proof', '4', True)])
        self.assertCountEqual(calls[2:], [
            ('validation_sites', '1', False), ('proof_entry_provenance', '1', False),
            ('proof_helper', '1', False), ('-O1', '1', False),
            ('direct_loop_guards', '1', False), ('clone_elision', '1', False),
            ('owned_row_keys', '1', False), ('worker_wire', '1', False), ('--part=c', '4', False),
        ])
        self.assertLess(log.index(b'FAILED: validation_sites'), log.index(b'proof_entry_provenance'))
        self.assertLess(log.index(b'proof_helper'), log.index(b'--part=c'))


class RunnerTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix='integration test ')
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        (self.root / 'scripts').mkdir()
        self.script = self.root / 'scripts/run_integration.py'
        shutil.copyfile(runner.__file__, self.script)
        self.compiler = self.root / 'fake compiler'
        self.compiler.write_text('''#!/usr/bin/env python3
import json, os, sys
with open('calls', 'a') as f:
    print(json.dumps([sys.argv[1:], os.environ['TERSUS_VAL_WORKERS'],
                      os.environ['TERSUS_ROOT'], os.environ['TERSUS_BIN']]), file=f)
if 'run' in sys.argv:
    sys.stdout.write(os.environ['FIXTURE_STDOUT'])
    sys.stderr.write(os.environ['FIXTURE_STDERR'])
if sys.argv[1] == os.environ.get('FAIL'):
    sys.exit(9)
''')
        self.compiler.chmod(0o755)

    def run_cli(self, *args, fail='', stdout='0\n', stderr='', use_fake=True):
        cmd = [sys.executable, str(self.script)]
        if use_fake:
            cmd.extend(['--compiler', str(self.compiler)])
        env = dict(os.environ, FAIL=fail, FIXTURE_STDOUT=stdout, FIXTURE_STDERR=stderr, PYTHONOPTIMIZE='1')
        return subprocess.run([*cmd, *args], env=env, capture_output=True, text=True, timeout=10)

    def calls(self):
        return [json.loads(line) for line in (self.root / 'calls').read_text().splitlines()]

    def test_list_and_invalid_selections_never_execute(self):
        listed = self.run_cli('--list', 'env_time_freestanding')
        self.assertEqual(listed.returncode, 0, listed.stderr)
        self.assertEqual(len(listed.stdout.splitlines()), 2)
        self.assertIn("alpha '' beta", listed.stdout)
        for args in [('--bucket', 'missing'), ('os_threads', 'typo'), ('os_threads:typo',),
                     ('--bucket', 'integration-heavy-a', 'os_threads')]:
            with self.subTest(args=args):
                result = self.run_cli(*args)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn('unknown', result.stderr)
        self.assertFalse((self.root / 'calls').exists())

    def test_blank_repeated_and_abbreviated_options_are_rejected(self):
        for args in [('--compiler', ''), ('--compiler= \t',),
                     ('--compiler', 'missing', '--compiler', str(self.compiler)),
                     ('--bucket=typo', '--bucket', 'integration-heavy-a'),
                     ('--comp', str(self.compiler)), ('--buck', 'integration-heavy-a'), ('--li',)]:
            with self.subTest(args=args):
                result = self.run_cli(*args, '--list', use_fake=False)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertFalse(result.stdout)

    def test_ordinary_return_requires_a_zero_line_on_stdout(self):
        for output in ('', 'OK\n', '0\n1\n', '10\n', '0 \n', '0\n\n'):
            with self.subTest(output=output):
                result = self.run_cli('pool_freestanding', stdout=output, stderr='0\n')
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertIn('Expected final stdout line', result.stdout)
                self.assertIn(output + 'Expected final stdout line', result.stdout)
        result = self.run_cli('os_threads:fast', stdout='message\n0\n', stderr='diagnostic\n')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('message\n0\n', result.stdout)
        self.assertIn('diagnostic\n', result.stdout)

    def test_checked_marker_requires_exact_marker_and_zero(self):
        for output in ('', '0\n', 'WRONG_OK\n0\n', 'prefix\nPOSITIONED_IO_OK\n0\n', 'POSITIONED_IO_OK\n0\n\n'):
            with self.subTest(output=output):
                result = self.run_cli('positioned_io_freestanding', stdout=output)
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertIn("Expected stdout to be exactly 'POSITIONED_IO_OK' followed by 0", result.stdout)
        result = self.run_cli('positioned_io_freestanding', stdout='POSITIONED_IO_OK\n0\n')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('POSITIONED_IO_OK\n0\n', result.stdout)

    def test_entry_finish_uses_exit_status_and_replays_lane_logs(self):
        result = self.run_cli('worker_pack_origins', stdout='', stderr='worker diagnostic\n')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('worker diagnostic', result.stdout)
        result = self.run_cli('native_interfaces', stdout='0\n', fail='-O1')
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn('FAILED: native_interfaces:fast (status 9)', result.stdout)
        result = self.run_cli('mir_passes_cli_subproc', stdout='0\n', fail='-O1')
        self.assertEqual(result.returncode, 9, result.stderr)
        self.assertIn('FAILED: mir_passes_cli_subproc:checked (status 9)', result.stderr)

    def test_runtime_lane_separates_stdout_from_stderr_and_replays_both(self):
        result = self.run_cli('mt_alloc_cache', stdout='diagnostic\n7\n', stderr='0\n')
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn('bucket 2/2', result.stdout)
        self.assertIn('diagnostic\n7\n', result.stdout)
        self.assertIn('\n0\n', result.stdout)
        self.assertIn('FAILED: mt_alloc_cache:checked', result.stdout)
        self.assertEqual(len(self.calls()), 2)
        self.assertEqual(self.calls()[1][1], '2')

    def test_python_child_runs_with_assertions(self):
        scripts = self.root / 'tests/integration'
        scripts.mkdir(parents=True)
        (scripts / 'worker_wire.py').write_text(
            "import os, sys\nsys.exit(0 if __debug__ and 'PYTHONOPTIMIZE' not in os.environ else 4)\n")
        result = self.run_cli('worker_wire')
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_argv_and_selection_order(self):
        result = self.run_cli('env_time_freestanding:fast', 'env_time_freestanding', 'worker_pack_origins')
        self.assertEqual(result.returncode, 0, result.stderr)
        warm, worker, warm_again, checked, fast = self.calls()
        self.assertEqual(warm, [['check', 'examples/hello.tersus'], '4', str(self.root), str(self.compiler)])
        self.assertEqual(warm_again, warm)
        self.assertEqual(worker[1], '2')
        self.assertEqual(worker[0][-1], str(self.compiler))
        self.assertEqual(worker[0][1:7], ['--package-root', f'data={self.root}/lib/data',
                                          '--package-root', f'mir={self.root}/lib/mir',
                                          '--package-root', f'compiler={self.root}/compiler'])
        self.assertEqual(checked[0][-3:], ['alpha', '', 'beta'])
        self.assertEqual(fast[0][-2:], ['one', 'two'])

    def test_proof_warmup_failure_prevents_all_lanes(self):
        result = self.run_cli('--bucket', 'integration-proof-helper', fail='proof')
        self.assertEqual(result.returncode, 9, result.stderr)
        self.assertEqual([call[0][0] for call in self.calls()], ['check', 'proof'])
        self.assertNotIn('bucket 1/3', result.stdout)

    def test_fail_fast_and_missing_compiler(self):
        result = self.run_cli('mir_passes_cli_subproc', fail='-O1')
        self.assertEqual(result.returncode, 9)
        self.assertIn('FAILED: mir_passes_cli_subproc:checked', result.stderr)
        self.assertEqual(len(self.calls()), 2)
        result = self.run_cli('os_threads', fail='-O1')
        self.assertEqual(result.returncode, 1)
        self.assertIn('FAILED: os_threads:checked', result.stdout)
        self.assertEqual(len(self.calls()), 4)
        self.compiler.unlink()
        result = self.run_cli('os_threads:fast')
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(str(self.compiler), result.stderr)
        self.assertNotIn('Traceback', result.stderr)


if __name__ == '__main__':
    unittest.main()
