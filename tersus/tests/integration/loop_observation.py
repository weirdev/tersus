#!/usr/bin/env python3
"""Check committed loop observations from existing source cases, without changing routes."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import tempfile


FAST_PASS_WITNESSES = {
    'passed-guard-binding-restored',
    'passed-after-candidate-drop',
    'passed-guard-binding-restored-after-candidate-drop',
}


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def phase_matches(path, phase, expected_path, expected_phase):
    return path == expected_path and (phase == expected_phase or (
        path == 'fast' and expected_phase == 'passed' and phase in FAST_PASS_WITNESSES))


def source_cases(path):
    with path.open('rb') as stream:
        while name := stream.readline():
            prefix, case = name.rstrip(b'\n').split(b' ', 1)
            require(prefix == b'CASE', name)
            prefix, kind = stream.readline().rstrip(b'\n').split(b' ', 1)
            require(prefix == b'KIND', case)
            prefix, n = stream.readline().split()
            require(prefix == b'EXPECT' and n.isdigit(), (case, prefix, n))
            expected = stream.read(int(n))
            require(len(expected) == int(n) and stream.readline() == b'\n', case)
            prefix, n = stream.readline().split()
            require(prefix == b'SOURCE' and n.isdigit(), (case, prefix, n))
            source = stream.read(int(n))
            require(len(source) == int(n) and stream.readline() == b'\n', case)
            require(stream.readline() == b'END\n', case)
            yield case.decode(), kind, expected, source


def warm_artifacts(cache_dir):
    return [
        entry for entry in sorted(cache_dir.iterdir(), key=lambda p: p.name)
        if entry.name.startswith(('std-cache-', 'validator-checked-')) or entry.name.endswith('.o')
    ]


def seed_isolated_cache(dest, entries):
    require(not dest.exists(), dest)
    dest.mkdir()
    for entry in entries:
        # A case writes verdicts, so each has its own copy of the ones std starts with.
        if entry.name.startswith('verdicts'):
            shutil.copytree(entry, dest / entry.name)
        else:
            os.symlink(entry.resolve(), dest / entry.name)
    require(not list(dest.glob('test-loop-observation-*')), (dest, 'seed must not contain observations'))


def main():
    require(2 <= len(sys.argv) <= 4, f'usage: {sys.argv[0]} <compiler> [repo] [scratch]')
    compiler = Path(sys.argv[1]).resolve()
    repo = Path(sys.argv[2]).resolve() if len(sys.argv) >= 3 else Path(__file__).resolve().parents[2]
    scratch = (
        Path(sys.argv[3]).resolve()
        if len(sys.argv) >= 4
        else Path(os.environ.get('RUNNER_TEMP') or tempfile.gettempdir()).resolve()
    )
    caller_cache = os.environ.get('TERSUS_CACHE_DIR')
    want = {
        f'loop_rank_{path}_{case}': (path, phase)
        for path in ('fast', 'cfg')
        for case, phase in [('dead', 'passed'), ('reachable', 'rank-start-refused'),
                            ('unknown', 'rank-start-refused'), ('entry_even_when_dead', 'entry-refused')]
    }
    want['loop_rank_guard_update_cancelled_at_continue'] = ('cfg', 'latch-decrease-refused')

    def compile_source(cache, selected, target, cwd):
        env = dict(os.environ, TERSUS_CACHE_DIR=str(cache))
        for key in ('TERSUS_TEST_LOOP_OBSERVATION', 'TERSUS_DUMP_PASS_DIR', 'TERSUS_INPROC_WORKERS'):
            env.pop(key, None)
        if selected:
            env['TERSUS_TEST_LOOP_OBSERVATION'] = 'probe'
        with subprocess.Popen([compiler, '--repo-root', repo, 'check', target],
                              cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
            try:
                stdout, stderr = proc.communicate(timeout=300)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.communicate()
                raise
            return (proc.returncode, stdout, stderr), cache / f'test-loop-observation-{proc.pid}'

    with tempfile.TemporaryDirectory(prefix='loop-observation-', dir=scratch) as directory:
        root = Path(directory)
        prime = root / 'seed'
        prime.mkdir()
        if caller_cache:
            caller_path = Path(caller_cache)
            if caller_path.is_dir():
                for entry in warm_artifacts(caller_path):
                    os.symlink(entry.resolve(), prime / entry.name)
        prime_result, _ = compile_source(prime, False, repo / 'examples/hello.tersus', root)
        require(prime_result == (0, b'OK\n', b''), ('seed warmup failed', prime_result))
        seed_entries = warm_artifacts(prime)
        require(any(e.name.startswith('validator-checked-') and e.suffix == '.cert' for e in seed_entries),
                'seed warmup did not produce a validator certificate')
        require(any(e.name.startswith('std-cache-') and e.is_dir() for e in seed_entries),
                'seed warmup did not produce a std-cache')
        # Without these a case has more functions to check than the serial route takes, and only that one observes.
        std_verdicts = sorted(prime.glob('verdicts*'))
        require(std_verdicts, 'seed warmup did not produce verdicts')
        seed_entries += std_verdicts

        def check(row):
            name, kind, expected, source = row
            folder = root / name
            folder.mkdir()
            fixture = folder / 'case.tersus'
            fixture.write_bytes(source)

            off_cache, on_cache = folder / 'off', folder / 'on'
            seed_isolated_cache(off_cache, seed_entries)
            seed_isolated_cache(on_cache, seed_entries)
            off, _ = compile_source(off_cache, False, fixture, folder)
            on, sidecar = compile_source(on_cache, True, fixture, folder)
            require(off == on, (name, off, on))
            if kind == b'proof-fail':
                require(on[0] == 1 and expected in on[1] + on[2], (name, on))
            else:
                require(kind == b'run-eq' and on[0] == 0, (name, on))
            require(not list(off_cache.glob('test-loop-observation-*')), name)
            require(list(on_cache.glob('test-loop-observation-*')) == [sidecar],
                    (name, 'missing or mismatched committed observation on the normal serial route'))
            data = sidecar.read_bytes()
            m = re.fullmatch(rb'([0-9a-f]{16}) ([0-9]+) ([0-9]+) 1 (fast|cfg) ([a-z-]+)\n', data)
            require(m is not None and m[2] == m[3], (name, data))
            val_hash = m[1].decode()
            validators = on_cache.glob('validator-checked-*')
            require(any(not path.name.endswith('.cert') and sha256(path.read_bytes()).hexdigest().startswith(val_hash)
                        for path in validators), (name, val_hash))
            path, phase = (m[4].decode(), m[5].decode())
            require(phase_matches(path, phase, *want[name]), (name, path, phase))
            lines = []
            if name == 'loop_rank_fast_dead':
                repeated, repeated_sidecar = compile_source(on_cache, True, fixture, folder)
                require(repeated == on and repeated_sidecar != sidecar, name)
                require(not repeated_sidecar.exists(), (name, 'cache hit produced new observation'))
                require(list(on_cache.glob('test-loop-observation-*')) == [sidecar], name)
                lines.append('loop_rank_fast_dead: warm rerun did not reuse the old invocation observation')
            lines.append(f'{name}: {path} {phase} validator={val_hash} index={m[2].decode()}')
            return '\n'.join(lines)

        cases = [row for row in source_cases(repo / 'tests/corpus/loop_rank_feasibility.tests') if row[0] in want]
        names = [row[0] for row in cases]
        require(len(names) == len(want) and set(names) == set(want), names)
        failures = 0
        workers = min(4, os.cpu_count() or 2)
        with ThreadPoolExecutor(max_workers=workers) as pool:
            jobs = [(row[0], pool.submit(check, row)) for row in cases]
            for name, job in jobs:
                try:
                    print(job.result(), flush=True)
                except (AssertionError, subprocess.TimeoutExpired) as error:
                    print(f'{name}: FAIL {error}', flush=True)
                    failures += 1
        return int(failures != 0)


if __name__ == '__main__':
    raise SystemExit(main())
