#!/usr/bin/env python3
"""Ordinary D3 source checks through the normal compiler (no proof input handling)."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

WATCH = 'TERSUS_TEST_LOOP_OBSERVATION'
MARKER = 'test-loop-observation-'
SOURCE = 'tests/integration/fast_loop_literal_staging.tersus'
CASES = {
    'checks_pass': (0, None, 'fast', 'passed'),
    'checks_fail_entry': (1, 'the invariant get(get([[17, 23]], 0), 1) = 24 of the loop', 'fast', 'entry-refused'),
    'checks_fail_latch': (1, 'the invariant k = get(get([[17, 23]], 0), 1) of the loop', 'fast', 'latch-check-refused'),
    'literal_assumptions': (0, None, 'fast', 'passed-after-candidate-drop'),
    'assumptions_body_fail': (1, 'Could not prove: k = 24', None, None),
    'measure_down_pass': (0, None, 'fast', 'passed'),
    'measure_up_pass': (0, None, 'fast', 'passed'),
    'guard_isolation': (0, None, 'fast', 'passed-guard-binding-restored'),
    'guard_bounds': (1, 'index < size(list)', None, None),
    'guard_overlap': (1, 'ambiguous fast-loop obligation at block 1, step 6 (guard or invariant)', None, None),
    'cfg_preserved': (0, None, 'cfg', 'passed'),
}


class CheckFailure(Exception):
    """A required observation or CLI control failed."""


def require(condition, detail):
    if not condition:
        raise CheckFailure(detail)


def execute(binary, repo, case, cache, watch=None):
    env = os.environ.copy()
    for key in (WATCH, 'TERSUS_DUMP_PASS_DIR', 'TERSUS_INPROC_WORKERS'):
        env.pop(key, None)
    env['TERSUS_CACHE_DIR'] = str(cache)
    if watch is not None:
        env[WATCH] = watch
    with subprocess.Popen([binary, '--repo-root', repo, 'check', case], cwd=case.parent,
                          env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
        try:
            out, err = proc.communicate(timeout=300)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.communicate()
            raise
        return (proc.returncode, out, err), proc.pid


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('binary', type=lambda s: Path(s).resolve())
    p.add_argument('repo', type=lambda s: Path(s).resolve())
    p.add_argument('scratch', type=lambda s: Path(s).resolve())
    args = p.parse_args()
    repo, binary = args.repo, args.binary
    fixture = (repo / SOURCE).read_text()
    cases = dict(re.findall(r'runScenario\(&bin, &tmpDir, "([^"]+)",\s*("(?:[^"\\]|\\.)*"),', fixture))
    require(set(cases) == set(CASES), sorted(cases))
    root = Path(tempfile.mkdtemp(prefix='d3-ordinary-', dir=args.scratch))
    prime = root / 'prime'
    prime_result, _ = execute(binary, repo, repo / 'examples/hello.tersus', prime)
    require(prime_result == (0, b'OK\n', b''), prime_result)
    # With std's verdicts each case has few enough functions left for the serial route, which observes them.
    warm = [x for x in prime.iterdir()
            if x.name.startswith(('std-cache-', 'validator-checked-', 'verdicts-')) or x.name.endswith('.o')]
    require(any(x.name.startswith('validator-checked-') and x.suffix == '.cert' for x in warm),
            'warm-up did not produce a validator certificate')
    errors = []
    for name, (rc, note, route, phase) in CASES.items():
        folder = root / name
        folder.mkdir()
        source = folder / 'case.tersus'
        source.write_text(json.loads(cases[name]))
        results = []
        pids = []
        for enabled in (False, True):
            cache = folder / ('on' if enabled else 'off')
            cache.mkdir()
            for x in warm:
                (shutil.copytree if x.is_dir() else shutil.copy2)(x, cache / x.name)
            result, pid = execute(binary, repo, source, cache, 'f' if enabled else None)
            results.append(result)
            pids.append(pid)
            run_rc, out, err = result
            (folder / f'{cache.name}.exit').write_text(f'{run_rc}\n')
            (folder / f'{cache.name}.stdout').write_bytes(out)
            (folder / f'{cache.name}.stderr').write_bytes(err)
        try:
            off, on = results
            require(off == on and on[0] == rc, results)
            if rc == 0:
                require(on[1:] == (b'OK\n', b''), on)
            else:
                require(on[1] == b'' and note.encode() in on[2], on)
            require(not list((folder/'off').glob(f'{MARKER}*')), 'opt-out sidecar was written')
            marker = folder/'on'/f'{MARKER}{pids[1]}'
            matches = list((folder/'on').glob(f'{MARKER}*'))
            if route is None:
                require(not matches or matches == [marker], matches)
                extra = f'; {marker.read_text().strip()}' if marker.is_file() else ''
                print(f'{name}: parity alone (no phase assertion){extra}', flush=True)
                continue
            require(matches == [marker] and marker.is_file(),
                    ('no unique PID-bound observation on the normal serial route', matches))
            data = marker.read_bytes()
            observed = re.fullmatch(rb'([0-9a-f]{16}) (\d+) (\d+) (\d+) (fast|cfg) ([a-z-]+)\n', data)
            require(observed and observed[2] == observed[3], data)
            require(any(not f.name.endswith('.cert') and hashlib.sha256(f.read_bytes()).hexdigest().startswith(observed[1].decode())
                        for f in (folder/'on').glob('validator-checked-*')), data)
            require(int(observed[4]) == 1 and observed[5].decode() == route, data)
            actual = observed[6].decode()
            passed_tags = {
                'passed', 'passed-guard-binding-restored', 'passed-after-candidate-drop',
                'passed-guard-binding-restored-after-candidate-drop',
            }
            if phase == 'passed':
                compatible = actual in passed_tags
            elif phase in passed_tags:
                compatible = actual in (phase, 'passed-guard-binding-restored-after-candidate-drop')
            else:
                compatible = actual == phase
            require(compatible, (phase, data))
            print(f'{name}: {data.decode().strip()}', flush=True)
        except CheckFailure as e:
            errors.append(name)
            print(f'{name}: FAIL {e}', flush=True)
    print(f'Raw CLI and observation files: {root}', flush=True)
    return int(bool(errors))


if __name__ == '__main__':
    try:
        raise SystemExit(main())
    except CheckFailure as e:
        raise SystemExit(f'D3 observation setup failed: {e}') from None
