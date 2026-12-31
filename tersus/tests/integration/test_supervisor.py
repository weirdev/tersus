#!/usr/bin/env python3
"""Exercise the native supervisor and its compiler worker as a black box."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
from tempfile import TemporaryDirectory
import xml.etree.ElementTree as ET

from test_selection import path_id


def case(name, expected):
    return (f'CASE {name}\nKIND run-eq\nEXPECT 2\n{expected}\n\n'
            'SOURCE 9\nreturn 7;\nEND\n')


def exercise_ci_partitions(compiler, tmp, driver):
    def expand(ids):
        return subprocess.check_output([sys.executable, 'scripts/ci_weights.py'], input=ids)

    heavy = b'tests/corpus/async_io.tests::first::case  \n'
    outlier = b'tests/corpus/examples.tests::examples/hashmap.tersus\n'
    plain_example = b'tests/corpus/examples.tests::examples/hello.tersus\n'
    new = b'tests/corpus/new.tests::another\n'
    assert expand(heavy + outlier + plain_example + new) == (
        b'6\t' + heavy + b'21\t' + outlier + b'1\t' + plain_example + b'1\t' + new
    )
    inventory = subprocess.check_output([compiler, 'test', '--list', 'tests/corpus'])
    weights = tmp / 'ci.tsv'
    weights.write_bytes(expand(inventory))
    costs, ids = zip(*(row.split(b'\t', 1) for row in weights.read_bytes().splitlines()))
    assert list(ids) == inventory.splitlines()
    assert min(map(int, costs)) == 1 < max(map(int, costs))
    # Fail loudly if a weighted case or file stem is renamed or removed.
    sys.path.insert(0, str(Path.cwd() / 'scripts'))
    import ci_weights
    id_set = set(ids)
    path_set = {item.partition(b'::')[0] for item in ids}
    for case_id in ci_weights.CASE_COST:
        assert case_id.encode() in id_set, f'missing CASE_COST ID: {case_id}'
    for stem in ci_weights.COST:
        assert f'tests/corpus/{stem}.tests'.encode() in path_set, f'missing COST stem: {stem}'

    # Use the actual supervisor, built once, rather than reimplementing its two heaps.
    selected = []
    differs_from_modulo = False
    for shard in range(1, 8):
        command = [driver, compiler, Path.cwd(), tmp / 'history', '0', 'test', '--list',
                   '--shard', f'{shard}/7', '-j', '4', '--weights', weights, 'tests/corpus']
        output = subprocess.check_output(command)
        assert output == subprocess.check_output(command)
        members = output.splitlines()
        differs_from_modulo |= set(members) != set(ids[shard - 1::7])
        selected.extend(members)
    assert differs_from_modulo
    assert sorted(selected) == sorted(ids)


def exercise_recovery(compiler, tmp, driver):
    fake = tmp / 'fake-compiler'
    fake.write_text('''#!/usr/bin/env python3
import os, signal, sys, time
if '--list' in sys.argv:
    print('one', 'two', 'three', sep='\\n')
else:
    for key in sys.stdin.read().splitlines():
        if os.environ['FAULT'] == 'untimed':
            if key == 'one':
                time.sleep(.8)
                with open(os.environ['FIRST_DONE'], 'w') as stamp:
                    stamp.write(str(time.monotonic_ns()))
            if key == 'two':
                time.sleep(.08)
        if key == 'two':
            if os.environ['FAULT'] == 'corrupt':
                print('P 1 0', 'other', sep='\\n', flush=True)
            if os.environ['FAULT'] == 'timeout':
                time.sleep(20)
            os.kill(os.getpid(), signal.SIGKILL)
        print('P 1 0', key, sep='\\n', flush=True)
''')
    fake.chmod(0o700)
    history = tmp / 'failed'
    for fault in ('timeout', 'crash', 'corrupt', 'untimed'):
        history.write_text('previous\n')
        deadline = [] if fault == 'untimed' else ['--timeout-ms', '2000']
        run = subprocess.run([driver, fake, tmp, history, '0', 'test', '--format', 'jsonl',
                              *deadline], env=dict(os.environ, FAULT=fault, FIRST_DONE=str(tmp / 'stamp')),
                             stdin=subprocess.DEVNULL,
                             timeout=15, capture_output=True)
        records = [json.loads(line) for line in run.stdout.splitlines()]
        if fault == 'corrupt':
            assert run.returncode == 2 and history.read_text() == 'previous\n', run
            assert [r['status'] for r in records] == ['pass', 'error'], records
        else:
            assert run.returncode == 1, run
            assert [r['name'] for r in records] == ['one', 'two', 'three'], records
            status = 'crash' if fault == 'untimed' else fault
            assert [r['status'] for r in records] == ['pass', status, 'pass'], records
            if fault == 'untimed':
                # Compare to an observed interval, not a scheduling deadline: the
                # second case cannot have started before the first verdict.
                since_first = time.monotonic_ns() - int((tmp / 'stamp').read_text())
                assert 0 <= records[1]['elapsedMs'] <= since_first // 1_000_000 + 1, records
                assert '--timeout-ms' not in records[1]['rerun']
            else:
                assert '--timeout-ms 2000' in records[1]['rerun']


def exercise(compiler, tmp):
    driver = tmp / 'testrun'
    subprocess.run([compiler, '--package-root', f'testrun={Path.cwd()}/tools/test',
                    '-O0', 'build', 'tools/testrun.tersus', '-o', driver], check=True)
    exercise_ci_partitions(compiler, tmp, driver)
    exercise_recovery(compiler, tmp, driver)
    subprocess.run([compiler, '--package-root', f'testrun={Path.cwd()}/tools/test',
                    '--freestanding-checked', 'run', 'tests/fixtures/test_workers.tersus'], check=True)
    safety = tmp / 'worker-safety'
    subprocess.run([compiler, '--package-root', f'testrun={Path.cwd()}/tools/test',
                    '--freestanding-checked', 'build', 'tests/fixtures/worker_safety.tersus',
                    '-o', safety], check=True)
    subprocess.run([sys.executable, 'tests/fixtures/worker_safety.py', '--test', safety], check=True)
    filename = tmp / "doesn't need shell quoting.tests"
    filename.write_text(case('one', 7) + case('two', 8) + case('three', 7))
    ids = [f'{path_id(filename)}::{key}' for key in ('one', 'two', 'three')]
    # Keep replay state out of the developer's cache without rebuilding the compiler.
    cache = tmp / 'cache'
    cache.mkdir()
    if original := os.environ.get('TERSUS_CACHE_DIR'):
        for path in Path(original).resolve().iterdir():
            if path.name.startswith(('validator-', 'std-cache-')) or path.suffix == '.o':
                (cache / path.name).symlink_to(path)

    subprocess.run([sys.executable, 'tests/fixtures/worker_safety.py', '--cli', compiler, cache],
                   check=True, timeout=330)

    repo_root = Path.cwd().resolve()
    history = cache / f'failed-tests-{hashlib.sha256(str(repo_root).encode()).hexdigest()}'

    def run(*args, status=0):
        env = os.environ.copy()
        # This test has its own isolated cache and exercises top-level replay.
        env.pop('TERSUS_INTEGRATION_WORKER_ACTIVE', None)
        proc = subprocess.run([compiler, '--repo-root', repo_root, '--cache-dir', cache, 'test', *args, filename],
                              capture_output=True, timeout=300, env=env)
        if proc.returncode != status:
            raise AssertionError((args, proc.returncode, proc.stdout, proc.stderr))
        return proc.stdout

    def run_driver(*args, status=0):
        # Reuse the already-built testrun binary for repeated supervisor flag/list checks
        # so we don't recompile tools/testrun.tersus 15+ times; run() above still exercises the
        # full compiler -> supervise() handoff across all supervised routing flags.
        env = os.environ.copy()
        env.pop('TERSUS_INTEGRATION_WORKER_ACTIVE', None)
        cmd = [driver, compiler, repo_root, history, '4',
               '--repo-root', repo_root, '--cache-dir', cache, 'test', *args, filename]
        proc = subprocess.run(cmd, capture_output=True, timeout=300, env=env)
        if proc.returncode != status:
            raise AssertionError((args, proc.returncode, proc.stdout, proc.stderr))
        if status == 2:
            assert proc.stderr and b'invalid or missing command' not in proc.stderr, (args, proc.stderr)
        return proc.stdout

    for args in (('-j', '0'), ('--repeat', '-1'), ('--format', 'invalid'),
                 ('-j', '1', '--slowest', 'x'), ('--timeout-ms', '0')):
        run_driver(*args, status=2)
    shuffled = run('--list', '--shuffle', '123')
    assert shuffled == run_driver('--list', '--shuffle', '123')
    assert sorted(shuffled.decode().splitlines()) == sorted(ids)
    records = [json.loads(line) for line in run('-j', '2', '--format', 'jsonl',
                                               '--repeat', '2', '--timeout-ms', '60000',
                                               '--slowest', '2', status=1).splitlines()]
    assert [r['name'] for r in records] == [ids[0], ids[2], ids[1]] * 2, records
    for record in records:
        assert record['elapsedMs'] >= 0
        if record['name'] == ids[1]:
            assert record['status'] == 'fail' and 'stdout mismatch' in record['detail']
            assert '--exact' in record['rerun']
        else:
            assert record['status'] == 'pass'
    assert run_driver('--list', '--failed').decode().splitlines() == [ids[1]]
    run(status=1)
    assert run_driver('--list', '--failed').decode().splitlines() == [ids[1]]
    assert run_driver('--list', '-j', '2', '--shard', '1/65537').decode().splitlines() == ids[:1]
    standalone = tmp / 'standalone.tersus'
    for body, code in [('return 7;', 1), ('return 0;', 0),
                       ('import std::sys::exit { rtEntryFinish }; rtEntryFinish(0);', 0),
                       ('import std::sys::exit { rtEntryFinish }; rtEntryFinish(7);', 1)]:
        standalone.write_text(body)
        proc = subprocess.run([compiler, '--repo-root', repo_root, '--cache-dir', cache, 'test', standalone],
                              env=dict(os.environ, TERSUS_INTEGRATION_WORKER_ACTIVE='1'),
                              timeout=300, capture_output=True)
        assert proc.returncode == code, (body, proc)
    assert run_driver('--list', '--failed').decode().splitlines() == [ids[1]]
    filename.write_text(case('one', 7) + case('two', 7) + case('three', 7))
    doc = ET.fromstring(run('--failed', '--format', 'junit'))
    assert [node.attrib['name'] for node in doc.iter('testcase')] == [ids[1]]
    run_driver('--failed', status=2)
    assert run_driver('--failed', '--allow-empty', '--format', 'jsonl') == b''
    weights = tmp / 'durations.tsv'
    weights.write_text(''.join(f'{cost}\t{name}\n' for cost, name in zip((8, 1, 2), ids)))
    assert run('--weights', weights, '--shard', '1/2', '--list').decode().splitlines() == ids[:1]
    print('test supervisor: OK')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('test_supervisor requires Python assertions')
    with TemporaryDirectory() as temp:
        exercise(Path(sys.argv[1]).resolve(), Path(temp).resolve())
