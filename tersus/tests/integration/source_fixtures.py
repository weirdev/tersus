#!/usr/bin/env python3
"""Exercise source fixtures and doctests through the real test runner."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
import shlex
import subprocess
import sys
import tempfile
import traceback
from pathlib import Path


REPO = Path(__file__).resolve().parents[2]
EXAMPLES = Path('tests/fixtures/source/examples')


def _make_runner(compiler, root, original_cache):
    # Share content-addressed build products and verdicts, never the developer's failure history.
    cache = root / 'cache'
    cache.mkdir()
    if original_cache:
        for path in Path(original_cache).resolve().glob('*'):
            if '.tmp.' not in path.name and (path.name.startswith(('validator-', 'std-cache-', 'verdicts-v2-', 'testrun-v1-')) or path.suffix == '.o'):
                (cache / path.name).symlink_to(path)
    sub_env = dict(os.environ, TERSUS_CACHE_DIR=str(cache), TERSUS_VAL_WORKERS='1')

    def run(*args, failure=None):
        result = subprocess.run([compiler, '--cache-dir', cache, *args], cwd=REPO,
                                capture_output=True, timeout=300, env=sub_env)
        output = (result.stdout + result.stderr).decode(errors='replace')
        if failure is None:
            ok = result.returncode == 0
        else:
            ok = result.returncode in (1, 2) and failure in output
        if not ok:
            raise AssertionError(f'{args}: expected {failure or "success"}, got {result.returncode}\n{output}')
        return result.stdout.decode() if failure is None else output

    return cache, sub_env, run


def exercise_basic(compiler, root, original_cache):
    _, _, run = _make_runner(compiler, root, original_cache)
    run('--package-root', f'compiler={REPO / "compiler"}', '--freestanding-checked',
        'run', 'tests/fixtures/source/fixtures_test.tersus')

    flags = root / 'flags.tersus'
    flags.write_text('// test: check-pass\nreturn size([1, 2]);\n')
    run('test', flags)
    run('--no-prelude', 'test', flags, failure='List syntax requires its checked provider')
    flags.write_text('// test: check-pass\nimport data::codec::codec { IntKind }; return 0;\n')
    run('test', flags, failure='data')
    run('--package-root', f'data={REPO / "lib/data"}', 'test', flags)

    # The plain fence at line 3 contains a test-looking comment and invalid code.
    guide = EXAMPLES / 'guide.md'
    ids = [f'{guide}:8', f'{guide}:13', str(EXAMPLES / 'stdout.tersus'), str(EXAMPLES / 'type.tersus')]
    listed = run('test', '--list', EXAMPLES).splitlines()
    assert sorted(listed) == sorted(ids), listed
    assert '4 passed, 0 failed' in run('test', EXAMPLES)
    assert '1 passed, 0 failed' in run('test', '--exact', ids[1], guide)

    doc = root / 'guide.md'
    doc.write_text('```tersus test:run-eq\n// stdout: 42\nreturn 42;\n```\n'
                   '```tersus test:run-eq\n// stdout-exact: 42\nreturn 42;\n```\n')
    assert '1 passed, 0 failed' in run('test', '--skip', f'{doc}:5', doc)
    mismatch = run('test', '--exact', f'{doc}:5', doc, failure='stdout mismatch')
    assert f'{doc}:5' in mismatch, mismatch


def exercise_doctest_bless(compiler, root, original_cache):
    _, _, run = _make_runner(compiler, root, original_cache)
    doc = root / 'guide.md'
    original = (REPO / EXAMPLES / 'type.tersus').read_text()
    expected = (REPO / EXAMPLES / 'type.stderr').read_bytes()
    block = '```tersus test:check-fail\n' + original.split('\n', 1)[1] + '```\n'
    doc.write_text(block + '\n' + block)
    first, second = f'{doc}:1', f'{doc}:8'
    assert run('test', '--list', doc).splitlines() == [first, second]
    skipped, selected = Path(first + '.stderr'), Path(second + '.stderr')
    skipped.write_bytes(b'not selected')
    supervise = ('test', '-j', '2', '--format', 'jsonl', '--bless', '--exact', second, doc)
    record, = [json.loads(line) for line in run(*supervise).splitlines()]
    assert record['name'] == second and record['status'] == 'pass', record
    assert record['detail'] == f'blessed {selected}', record
    assert selected.read_bytes() == expected and skipped.read_bytes() == b'not selected'

    # Validate the whole inventory before --exact selects the first, writable case.
    doc.write_text(block + '\n' + block.replace('expected I64, got Bool', 'Type error'))
    for flag in ('--list', '--bless'):
        run('test', flag, '--exact', first, doc, failure='specific, nonempty EXPECT diagnostic')
        assert skipped.read_bytes() == b'not selected' and selected.read_bytes() == expected

    doc.write_text(block + '\n' + block)
    collision = Path(second + '.tersus')
    collision.write_text(original)
    selected.unlink()
    run('test', '--list', '--exact', second, doc, collision, failure='duplicate snapshot path')
    run(*supervise, collision, failure='duplicate snapshot path')
    assert not selected.exists() and skipped.read_bytes() == b'not selected'
    doc.write_text('```tersus test:check-pass\nreturn 42;\n```\n```tersus test:run-eq\n')
    run('test', '--list', doc, failure='unclosed doctest fence')


def exercise_file_snapshots(compiler, root, original_cache):
    cache, sub_env, run = _make_runner(compiler, root, original_cache)
    source = root / 'wrong.tersus'
    snapshot = source.with_suffix('.stderr')
    original = (REPO / EXAMPLES / 'type.tersus').read_text()
    expected = (REPO / EXAMPLES / 'type.stderr').read_bytes()

    source.write_text(original)
    assert run('test', '--list', source).splitlines() == [str(source)]
    missing = run('test', source, failure='missing snapshot')
    assert '--bless' in missing and str(snapshot) in missing and not snapshot.exists(), missing

    # The substring still matches. Only the failure-stage check can reject this.
    wrong_stage = original.replace('check-fail', 'proof-fail')
    source.write_text(wrong_stage)
    run('test', '--bless', source, failure='unexpected check-fail')
    assert not snapshot.exists(), 'wrong-stage failure created a snapshot'
    failed = run('test', '-j', '2', '--format', 'jsonl', '--bless', source, failure='unexpected check-fail')
    record = json.loads(failed)
    assert record['status'] == 'fail', record
    rerun = shlex.split(record['rerun'])
    assert rerun == [str(compiler), '--cache-dir', str(cache), 'test', '--exact', str(source), str(source)], rerun
    source.write_text(original)
    replay = subprocess.run(rerun, cwd=REPO, capture_output=True, timeout=300, env=sub_env)
    assert replay.returncode == 1 and b'missing snapshot' in replay.stdout and not snapshot.exists(), replay
    created = run('test', '--bless', source)
    assert f'blessed {snapshot}' in created and snapshot.read_bytes() == expected, created

    # A fixed old mtime exposes even a byte-identical rewrite on a coarse clock.
    os.utime(snapshot, (1, 1))
    for options in ((), ('--bless',)):
        unchanged = run('test', *options, source)
        assert 'blessed ' not in unchanged and snapshot.stat().st_mtime == 1, unchanged
        assert snapshot.read_bytes() == expected

    stale = b'old diagnostic  \n'
    snapshot.write_bytes(stale)
    diff = run('test', source, failure='stderr mismatch')
    assert str(snapshot) in diff and '-old diagnostic  \n' in diff, diff
    assert '+' + expected.decode() in diff and 'No newline at end of file' in diff, diff
    assert snapshot.read_bytes() == stale, 'comparison silently updated a snapshot'
    for bad, reason in ((wrong_stage, 'unexpected check-fail'),
                        (original.replace('expected I64, got Bool', 'different message'), 'expected error containing')):
        source.write_text(bad)
        run('test', '--bless', source, failure=reason)
        assert snapshot.read_bytes() == stale, 'failed expectation replaced a snapshot'
    source.write_text(original)
    updated = run('test', '--bless', source)
    assert f'blessed {snapshot}' in updated and snapshot.read_bytes() == expected, updated
    run('test', source)

    source.write_text('// test: check-pass\n// test: run-eq\nreturn 42;\n')
    run('test', '--bless', source, failure='duplicate test kind')
    assert snapshot.read_bytes() == expected


def exercise(compiler, root):
    original_cache = os.environ.get('TERSUS_CACHE_DIR')
    if not original_cache:
        warm = root / 'warm-cache'
        warm.mkdir()
        subprocess.run([compiler, '--cache-dir', warm, 'check', 'examples/hello.tersus'],
                       cwd=REPO, check=True, capture_output=True, timeout=300)
        original_cache = str(warm)
    groups = (
        ('doctest_bless', exercise_doctest_bless),
        ('file_snapshots', exercise_file_snapshots),
        ('basic', exercise_basic),
    )
    lane_workers = int(os.environ.get('TERSUS_VAL_WORKERS', '2') or '2')
    workers = max(2, min(3, lane_workers))
    errors = []
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futs = []
        for name, fn in groups:
            sub_root = root / name
            sub_root.mkdir()
            futs.append((name, pool.submit(fn, compiler, sub_root, original_cache)))
        for name, fut in futs:
            try:
                fut.result()
            except Exception as exc:
                errors.append(f'{name}:\n{"".join(traceback.format_exception(exc))}')
    if errors:
        raise AssertionError('\n\n'.join(errors))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('source_fixtures requires Python assertions')
    if len(sys.argv) != 2:
        raise SystemExit('usage: source_fixtures.py <tersus>')
    with tempfile.TemporaryDirectory(prefix='tersus-source-fixtures-') as directory:
        exercise(Path(sys.argv[1]).resolve(), Path(directory).resolve())
    print('source fixtures and doctests passed')
