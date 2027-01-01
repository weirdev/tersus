#!/usr/bin/env python3
"""Exercise native declaration discovery, build exclusion, selection and isolation."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
import shlex
from pathlib import Path
import subprocess
import sys
import tempfile
import traceback


from test_selection import path_id


COMPILER = Path(sys.argv[1]).resolve()
REPO = Path(__file__).resolve().parents[2]


def seed_private_cache(root, original_cache):
    cache = root / 'private-cache'
    cache.mkdir()
    if original_cache:
        for path in Path(original_cache).resolve().glob('*'):
            if '.tmp.' not in path.name and (path.name.startswith(('validator-', 'std-cache-', 'verdicts-v2-', 'testrun-v1-')) or path.suffix == '.o'):
                (cache / path.name).symlink_to(path)
    return cache


def run(*args, fail=False, env=None, stdin=None):
    proc = subprocess.run([COMPILER, *args], cwd=REPO, input=stdin, capture_output=True, timeout=600, env=env)
    output = (proc.stdout + proc.stderr).decode(errors='replace')
    if proc.returncode != int(fail):
        raise AssertionError(f'{args}: unexpected exit {proc.returncode}\n{output}')
    return output


def expect(text, *parts):
    for part in parts:
        assert part in text, (part, text)


def check_basic(root, base_env):
    r = lambda *args, fail=False, env=None, stdin=None: run(*args, fail=fail, env=env or base_env, stdin=stdin)
    source = root / 'sample.tersus'
    source.write_text(r'''fn test(n: I64) -> I64 { return n; };
reject = 42;
// test "not real" { return 1; };
s = "test \"also fake\" {";
test "bad only when selected" { x = unknownTestValue; };
proof test "false obligation" { affirm 1 = 2; };
reject test "bad grammar" { xx = ; } expect parse "expected a name";
return test(reject);
''')
    original = source.read_bytes()
    assert r('run', source).strip() == '42'
    mir = r('mir', '--ghost-data', source)
    assert 'unknownTestValue' not in mir and 'tersusNative' not in mir
    listed = r('test', '--list', source)
    expect(listed, 'bad only when selected', 'false obligation', 'bad grammar')
    assert 'not real' not in listed and 'also fake' not in listed
    r('test', '--filter', 'bad grammar', source)
    expect(r('test', '--filter', 'bad only', source, fail=True), 'unknownTestValue')
    expect(r('test', '--filter', 'false obligation', source, fail=True), '1 = 2')
    assert source.read_bytes() == original

    for text, error in [
        ('test " " { };', 'blank'),
        ('test "a" { }; test "\\u{61}" { };', 'duplicate'),
        ('test "a\\n" { };', 'control character'),
        ('test "unclosed" {', 'expected }'),
        ('reject test "no expectation" { xx = ; };', 'requires expect'),
        ('reject test "generic" { xx = ; } expect parse "Parse error";', 'specific diagnostic'),
    ]:
        source.write_text(text)
        expect(r('test', '--list', source, fail=2), error)

    for text, error in [
        ('proof test "empty" { // affirm 1 = 1;\n };', 'top-level affirm'),
        ('proof test "assumed" { assume 1 = 2; affirm 1 = 2; };', 'assumption'),
        ('proof test "early" { return 0; affirm 1 = 2; };', 'cannot return'),
        ('proof test "conditional" { if false { affirm 1 = 2; }; };', 'top-level affirm'),
        ('reject test "accepted" { xx = 1; } expect check "unknownTestValue";', 'accepted'),
        ('reject test "wrong phase" { xx = ; } expect check "expected a name";', 'got parse'),
        ('reject test "wrong reason" { xx = ; } expect parse "expected something else";', 'got parse'),
        ('fn broken() -> I64 { return missing; }; reject test "unrelated" { } expect check "missing";', 'baseline'),
    ]:
        source.write_text(text)
        expect(r('test', source, fail=True), error)

    pkg = root / 'samplepkg'
    pkg.mkdir()
    (pkg / 'package.tersus').write_text('')
    (pkg / 'math.tersus').write_text('fn twice(x: I64) -> I64 { return x +| x; };\ntest "sibling" { return 1; };')
    main = pkg / 'main.tersus'
    main.write_text('''import samplepkg::math { twice };
struct Hidden { value: I64 };
test "package case" { item = Hidden { value: twice(21) }; if item.value != 42 { return 1; }; };
return 7;
''')
    assert r('run', main).strip() == '7'
    r('test', main)
    r('test', pkg / 'math.tersus', fail=True)
    source.write_text('test "bare" { if 2 != 2 { return 1; }; };')
    r('--no-prelude', 'test', source)


def check_children_and_batch(root, base_env):
    r = lambda *args, fail=False, env=None, stdin=None: run(*args, fail=fail, env=env or base_env, stdin=stdin)
    source = root / 'sample.tersus'
    source.write_text(r'''import std::process as proc;
struct Counter { value: I64 };
fn increment(n: I64) -> I64 [{ affirm n < 9223372036854775807; }] [{ affirm return = n + 1; }] { return n + 1; };
return proc::exit(19);
test "private \"counter\" λ" {
    c = Counter { value: increment(41) };
    s = "}"; // };
    if c.value != 42 { return 1; };
};
test "skip child" { return 77; };
test "failing child" { return 1; };
test "last child" { return 0 };
proof test "symbolic growth" (n: I64) { x = n / 2; next = increment(x); affirm next > x; };
reject test "type error" { xx = unknownTestValue; } expect check "unknownTestValue";
reject test "invalid theorem" { affirm 1 = 2; } expect proof "1 = 2";
''')
    r('test', '--filter', 'private', source)
    r('test', '--filter', 'symbolic growth', source)
    r('test', '--filter', 'type error', source)
    r('test', '--filter', 'invalid theorem', source)
    # Count completed images, not clang processes (large IR can be split into chunks).
    clang = root / 'clang'
    links = root / 'links'
    clang.write_text('''#!/bin/sh
for arg do
    case "$arg" in */trun-*) echo "$arg" >> "$TEST_LINKS";; esac
done
exec "$TEST_CLANG" "$@"
''')
    clang.chmod(0o755)
    env = dict(base_env, TERSUS_CLANG=str(clang), TEST_LINKS=str(links),
               TEST_CLANG=base_env.get('TERSUS_CLANG', '/usr/bin/clang'))
    children = r('test', '--filter', 'child', source, fail=True, env=env)
    expect(children, 'failing child', 'skip child', 'exit 1')
    assert len(links.read_text().splitlines()) == 1, links.read_text()
    r('test', '--exact', f'{path_id(source)}::last child', source, env=dict(base_env, TERSUS_INPROC_WORKERS='0'))
    plain = root / 'plain.tersus'
    plain.write_text('return 1;')
    assert r('test', '--unit', '--list', '--allow-empty', plain) == ''
    assert r('test', '--list', plain).strip() == path_id(plain)
    assert r('test', '--list', '--unit', '--filter', 'private', source).splitlines() == [
        f'{path_id(source)}::private "counter" λ']
    # A subset sent via stdin may be repeated and shuffled. A broken unselected test
    # must not be compiled into the batch, and a skip must not swallow the next record.
    source.write_text(source.read_text() + 'test "broken" { xx = missing; };')
    ids = [f'{path_id(source)}::{name} child' for name in ('last', 'skip', 'last')]
    links.unlink()
    records = r('test', '--internal-batch', '--unit', source, env=env,
                stdin=('\n'.join(ids) + '\n').encode()).splitlines()
    assert records[1::2] == ids and [line[0] for line in records[::2]] == list('PSP'), records
    assert len(links.read_text().splitlines()) == 1


def regressions(root, base_env):
    r = lambda *args, fail=False, env=None, stdin=None: run(*args, fail=fail, env=env or base_env, stdin=stdin)
    source = root / 'missingField.tersus'
    source.write_text('test "truncated success" { return 256; };\n'
                      'test "truncated skip" { return 333; };')
    expect(r('test', '--unit', source, fail=True), '0 passed, 2 failed')
    source.write_text('import std::sys::alloc { rtAllocBytes };\n'
                      'test "checked teardown" { leaked = rtAllocBytes(32); };')
    expect(r('--freestanding-checked', 'test', source, fail=True), 'values were not freed')
    source.write_text('reject test "not the path" { x = ; } expect parse "missingField";')
    expect(r('test', source, fail=True), 'got parse')
    source.write_text('reject test "not the generated name" { a = String::new(); b = a; a.print(); } expect check "Case0";')
    expect(r('test', source, fail=True), 'got check', 'was moved')
    two = 'reject test "two" { (p, b) = Addr::alloc(1); (q, c) = Addr::alloc(1); return 0; } expect check '
    source.write_text(two + '"Case0";')
    expect(r('test', source, fail=True), 'got check', 'b is a permission', 'c is a permission')
    source.write_text(two + '"c is a permission";')
    r('test', source)
    source.write_text('proof test "closure" { xs = [1]; if any(xs, fn(x) => (*x) > 0) { return 0; }; affirm 1 = 1; };')
    expect(r('test', source, fail=True), 'cannot return')
    source.write_text('proof test "guard" (n: I64) { affirm 1 = 1; if n >= 0 { fn helper() -> I64 { return 1; } } else { return 0; }; affirm n >= 0; };')
    expect(r('test', source, fail=True), 'cannot return')
    source.write_text('proof test "nested helper" { fn helper() -> I64 { return 1; }; affirm 1 = 1; };')
    r('test', source)
    source.write_text('// test: check-pass\ntest "not hidden" { return 1; };')
    for flags in [[], ['--unit']]:
        expect(r('test', '--list', *flags, source, fail=2), 'cannot mix fixture')

    guide = root / 'mixed.md'
    guide.write_text('```tersus test:check-pass\nreturn 0;\n```\n'
                     '```tersus test:check-pass\ntest "hidden" { return 1; }; return 0;\n```\n')
    for flags in [[], ['--list', '--filter', 'mixed.md:1']]:
        expect(r('test', *flags, guide, fail=2), 'cannot mix fixture', 'mixed.md:4')

    source.write_text('// test: parse-fail\n// error: expected }\nfn f() -> I64 { return 0;')
    expect(r('test', '--list', source), 'missingField.tersus')
    assert r('test', '--unit', '--list', '--allow-empty', source) == ''
    r('test', source)

    pkg = root / 'helpers'
    (pkg / 'other').mkdir(parents=True)
    (pkg / 'package.tersus').touch()
    (pkg / 'names.tersus').write_text('fn tersusNativeCase0() -> I64 { return 1; };')
    main = pkg / 'main.tersus'
    main.write_text('test "collision" { };')
    r('test', main)
    other = pkg / 'other' / 'other.tersus'
    other.write_text('struct Boxed { secret: I64 }; fn make() -> Boxed { return Boxed { secret: 1 }; };')
    main.write_text('import helpers::other { make }; test "private" { b = make(); n = b.secret; };')
    expect(r('test', main, fail=True), 'is private')
    # An imported argByte must not redirect every child to the first case.
    other.write_text('fn argByte(i: I64, j: I64) -> I64 { return if j = 0 { 48 } else { -1 }; };')
    main.write_text('import helpers::other { argByte };\n'
                    'test "first" { return 0; }; test "second" { return 1; };')
    result = r('test', main, fail=1)
    expect(result, f'[PASS] {path_id(main)}::first', f'[FAIL] {path_id(main)}::second: exit 1',
           '1 passed, 1 failed')
    other.write_text('fn bogus() -> I64 [{ }] [{ affirm return = 1; }] { assume false; return 0; };')
    main.write_text('import helpers::other { bogus }; proof test "no trust" { x = bogus(); affirm x = 1; };')
    for mode in ['0', '1']:
        expect(r('test', main, fail=True, env=dict(base_env, TERSUS_INPROC_WORKERS=mode)), 'assumptions')

    tests = root / 'tests'
    (tests / 'unit').mkdir(parents=True)
    (tests / 'corpus').mkdir()
    (tests / 'corpus' / 'one.tests').write_text('CASE first\nKIND check-pass\nSOURCE 9\nreturn 0;\nEND\n')
    (tests / 'unit' / 'main.tersus').write_text('test "named" { };')
    (tests / 'unit' / 'helper.tersus').write_text('return 1;')
    flags = ['--repo-root', root, 'test', '--list']
    no_clang = dict(base_env, TERSUS_CLANG='/not-installed')
    expected = ['tests/unit/main.tersus::named']
    assert r(*flags, '--unit', env=no_clang).splitlines() == expected
    assert r(*flags, '--internal-all', env=no_clang).splitlines() == ['tests/corpus/one.tests::first', *expected]
    r(*flags, '--internal-all', source, fail=2)


def public_suites(root, base_env):
    # The synthetic repo owns its test trees and history. It borrows the same
    # compiler tooling as this checkout without changing the repository suites.
    expect(run('test', '--unit', 'tests/unit/counter.tersus', env=base_env), '4 passed, 0 failed')
    repo = Path(__file__).resolve().parents[2]
    for folder in ('tools', 'lib', 'compiler', 'scripts', 'bootstrap'):
        (root / folder).symlink_to(repo / folder, target_is_directory=True)
    (root / 'tests/unit').mkdir(parents=True)
    (root / 'tests/corpus').mkdir(parents=True)
    (root / 'tests/corpus/one.tests').write_text('CASE first\nKIND check-pass\nSOURCE 9\nreturn 0;\nEND\n')
    (root / 'tests/unit/helper.tersus').write_text('return 1;')
    cache = root / 'cache'
    cache.mkdir()
    if original := base_env.get('TERSUS_CACHE_DIR'):
        for path in Path(original).resolve().iterdir():
            if '.tmp.' not in path.name and (path.name.startswith(('validator-', 'std-cache-', 'verdicts-v2-', 'testrun-v1-')) or path.suffix == '.o'):
                (cache / path.name).symlink_to(path)
    main = root / 'tests/unit/main.tersus'
    main.write_text('test "bad" { return 1; }; test "skipped" { return 77; }; test "good" { };')
    flags = ['--repo-root', root, '--cache-dir', cache, 'test']
    env = dict(base_env, TERSUS_ROOT=str(root))
    env.pop('TERSUS_INTEGRATION_WORKER_ACTIVE', None)
    # Two parallel compiler workers share the runner with sibling integration suites;
    # keep each worker at one validation thread to avoid oversubscribing 2-core CI runners.
    unit = run(*flags, '--unit', '-j', '2', '--format', 'jsonl', fail=1,
               env=dict(env, TERSUS_VAL_WORKERS='1'))
    rows = [json.loads(line) for line in unit.splitlines()]
    assert len(rows) == 3, rows
    assert {r['name']: r['status'] for r in rows} == {
        f'tests/unit/main.tersus::{name}': state for name, state in
        [('bad', 'fail'), ('skipped', 'skip'), ('good', 'pass')]}, rows
    identity = 'tests/unit/main.tersus::bad'
    selected = run(*flags, '--all', '--exact', identity, '--format', 'jsonl', fail=1, env=env)
    failure = json.loads(selected)
    assert failure['name'] == identity and failure['status'] == 'fail', failure
    replay = shlex.split(failure['rerun'])
    assert '--all' in replay and '--exact' in replay and identity in replay, replay
    assert replay[0] == str(COMPILER), replay
    expect(run(*replay[1:], fail=1, env=env), identity)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('native declaration tests require assertions')
    lane_workers = int(os.environ.get('TERSUS_VAL_WORKERS', '2') or '2')
    workers = max(2, min(4, lane_workers))
    # Run the four independent groups concurrently with isolated temp roots and private caches.
    with tempfile.TemporaryDirectory(prefix='tersus-natdecl-seed-') as seed_dir:
        original_cache = os.environ.get('TERSUS_CACHE_DIR')
        if not original_cache:
            warm = Path(seed_dir).resolve() / 'warm-cache'
            warm.mkdir()
            run('check', 'examples/hello.tersus', env=dict(os.environ, TERSUS_CACHE_DIR=str(warm)))
            original_cache = str(warm)

        def _run_group(fn, val_workers):
            with tempfile.TemporaryDirectory(prefix=f'tersus-natdecl-{fn.__name__}-') as directory:
                sub_root = Path(directory).resolve()
                sub_cache = seed_private_cache(sub_root, original_cache)
                sub_env = dict(os.environ, TERSUS_CACHE_DIR=str(sub_cache), TERSUS_VAL_WORKERS=str(val_workers))
                fn(sub_root, sub_env)

        groups = [
            (check_children_and_batch, max(2, lane_workers)),
            (public_suites, max(2, lane_workers)),
            (check_basic, 1),
            (regressions, 1),
        ]
        errors = []
        with ThreadPoolExecutor(max_workers=workers) as pool:
            futs = [(fn.__name__, pool.submit(_run_group, fn, vw)) for fn, vw in groups]
            for name, fut in futs:
                try:
                    fut.result()
                except Exception as exc:
                    errors.append(f'{name}:\n{"".join(traceback.format_exception(exc))}')
        if errors:
            raise AssertionError('\n\n'.join(errors))
    print('native test declarations: OK')
