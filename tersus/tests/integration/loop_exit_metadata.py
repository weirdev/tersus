#!/usr/bin/env python3
"""Check lexical exit transport using compiler-produced proof MIR."""

import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


LOOPS = '''\
fn direct(n: Int) -> Int [{ affirm n >= 0; }] [{ affirm return = 17; }] {
    i = n;
    while i > 0 shrinks i { i = i - 1; if i = 2 { break; }; };
    return 17;
};
fn nested<..T>(xs: &..T) -> Int {
    s = 0;
    for p in 0..size(xs) [{ affirm p >= 0; }] {
        for q in 0..size(xs) {
            j = 1;
            while j > 0 shrinks j { j = j - 1; };
            if size(xs) > 0 { s = s +| 1; } else {
                k = 1;
                while k > 0 shrinks k { k = k - 1; };
            };
        };
    };
    return s;
};
return direct(6) +| nested(1, true) +| nested();
'''

COROUTINE = '''\
import std::future::future { ready };
import std::async::block { blockOn };
async fn copied(n: Int) -> Int ~ {
    i = n;
    while i > 0 shrinks i { i = i - 1; };
    return i;
};
async fn dispatched(n: Int) -> Int ~ {
    i = 0;
    while i < n [{ affirm i >= 0; }] ~ { i = await ready(i +| 1); };
    return i;
};
return blockOn(copied(3)) +| blockOn(dispatched(4));
'''


def fn_rows(mir, name):
    start = re.search(rf'^function "{re.escape(name)}" .*\n', mir, re.M)
    assert start, name
    return mir[start.end():].partition('\nend\n')[0]


def check_exits(mir, name, count, exact=None):
    fn = fn_rows(mir, name)
    rows = [line for line in fn.splitlines() if line.startswith('loop ')]
    assert len(rows) == count, (name, rows)
    roles = []
    for row in rows:
        header, body, exit = map(int, re.fullmatch(
            r'loop (\d+) body (\d+) invariant \d+ termination (?:\d+|none) exit (\d+) env .*', row
        ).groups())
        assert len({header, body, exit}) == 3, row
        block = fn.partition(f'\nblock {header}\n')[2].partition('\nblock ')[0]
        # These fixtures have direct, non-negated guards (including the dispatch guard).
        assert re.search(rf'^switch .* {body} {exit}$', block, re.M), (name, row)
        assert f'\nblock {exit}\n' in fn, (name, row)
        roles.append((header, body, exit))
    if exact is not None:
        assert roles == exact, (name, roles)
    return roles


def latest(dump, label):
    return max(dump.glob(f'*_em_{label}.req'), key=lambda p: int(p.name.split('_')[1]))


def cache_dir(directory):
    env_cache = os.environ.get('TERSUS_CACHE_DIR')
    return Path(env_cache) if env_cache else directory / 'cache'


def capture(binary, repo, directory, name, src, extra_flags=()):
    dump = directory / name
    dump.mkdir()
    source = directory / f'{name}.tersus'
    source.write_text(src)
    env = dict(os.environ, TERSUS_INPROC_WORKERS='0', TERSUS_DUMP_PASS_DIR=str(dump))
    cmd = [binary, '--repo-root', repo, '--cache-dir', cache_dir(directory), *extra_flags, 'check', source]
    verified = subprocess.run(cmd, env=env, capture_output=True, check=True, text=True)
    assert verified.stdout.strip() == 'OK', verified
    request = latest(dump, 'validation-encode').read_text()
    first, count, mir = request.split('\n', 2)
    assert first.startswith('pass validation-') and count.startswith('program '), first
    assert mir.startswith('tersus-mir 4\n'), mir[:60]
    return dump, first, mir


def check_reader(binary, repo, directory, first, mir):
    fn = fn_rows(mir, 'direct')
    row = next(line for line in fn.splitlines() if line.startswith('loop '))
    variants = [
        mir.replace('tersus-mir 4\n', 'tersus-mir 3\n', 1),
        mir.replace(row, re.sub(r' exit \d+ ', ' ', row), 1),
        mir.replace(row, re.sub(r' exit \d+ ', ' exit unknown ', row), 1),
        mir.replace(row, re.sub(r' exit \d+ ', ' exit 999999 ', row), 1),
    ]
    req = directory / 'validation-encode.req'
    env = dict(os.environ, TERSUS_INPROC_WORKERS='0')
    env.pop('TERSUS_DUMP_PASS_DIR', None)
    cmd = [binary, '--repo-root', repo, 'replay-pass', 'em', req, '-o', '-']
    for index, body in enumerate([mir, *variants]):
        req.write_text(f'{first}\nprogram {len(body.splitlines())}\n{body}')
        result = subprocess.run(cmd, env=env, capture_output=True)
        if index == 0:
            assert result.returncode == 0 and result.stdout.startswith(b'OK '), result.stderr
        else:
            assert result.returncode != 0 and not result.stdout, result
            assert b'validation encode could not read proof MIR' in result.stderr, result.stderr


def check_backend_readback(binary, repo, directory, exact):
    env = dict(os.environ, TERSUS_INPROC_WORKERS='1', TERSUS_PROFILE='1')
    env.pop('TERSUS_DUMP_PASS_DIR', None)
    cli = [binary, '--repo-root', repo, '--cache-dir', cache_dir(directory)]
    # LOOPS uses no prelude; omitting prelude keeps the checked-heap readback MIR compact.
    typed = subprocess.run([*cli, '--no-prelude', 'mir', '--ghost-data', directory / 'loops.tersus'],
                           env=env, capture_output=True, check=True, text=True)
    assert '[PROF:E0] link_merge:' in typed.stderr and '[PROF] link_parse:' not in typed.stderr, typed.stderr
    check_exits(typed.stdout, 'nested[Int, Bool]', 4, exact)

    framed = subprocess.run([*cli, '--no-prelude', 'mir', '--ghost-data', directory / 'loops.tersus'],
                            env=env | {'TERSUS_INPROC_WORKERS': '0'}, capture_output=True, check=True, text=True)
    assert '[PROF] link_parse:' in framed.stderr, framed.stderr
    check_exits(framed.stdout, 'nested[Int, Bool]', 4, exact)
    framed_mir = framed.stdout
    # Exercise both valid unavailable spellings at the boundary. Only the inert
    # annotations in a copy of the compiler's linked MIR change; no frame is encoded from it.
    lines = fn_rows(framed_mir, 'nested[Int, Bool]').splitlines()
    rows = [line for line in lines if line.startswith('loop ')]
    for row, state in zip(rows, ('pruned', 'absorbed')):
        framed_mir = framed_mir.replace(row, re.sub(r' exit \d+ ', f' exit {state} ', row), 1)
    mir_path = directory / 'ownership-readback.mir'
    mir_path.write_text(framed_mir)
    helper = Path(__file__).with_name('loop_exit_readback.tersus')
    result = subprocess.run([
        *cli, '-O1', '--package-root', f'data={repo / "lib/data"}',
        '--package-root', f'mir={repo / "lib/mir"}', '--package-root', f'compiler={repo / "compiler"}',
        '--freestanding-checked', 'run', helper, mir_path, binary,
    ], env=env, capture_output=True, text=True)
    expected_stdout = [
        'erasure merge-back: exact proof rows',
        'framed MIR2 ownership restoration: exact proof rows',
        'in-memory ownership with restored receipt: exact proof rows',
        'native projection: no proof rows',
        '0',
    ]
    assert result.returncode == 0 and result.stdout.splitlines() == expected_stdout, (
        result.returncode, result.stdout, result.stderr[-4000:]
    )
    print(result.stdout.rstrip())


def main():
    repo = Path(__file__).resolve().parents[2]
    binary = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory(prefix='tersus-loop-exit-') as tmp:
        directory = Path(tmp)
        dump, first, linked = capture(binary, repo, directory, 'loops', LOOPS, ('--no-prelude',))
        lowered = next(p.read_text() for p in dump.glob('*_em_finish-lowered.req')
                       if b'\nfunction "direct" ' in p.read_bytes())
        original = check_exits(lowered, 'direct', 1)
        assert check_exits(linked, 'direct', 1) == original
        generic = check_exits(linked, 'nested', 4)
        copies = check_exits(linked, 'nested[Int, Bool]', 4)
        assert len({exit for _, _, exit in copies}) == 4
        assert {header for header, _, _ in generic}.isdisjoint(header for header, _, _ in copies)
        check_exits(linked, 'nested[]', 0)
        check_backend_readback(binary, repo, directory, copies)
        check_reader(binary, repo, directory, first, linked)
        _, _, coro = capture(binary, repo, directory, 'coroutine', COROUTINE)
        check_exits(coro, '<copied$Future as std$future$future$Future>::poll', 1)
        check_exits(coro, '<dispatched$Future as std$future$future$Future>::poll', 1)
    print('Lexical exits: lowering, linking, nested packs, coroutine copy/dispatch and proof-MIR reader passed')


if __name__ == '__main__':
    main()
