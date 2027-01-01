#!/usr/bin/env python3
"""A Peek can overwrite a known Bool or expose it to a write through a reference."""
import hashlib
import os
import sys
import tempfile
from pathlib import Path

from opt_replay import FLAGS, META, REPO, succeed


SOURCE = '''@noinline
fn setFlag(p: &mut Bool, flag: Bool) -> Int writes(p) { *p = flag; return 0; };
@noinline
fn select(flag: Bool) -> Int {
    b = false;
    k = setFlag(&mut b, flag);
    if b { return 17; };
    return 23;
};
if select(false) = 23 { return select(true); };
return 0;
'''


def exercise(compiler, root):
    source = root / 'input.tersus'
    source.write_text(SOURCE)
    succeed([compiler, 'llvm', source], env=dict(os.environ, TERSUS_DUMP_PASS_DIR=str(root)))
    # A cold cache also captures the validator build.
    call = b'call const fn "setFlag" 2 copy 3 copy 1 4 1\nblock 1\n'
    captures = (path.read_bytes() for path in root.glob('*_em_mono-ownership-emit.req'))
    capture, = (data for data in captures if call in data)
    header, body = capture.split(b'\n', 1)
    prefix = b'pass mono-ownership-emit verify-pruned '
    assert header.startswith(prefix), header
    before, after = body.split(b'assign 3 borrowmut 2 0\n' + call)
    assert before.endswith(b'assign 2 use const bool false\n') and after.startswith(b'switch copy 2 ')

    clang = os.environ.get('TERSUS_CLANG', 'clang')
    runtime = Path(os.environ.get('TERSUS_RUNTIME_SEED_FILE', REPO / 'bootstrap/runtime.ll')).resolve()
    pin = (REPO / 'bootstrap/runtime.sha256').read_text().split()[0]
    assert hashlib.sha256(runtime.read_bytes()).hexdigest() == pin, 'wrong runtime seed'
    request, ir, exe = (root / name for name in ('test.req', 'test.ll', 'test.exe'))
    failures = []
    for name, replacement in (
        ('destination', b'peek 2 use copy 1\n'),
        ('assignref', b'peek 3 borrowmut 2 0\nassignref 3 0 use copy 1\n'),
        ('call edge', b'peek 3 borrowmut 2 0\n' + call),
    ):
        # The same write reaches the switch in this block or across a call edge.
        mir = before + replacement + after
        for mode in (b'replay-no-opt', b'replay-check-opt'):
            request.write_bytes(prefix + mode + b' ' + header[len(prefix):] + b'\n' + mir)
            emitted = succeed([compiler, 'replay-pass', 'em', request, '-o', '-'])
            assert emitted.startswith(META), name
            ir.write_bytes(emitted[len(META):])
            succeed([clang, '-O0', *FLAGS, '-nostdlib', '-static', ir, runtime,
                     REPO / 'bootstrap/entry_fast.ll', '-o', exe])
            result = succeed([exe])
            if result != b'17\n':
                failures.append((name, mode, result))
    assert not failures, failures
    print('Peek destination and mutable borrow: both inputs agree with and without optimization')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('opt_peek_bool requires Python assertions enabled')
    with tempfile.TemporaryDirectory(prefix='tersus-opt-peek-') as tmp:
        exercise(Path(sys.argv[1]).resolve(), Path(tmp))
