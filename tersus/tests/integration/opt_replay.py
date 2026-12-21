#!/usr/bin/env python3
"""Compare checked optimized emission with unoptimized emission of a captured production request."""
import hashlib
import os
import subprocess
import sys
import tempfile
from pathlib import Path


REPO = Path(__file__).resolve().parents[2]
META = b'tersus-emit 1 hosted 0\n'
FLAGS = ('-ffreestanding', '-fno-builtin', '-Wno-override-module')
PURE = '''struct Payload { n: Int };
impl Drop for Payload { fn drop(self: Self) -> Int { return 0; }; };
impl Clone for Payload {
    @noinline
    fn clone(self: &Self) -> Self [{ }] [{ affirm return === self; }] {
        return Payload { n: self.n };
    };
};
x = Payload { n: 3 };
y = clone(x);
return y.n;
'''
EFFECT = '''struct Marker { c: Byte };
impl Drop for Marker { fn drop(self: Self) -> Int { writeByte(self.c); return 0; }; };
impl Clone for Marker {
    fn clone(self: &Self) -> Self [{ }] [{ affirm return === self; }] {
        writeByte(67u8);
        return Marker { c: self.c };
    };
};
a = Marker { c: 65u8 };
b = clone(a);
c = Marker { c: 66u8 };
return 3;
'''
PACK = '''fn make(n: Int) -> Closure<fn() -> Int> { return move fn(&self) -> Int => n; };
f = make(41);
return f();
'''
NONRETURN = '''@noinline
fn spin(n: Int) -> Int ~ { while n > 0 ~ { }; return 0; };
return spin(3);
'''


def command(args, *, env=None, timeout=90):
    return subprocess.run(args, cwd=REPO, env=env, capture_output=True, timeout=timeout)


def succeed(args, **kwargs):
    proc = command(args, **kwargs)
    if proc.returncode:
        raise AssertionError(f'{args}: exit {proc.returncode}\n{proc.stderr.decode(errors="replace")}')
    return proc.stdout


def corpus_case(file, name):
    header = f'CASE {name}\n'.encode()
    case = (REPO / 'tests/corpus' / file).read_bytes().split(header, 1)[1]
    kind, _, fields = case.partition(b'\n')
    expect_len, _, body = fields.partition(b'\n')
    assert expect_len.startswith(b'EXPECT ')
    n = int(expect_len[7:])
    source_len, _, source = body[n + 1:].partition(b'\n')
    assert source_len.startswith(b'SOURCE ')
    return kind, body[:n], source[:int(source_len[7:])]


def exercise(tersus, clang, root):
    env = os.environ.copy()
    env.pop('TERSUS_DUMP_PASS_DIR', None)
    env.pop('TERSUS_INPROC_WORKERS', None)
    runtime = Path(env.get('TERSUS_RUNTIME_SEED_FILE', REPO / 'bootstrap/runtime.ll')).resolve()
    expected = (REPO / 'bootstrap/runtime.sha256').read_text().split()[0]
    assert hashlib.sha256(runtime.read_bytes()).hexdigest() == expected, 'wrong runtime seed'
    rt_obj, entry_obj, checked_obj = (root / (name + '.o') for name in ('runtime', 'entry', 'checked'))
    checked = root / 'checked.ll'
    checked.write_text('@tersus_entry_checked_flag = dso_local global i64 1\n')
    for source, obj in ((runtime, rt_obj), (REPO / 'bootstrap/entry_fast.ll', entry_obj), (checked, checked_obj)):
        succeed([clang, '-O2', *FLAGS, '-c', source, '-o', obj])

    def observe(ir, directory, mode, nonreturn):
        file, obj, exe = (directory / (mode + ext) for ext in ('.ll', '.o', '.exe'))
        file.write_bytes(ir)
        succeed([clang, '-O0', *FLAGS, '-c', file, '-o', obj])
        succeed([clang, '-nostdlib', '-static', '-o', exe, obj, rt_obj, entry_obj, checked_obj])
        try:
            proc = command([exe], timeout=1 if nonreturn else 10)
            return proc.returncode, proc.stdout, proc.stderr
        except subprocess.TimeoutExpired as exc:
            if not nonreturn:
                raise
            return None, exc.stdout or b'', exc.stderr or b''

    def compare(name, source, expected, *, pack=False, changed=False, nonreturn=False, trap=False):
        directory = root / name
        directory.mkdir()
        file = directory / 'input.tersus'
        file.write_bytes(source)
        normal = succeed([tersus, 'llvm', file], env=env)
        pipe = succeed([tersus, 'llvm', file], env=env | {'TERSUS_DUMP_PASS_DIR': str(directory)})
        assert normal == pipe, f'{name}: direct/pipe LLVM mismatch'
        req, = directory.glob('*_em_mono-ownership-emit.req')
        raw = req.read_bytes()
        header, nl, body = raw.partition(b'\n')
        words = header.split(b' ', 3)
        assert words[:3] == [b'pass', b'mono-ownership-emit', b'verify-pack-pruned' if pack else b'verify-pruned'], header
        assert len(words) == 4 and nl

        def replay(mode, *, framed=False):
            replay_req = directory / (mode + '.req')
            replay_req.write_bytes(b' '.join([*words[:3], mode.encode(), words[3]]) + nl + body)
            replay_env = env | {'TERSUS_INPROC_WORKERS': '0'} if framed else env
            out = succeed([tersus, 'replay-pass', 'em', replay_req, '-o', '-'], env=replay_env)
            assert out.startswith(META), f'{name}/{mode}: wrong emission metadata'
            return out[len(META):]

        out = succeed([tersus, 'replay-pass', 'em', req, '-o', '-'], env=env)
        assert out == META + normal, f'{name}: normal replay differs from llvm'
        optimized = replay('replay-check-opt')
        assert optimized == normal, f'{name}: verification changed LLVM'
        plain = replay('replay-no-opt')
        if pack:
            # Neither replay mode may bypass the fused path's initial verification.
            invalid = body.replace(b' packclosure move ', b' packclosure copy ', 1)
            assert invalid != body
            bad = directory / 'invalid-packed-capture.req'
            for mode in (b'replay-check-opt', b'replay-no-opt'):
                bad.write_bytes(b' '.join([*words[:3], mode, words[3]]) + nl + invalid)
                proc = command([tersus, 'replay-pass', 'em', bad, '-o', '-'], env=env)
                assert proc.returncode == 2 and not proc.stdout and b'packclosure must move a capture local' in proc.stderr, proc.stderr
        if changed:
            symbol = b'@"fn.<Payload as std$core$ownership$Clone>::clone"('
            calls = lambda ir: any(b'call ' in line and symbol in line for line in ir.splitlines())
            assert calls(plain) and not calls(optimized), 'comparison did not exercise a real rewrite'
            assert replay('replay-check-opt', framed=True) == optimized
            assert replay('replay-no-opt', framed=True) == plain
            for invalid in (
                b' '.join([*words[:2], b'verify', b'replay-no-opt', words[3]]),
                header + b' replay-no-opt',
            ):
                bad = directory / 'misplaced-replay.req'
                bad.write_bytes(invalid + nl + body)
                proc = command([tersus, 'replay-pass', 'em', bad, '-o', '-'], env=env)
                assert proc.returncode and not proc.stdout and b'unknown emit option: replay-no-opt' in proc.stderr, proc.stderr
        a = observe(optimized, directory, 'optimized', nonreturn)
        b = observe(plain, directory, 'plain', nonreturn)
        assert a == b, f'{name}: optimized {a!r} differs from unoptimized {b!r}'
        if trap:
            assert a[0] not in (None, 0) and expected in a[2], (name, a)
        else:
            assert a == (None if nonreturn else 0, expected, b''), (name, a)
        print(f'{name}: replay and behavior agree', flush=True)

    kind, expected, source = corpus_case('copies.tests', 'testCopies / peeks / immutable borrow of projection across owner overwrite stays sound')
    assert kind == b'KIND run-eq'
    compare('alias', source, expected)
    compare('clone', PURE.encode(), b'3\n', changed=True)
    compare('effects', EFFECT.encode(), b'CBAA3\n')
    compare('pack', PACK.encode(), b'41\n', pack=True)
    kind, expected, source = corpus_case('clone_elision.tests', 'Clone elision preserves checked overflow in a helper')
    assert kind == b'KIND run-fail'
    compare('trap', source, expected, trap=True)
    compare('nonreturn', NONRETURN.encode(), b'', nonreturn=True)

    req = root / 'ordinary-emit.req'
    req.write_bytes(b'pass emit replay-no-opt\n')
    proc = command([tersus, 'replay-pass', 'em', req], env=env)
    assert proc.returncode and b'unknown emit option: replay-no-opt' in proc.stderr, proc.stderr


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('opt_replay requires Python assertions enabled')
    with tempfile.TemporaryDirectory(prefix='tersus-opt-replay-') as tmp:
        exercise(Path(sys.argv[1]).resolve(), os.environ.get('TERSUS_CLANG', '/usr/bin/clang'), Path(tmp))
