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


def range_budget_case(in_caller):
    # More loop-carried definitions than the range worklist can propagate before its cap.
    initialize = ''.join(f'    c{i} = 0;\n' for i in range(30))
    shift = ''.join(f'        c{i} = c{i - 1};\n' for i in range(29, 0, -1))
    branch = 'if c29 > 0 { return 1; }; return 0;'
    callee = 'return c29;' if in_caller else branch
    caller = 'n = f(43 + k); if n > 0 { return 1; }; return 0;' if in_caller else 'return f(43 + k);'
    return f'''@noinline
fn f(m: Int) -> Int [{{ affirm m >= 0; affirm m <= 1000; }}] [{{ }}] {{
{initialize}    t = 0;
    while t < m [{{ affirm t >= 0; affirm t <= m; }}] shrinks m - t {{
{shift}        c0 = 1;
        t = t + 1;
    }};
    {callee}
}};
k = argCount();
if k < 0 || k > 8 {{ return 99; }};
{caller}
'''.encode()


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


def check_borrow_work(stderr, expected):
    prefix = b'[PROF:E0] opt_borrow_work: '
    lines = [line for line in stderr.splitlines() if line.startswith(prefix)]
    if expected is None:
        assert not lines, ('unoptimized replay ran borrow inference', lines)
    else:
        rounds, changed_rounds, params, calls = expected
        fields = f'rounds={rounds} changed={changed_rounds} params={params} calls={calls}'.encode()
        assert lines == [prefix + fields], (expected, lines)


def exercise(tersus, clang, root, *, extra_cases=()):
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

    def compare(name, source, expected, *, pack=False, changed=False, nonreturn=False, trap=False, borrow_work=None, trap_stdout=b'', check_ir=None, edit_body=None):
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
            args = [tersus, 'replay-pass', 'em', replay_req, '-o', '-']
            if borrow_work is None:
                out = succeed(args, env=replay_env)
            else:
                proc = command(args, env=replay_env | {'TERSUS_PROFILE': '1'})
                assert proc.returncode == 0, proc.stderr
                check_borrow_work(proc.stderr, borrow_work if mode == 'replay-check-opt' else None)
                out = proc.stdout
            assert out.startswith(META), f'{name}/{mode}: wrong emission metadata'
            return out[len(META):]

        out = succeed([tersus, 'replay-pass', 'em', req, '-o', '-'], env=env)
        assert out == META + normal, f'{name}: normal replay differs from llvm'
        if edit_body is not None:
            body = edit_body(body)
        optimized = replay('replay-check-opt')
        if edit_body is None:
            assert optimized == normal, f'{name}: verification changed LLVM'
        plain = replay('replay-no-opt')
        if check_ir is not None:
            check_ir(optimized, plain)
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
            assert a[0] not in (None, 0) and a[1] == trap_stdout and expected in a[2], (name, a)
        else:
            assert a == (None if nonreturn else 0, expected, b''), (name, a)
        print(f'{name}: replay and behavior agree', flush=True)
        return optimized, plain

    kind, expected, source = corpus_case('copies.tests', 'testCopies / peeks / immutable borrow of projection across owner overwrite stays sound')
    assert kind == b'KIND run-eq'
    compare('alias', source, expected)
    compare('range-reassigned-cmp', b'''@noinline
fn f(i0: Int, y: Int) -> Int [{ affirm i0 >= 0; affirm i0 <= 1000; affirm y >= 0; affirm y <= 1000; }] [{ }] {
    i = i0;
    c = i < 10;
    i = y;
    if c { if i < 10 { return 1; }; return 2; };
    return 3;
};
k = argCount();
if k < 0 || k > 8 { return 99; };
return f(k, 50 + k);
''', b'2\n')
    compare('range-reassigned-add', b'''@noinline
fn f(i0: Int, y: Int) -> Int [{ affirm i0 >= 0; affirm i0 <= 1000; affirm y >= 0; affirm y <= 1000; }] [{ }] {
    i = i0;
    x = i + 1;
    i = y;
    if x <= 10 { if i <= 9 { return 1; }; return 2; };
    return 3;
};
k = argCount();
if k < 0 || k > 8 { return 99; };
return f(k, 50 + k);
''', b'2\n')
    compare('range-self-assigned-add', b'''@noinline
fn f(i: Int) -> Int [{ affirm i >= 0; affirm i <= 1000; }] [{ }] {
    k = i;
    k = k + 1;
    if k <= 10 { if k <= 9 { return 1; }; return 2; };
    return 3;
};
k = argCount();
if k < 0 || k > 8 { return 99; };
return f(9 + k);
''', b'2\n')
    compare('range-borrowed-cmp', b'''@noinline
fn f(i: Int) -> Int {
    c = i < 10;
    p = &mut c;
    *p = true;
    if c { if i < 10 { return 1; }; return 2; };
    return 3;
};
k = argCount();
if k < 0 || k > 8 { return 99; };
return f(50 + k);
''', b'2\n')
    compare('range-widened-word', b'''@noinline
fn signed(x: I32) -> Int {
    n = x.toInt();
    if n < 0 { return 1; };
    return 0;
};
@noinline
fn unsigned(x: U32) -> Int {
    n = x.toInt();
    if n > 255 { return 2; };
    return 0;
};
k = argCount();
if k < 0 || k > 8 { return 99; };
return signed(I32::from(0 - 1 - k)) +% unsigned(U32::from(1000 + k));
''', b'3\n')
    compare('range-budget-local', range_budget_case(in_caller=False), b'1\n')
    compare('range-budget-return', range_budget_case(in_caller=True), b'1\n')

    def write_return_slot(body):
        # Verified MIR permits a direct write to an Int place with no projections.
        initial = b'assign 0 use const int 3\n'
        end = b'return\nend\n'
        assert body.count(initial + end) == 1, 'unexpected return slot in the test fixture'
        return body.replace(initial + end, initial + b'assignref 0 0 use const int 50\n' + end)

    compare('range-return-write', b'''@noinline
fn f() -> Int { return 3; };
n = f();
if n < 10 { return 1; };
return 2;
''', b'2\n', edit_body=write_return_slot)

    def put_function_in_tuple(body):
        # The wire format also permits a function constant directly in a tuple operand.
        old = b'assign 1 use const fn "f"\nassign 2 maketuple 2 copy 1 const int 7\n'
        assert body.count(old) == 1, 'unexpected tuple operand in the test fixture'
        return body.replace(old, b'assign 2 maketuple 2 const fn "f" const int 7\n')

    compare('range-indirect-call-from-tuple', b'''@noinline
fn f(x: Int) -> Int {
    if x < 10 { return 1; };
    return 2;
};
pair = (f, 7);
(g, unused) = pair;
a = f(3);
b = g(50);
return a *% 10 +% b;
''', b'12\n', edit_body=put_function_in_tuple)
    for name, source, expected in extra_cases:
        compare('extra-' + name, source, expected)
    compare('clone', PURE.encode(), b'3\n', changed=True)
    compare('effects', EFFECT.encode(), b'CBAA3\n')
    compare('pack', PACK.encode(), b'41\n', pack=True)
    kind, expected, source = corpus_case('clone_elision.tests', 'Clone elision preserves trapping helper')
    assert kind == b'KIND run-exit' and expected == b'3'
    compare('trap', source, b'', trap=True)
    compare('nonreturn', NONRETURN.encode(), b'', nonreturn=True)
    compare('borrow-noop', b'return 42;\n', b'42\n', borrow_work=(1, 0, 0, 0))
    # Signature changes alone unlock the next caller, even with no Move rewrites.
    cascade = b'''struct Row { a: Int, b: Int, c: Int, d: Int };
@noinline
fn leaf(x: Row) -> Int { return x.a; };
@noinline
fn relay(x: Row) -> Int { return leaf(x); };
@noinline
fn outer(x: Row) -> Int { return relay(x); };
return outer(Row { a: 42, b: 0, c: 0, d: 0 });
'''
    optimized, plain = compare('borrow-cascade', cascade, b'42\n', borrow_work=(3, 3, 3, 0))
    outer = b'define hidden i64 @"fn.outer"('
    assert b'%l.1' in next(line for line in optimized.splitlines() if line.startswith(outer))
    assert b'%p.1' in next(line for line in plain.splitlines() if line.startswith(outer))

    # A targeted owned-MIR test puts the leaf's Drop directly in its return block.
    # Borrow promotion must leave it there even when CFG cleanup has coalesced the return.
    drop_src = root / 'borrow-drop-cascade.tersus'
    row, sep, body = cascade.partition(b'\n')
    drop_src.write_bytes(row + sep + b'impl Drop for Row { fn drop(self: Self) -> Int { return 0; }; };\n' + body)
    owned = succeed([tersus, 'owned', drop_src], env=env)
    read = b'assign 0 readfield copy 1 "Row" "a"\n'
    chain = read + b'goto 2\nblock 1\nreturn\nblock 2\ndrop 1\ngoto 1\nend\n'
    assert owned.count(chain) == 1, 'unexpected Drop lowering in the test fixture'
    owned = owned.replace(chain, read + b'drop 1\nreturn\nend\n')
    req = root / 'borrow-drop-cascade.req'
    req.write_bytes(b'pass verify\n' + owned)
    succeed([tersus, 'replay-pass', 'em', req], env=env)
    req.write_bytes(b'pass optimize\n' + owned)
    result = command([tersus, 'replay-pass', 'em', req, '-o', '-'], env=env | {'TERSUS_PROFILE': '1'})
    assert result.returncode == 0, result.stderr
    check_borrow_work(result.stderr, (1, 0, 0, 0))
    for callee in (b'leaf', b'relay', b'outer'):
        assert b'call const fn "' + callee + b'" 1 move 1 ' in result.stdout
    assert read + b'drop 1\nreturn\nend\n' in result.stdout, 'leaf Drop must remain in the callee'
    req.write_bytes(b'pass verify\n' + result.stdout)
    succeed([tersus, 'replay-pass', 'em', req], env=env)

    temporary = b'''struct Probe { n: Int };
impl Drop for Probe { fn drop(self: Self) -> Int %s { %s }; };
x = (Probe { n: 3 }).n;
writeByte(66u8);
%s
return x;
'''
    boom = b'import std::io { stdout, Write };\n@noinline\nfn boom(n: Int) -> Int ~ { out = stdout(); flushed = out.flush(); return intrinsic::trap(n); };\n'
    compare('early-drop-overflow', boom + temporary % (b'~', b'return boom(self.n);', b''),
            b'', trap=True, trap_stdout=b'B')
    nested = boom + b'''struct Inner { n: Int };
impl Drop for Inner { fn drop(self: Self) -> Int ~ { return boom(self.n); }; };
struct Outer { x: Int, inner: Inner };
x = (Outer { x: 42, inner: Inner { n: 3 } }).x;
writeByte(66u8);
return x;
'''
    compare('early-drop-nested', nested, b'', trap=True, trap_stdout=b'B')
    spin = b'import std::io { stdout, Write };\n@noinline\nfn spin(n: Int) -> Int ~ { while n > 0 ~ { }; return 0; };\n'
    compare('early-drop-nonreturn', spin + temporary % (b'~', b'return spin(self.n);', b'out = stdout(); flushed = out.flush();'),
            b'B', nonreturn=True)
    compare('early-drop-io', temporary % (b'', b'writeByte(68u8); return 0;', b''), b'BD3\n')

    def drop_moved(optimized, plain):
        def order(ir):
            header = next(line for line in ir.splitlines() if line.startswith(b'define ') and b'@tersus_main()' in line)
            entry = ir.split(header + b'\n', 1)[1].split(b'\n}', 1)[0]
            return entry.index(b'call void @"drop.Probe"(') < entry.index(b'call i64 @tersus_writeByte(')
        assert order(optimized) and not order(plain), 'trivial Drop should still move'

    compare('early-drop-trivial', temporary % (b'', b'return 0;', b''), b'B3\n', check_ir=drop_moved)

    literal = b'''struct Wrapped { items: List<Int> };
%s
w = Wrapped { items: [10, 20, 30] };
writeByte(66u8);
return size(w.items);
'''
    bomb = boom
    destructor = b'impl Drop for Wrapped { fn drop(self: Self) -> Int ~ { return boom(size(self.items)); }; };'
    compare('literal-custom-drop', bomb + literal % destructor, b'', trap=True, trap_stdout=b'B')
    optimized, plain = compare('literal-storage-only', literal % b'', b'B3\n')
    alloc = b'call ptr @tersus_addr_alloc(i64 3, i64 8)'
    assert alloc in plain and alloc not in optimized, 'ordinary readonly literal should still use static storage'

    # Rename the concrete sequence fields consistently in verified owned MIR. This
    # exercises the layout/role check without overriding the validator's stdlib.
    fixture = root / 'literal-storage-only'
    captured, = fixture.glob('*_em_mono-ownership-emit.req')
    req = root / 'literal-storage-role.req'
    req.write_bytes(b'pass mono-ownership-verify\n' + captured.read_bytes().partition(b'\n')[2])
    owned = succeed([tersus, 'replay-pass', 'em', req, '-o', '-'], env=env)
    owner = b'"std$core$types$List<Int>"'
    rename = {b'"addr"': b'"backing"', b'"len"': b'"used"', b'"cap"': b'"reserved"'}

    def renamed(line):
        if owner in line and (line.startswith(b'struct ') or b' readfield ' in line or b' makedata ' in line):
            for before, after in rename.items():
                line = line.replace(before, after)
        return line

    role_fixture = b''.join(map(renamed, owned.splitlines(keepends=True)))
    assert b'struct ' + owner + b' 3 "backing" addr int "used" int "reserved" int' in role_fixture

    def optimize_owned(mir):
        req.write_bytes(b'pass verify\n' + mir)
        succeed([tersus, 'replay-pass', 'em', req, '-o', '-'], env=env)
        req.write_bytes(b'pass optimize\n' + mir)
        result = succeed([tersus, 'replay-pass', 'em', req, '-o', '-'], env=env)
        req.write_bytes(b'pass verify\n' + result)
        succeed([tersus, 'replay-pass', 'em', req, '-o', '-'], env=env)
        return result.rsplit(b'\nmain ', 1)[1]

    role_main = optimize_owned(role_fixture)
    assert any(line.startswith(b'peek ') and b' listop staticList ' in line for line in role_main.splitlines())
    # The same registered role must refuse a destructor with a potentially trapping body.
    drop = b'\nfunction "<std$core$types$List as std$core$ownership$Drop>::drop<Int>" '
    prefix, found, tail = role_fixture.partition(drop)
    body, end, rest = tail.partition(b'\nend\n')
    free = next(line for line in body.splitlines() if line.startswith(b'assign 0 listop addrFree '))
    assert found and end and body.count(free) == 1
    body = body.replace(free, free + b'\nassign 0 binary mul const int 3 const int 4611686018427387904')
    retained = optimize_owned(prefix + found + body + end + rest)
    assert any(line.startswith(b'assign ') and b' listop staticList ' in line for line in retained.splitlines())
    print('literal-storage-role: renamed fields elide; unproved Drop keeps owned storage', flush=True)

    req = root / 'ordinary-emit.req'
    req.write_bytes(b'pass emit replay-no-opt\n')
    proc = command([tersus, 'replay-pass', 'em', req], env=env)
    assert proc.returncode and b'unknown emit option: replay-no-opt' in proc.stderr, proc.stderr


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('opt_replay requires Python assertions enabled')
    with tempfile.TemporaryDirectory(prefix='tersus-opt-replay-') as tmp:
        exercise(Path(sys.argv[1]).resolve(), os.environ.get('TERSUS_CLANG', '/usr/bin/clang'), Path(tmp))
