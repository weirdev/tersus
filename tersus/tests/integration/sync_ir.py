#!/usr/bin/env python3
"""Check that atomic orderings reach LLVM IR exactly as requested, with no silent downgrade.

1. Every intrinsic code the atomic table admits is emitted as one instruction with exactly
   that ordering (or ordering pair), width and alignment.
2. Each std::atomic wrapper emits each admitted ordering exactly once, and only those.
3. After clang -O2 folds the wrappers into their callers, a call requesting an ordering
   through any wrapper carries exactly that ordering.
4. Refused codes produce no IR at all.

From tersus/: python3 tests/integration/sync_ir.py ./tersus
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ORDS = ['Relaxed', 'Acquire', 'Release', 'AcqRel', 'SeqCst']
LLVM = dict(zip(ORDS, ['monotonic', 'acquire', 'release', 'acq_rel', 'seq_cst']))
CODE = {o: i for i, o in enumerate(ORDS)}
LOAD_OK = ['Relaxed', 'Acquire', 'SeqCst']
STORE_OK = ['Relaxed', 'Release', 'SeqCst']
FENCE_OK = ['Acquire', 'Release', 'AcqRel', 'SeqCst']
CAS_OK = [('Relaxed', 'Relaxed'), ('Acquire', 'Relaxed'), ('Acquire', 'Acquire'), ('Release', 'Relaxed'),
          ('AcqRel', 'Relaxed'), ('AcqRel', 'Acquire'), ('SeqCst', 'Relaxed'), ('SeqCst', 'Acquire'),
          ('SeqCst', 'SeqCst')]
RMW_OPS = ['xchg', 'add', 'sub', 'and', 'or', 'xor']
WIDTHS = {32: 4, 64: 8}

ATOMIC = re.compile(r'^\s*(?:%\S+ = )?(load atomic|store atomic|atomicrmw|cmpxchg|fence)\b.*$', re.M)
V = r'(?:%[\w.]+|-?\d+)'


def load_re(w, o):
    return rf'load atomic i{w}, ptr {V} {LLVM[o]}, align {WIDTHS[w]}'


def store_re(w, o):
    return rf'store atomic i{w} {V}, ptr {V} {LLVM[o]}, align {WIDTHS[w]}'


def rmw_re(w, op, o):
    return rf'atomicrmw {op} ptr {V}, i{w} {V} {LLVM[o]}, align {WIDTHS[w]}'


def cas_re(w, ok, fail):
    return rf'cmpxchg ptr {V}, i{w} {V}, i{w} {V} {LLVM[ok]} {LLVM[fail]}, align {WIDTHS[w]}'


def fence_re(o):
    return rf'fence {LLVM[o]}'


def body(ir, name):
    # clang leaves identifier-safe names unquoted.
    m = re.search(rf'^define [^\n]*@(?:"fn\.{re.escape(name)}"|fn\.{re.escape(name)})\([^\n]*\n.*?^}}', ir, re.M | re.S)
    assert m, f'missing function {name}'
    return m[0]


def atomics(text):
    return [m[0].strip() for m in ATOMIC.finditer(text)]


def only(text, pattern, where):
    found = atomics(text)
    assert len(found) == 1 and re.search(rf'(?:= |^){pattern}$', found[0]), f'{where}: expected one /{pattern}/, got {found}'


def run(tersus, args, src, tmp, name):
    path = Path(tmp) / f'{name}.tersus'
    path.write_text(src)
    return subprocess.run([str(tersus), *args, str(path)], capture_output=True, text=True, timeout=600)


def intrinsic_program():
    fns, checks = [], []

    def fn(name, expr, pattern):
        fns.append(f'@noinline\nfn {name}(x: Int) -> Int [{{}}] [{{}}] {{\n    return {expr};\n}};\n')
        checks.append((name, pattern))

    for w in WIDTHS:
        for o in LOAD_OK:
            fn(f'ld{w}{o}', f'intrinsic::atomicLoad{w}(x, {CODE[o]})', load_re(w, o))
        for o in STORE_OK:
            fn(f'st{w}{o}', f'intrinsic::atomicStore{w}(x, 7, {CODE[o]})', store_re(w, o))
        for k, op in enumerate(RMW_OPS):
            for o in ORDS:
                fn(f'rmw{w}{op}{o}', f'intrinsic::atomicRmw{w}(x, {k}, 0, {CODE[o]})', rmw_re(w, op, o))
        for ok, fail in CAS_OK:
            fn(f'cas{w}{ok}{fail}', f'intrinsic::atomicCmpXchg{w}(x, 7, 7, {CODE[ok]}, {CODE[fail]})', cas_re(w, ok, fail))
    for o in FENCE_OK:
        fn(f'fence{o}', f'intrinsic::atomicFence({CODE[o]})', fence_re(o))
    calls = ' +% '.join(f'{name}(x)' for name, _ in checks)
    src = ('import std::atomic::atomic { AtomicInt };\n\n' + ''.join(fns)
           + f'a = AtomicInt::new(7);\nx = a.rawAddr();\nreturn {calls};\n')
    return src, checks


WRAPPERS = '''import std::atomic::atomic {
    AtomicBool, AtomicInt, AtomicU32, Ordering,
    cmpxchg32Raw, cmpxchg64Raw, fence, load32Ord, load64Ord, rmw32Add, rmw32Xchg, rmw64Add, rmw64Sub,
    store32Ord, store64Ord
};

'''


def wrapper_program():
    """One @noinline caller per (wrapper, requested ordering); clang -O2 folds the wrapper in."""
    fns, checks = [], []

    def fn(name, params, expr, pattern):
        fns.append(f'@noinline\nfn {name}({params}) -> Int [{{}}] [{{}}] {{\n    return {expr};\n}};\n')
        checks.append((name, pattern))

    A, U, B = 'a: &AtomicInt', 'u: &AtomicU32', 'b: &AtomicBool'
    for o in LOAD_OK:
        fn(f'wld64{o}', A, f'a.load(Ordering::{o})', load_re(64, o))
        fn(f'wld32{o}', U, f'u.load(Ordering::{o})', load_re(32, o))
        fn(f'wldb{o}', B, f'if b.load(Ordering::{o}) {{ 1 }} else {{ 0 }}', load_re(32, o))
        fn(f'wld64r{o}', 'x: Int', f'load64Ord(x, Ordering::{o})', load_re(64, o))
        fn(f'wld32r{o}', 'x: Int', f'load32Ord(x, Ordering::{o})', load_re(32, o))
    for o in STORE_OK:
        fn(f'wst64{o}', A, f'a.store(3, Ordering::{o})', store_re(64, o))
        fn(f'wst32{o}', U, f'u.store(3, Ordering::{o})', store_re(32, o))
        fn(f'wstb{o}', B, f'b.store(true, Ordering::{o})', store_re(32, o))
        fn(f'wst64r{o}', 'x: Int', f'store64Ord(x, 3, Ordering::{o})', store_re(64, o))
        fn(f'wst32r{o}', 'x: Int', f'store32Ord(x, 3, Ordering::{o})', store_re(32, o))
    methods = [('swap', 'xchg'), ('fetchAdd', 'add'), ('fetchSub', 'sub'), ('fetchAnd', 'and'), ('fetchOr', 'or'), ('fetchXor', 'xor')]
    for o in ORDS:
        for m, op in methods:
            fn(f'w{m}64{o}', A, f'a.{m}(5, Ordering::{o})', rmw_re(64, op, o))
            fn(f'w{m}32{o}', U, f'u.{m}(5, Ordering::{o})', rmw_re(32, op, o))
        fn(f'wswapb{o}', B, f'if b.swap(true, Ordering::{o}) {{ 1 }} else {{ 0 }}', rmw_re(32, 'xchg', o))
        for f, w, op in (('rmw64Add', 64, 'add'), ('rmw64Sub', 64, 'sub'), ('rmw32Add', 32, 'add'), ('rmw32Xchg', 32, 'xchg')):
            fn(f'w{f}{o}', 'x: Int', f'{f}(x, 5, Ordering::{o})', rmw_re(w, op, o))
    for ok, fail in CAS_OK:
        req = f'Ordering::{ok}, Ordering::{fail}'
        fn(f'wcas64{ok}{fail}', A, f'a.compareExchange(5, 6, {req}).value', cas_re(64, ok, fail))
        fn(f'wcas32{ok}{fail}', U, f'u.compareExchange(5, 6, {req}).value', cas_re(32, ok, fail))
        fn(f'wcasb{ok}{fail}', B, f'if b.compareExchange(false, true, {req}) {{ 1 }} else {{ 0 }}', cas_re(32, ok, fail))
        fn(f'wcas64r{ok}{fail}', 'x: Int', f'cmpxchg64Raw(x, 5, 6, {req})', cas_re(64, ok, fail))
        fn(f'wcas32r{ok}{fail}', 'x: Int', f'cmpxchg32Raw(x, 5, 6, {req})', cas_re(32, ok, fail))
    for o in FENCE_OK:
        fn(f'wfence{o}', '', f'fence(Ordering::{o})', fence_re(o))
    uses = []
    for name, _ in checks:
        params = re.search(rf'fn {name}\(([^)]*)\)', ''.join(fns))[1]
        arg = {'': '', A: '&a', U: '&u', B: '&b', 'x: Int': 'x'}[params]
        uses.append(f'{name}({arg})')
    src = (WRAPPERS + ''.join(fns) + 'a = AtomicInt::new(5);\nu = AtomicU32::new(5);\nb = AtomicBool::new(false);\n'
           'x = a.rawAddr();\nreturn ' + ' +% '.join(uses) + ';\n')
    return src, checks


def check_wrapper_bodies(ir):
    """Unoptimized: each wrapper emits each admitted ordering once and no other."""
    A = 'std$atomic$atomic$'

    def exact(name, patterns):
        found = atomics(body(ir, name))
        assert len(found) == len(patterns), f'{name}: {found}'
        for p in patterns:
            hits = [f for f in found if re.search(rf'(?:= |^){p}$', f)]
            assert len(hits) == 1, f'{name}: expected one /{p}/, got {found}'

    for w in WIDTHS:
        exact(f'{A}load{w}Ord', [load_re(w, o) for o in LOAD_OK])
        exact(f'{A}store{w}Ord', [store_re(w, o) for o in STORE_OK])
        exact(f'{A}cmpxchg{w}Raw', [cas_re(w, ok, fail) for ok, fail in CAS_OK])
    exact(f'{A}rmw64Add', [rmw_re(64, 'add', o) for o in ORDS])
    exact(f'{A}rmw64Sub', [rmw_re(64, 'sub', o) for o in ORDS])
    exact(f'{A}rmw32Add', [rmw_re(32, 'add', o) for o in ORDS])
    exact(f'{A}rmw32Xchg', [rmw_re(32, 'xchg', o) for o in ORDS])
    exact(f'{A}fence', [fence_re(o) for o in FENCE_OK])
    for m, op in (('fetchSub', 'sub'), ('fetchAnd', 'and'), ('fetchOr', 'or'), ('fetchXor', 'xor')):
        exact(f'<{A}AtomicU32>::{m}', [rmw_re(32, op, o) for o in ORDS])
    for m, op in (('swap', 'xchg'), ('fetchAnd', 'and'), ('fetchOr', 'or'), ('fetchXor', 'xor')):
        exact(f'<{A}AtomicInt>::{m}', [rmw_re(64, op, o) for o in ORDS])
    # The arms a wrapper's contract excludes stop the program instead of picking an ordering.
    trap = re.compile(r'"syscall", "[^"]*"\(i64 231, i64 102\)')
    for name in [f'{A}load32Ord', f'{A}load64Ord', f'{A}store32Ord', f'{A}store64Ord',
                 f'{A}cmpxchg32Raw', f'{A}cmpxchg64Raw', f'{A}fence']:
        assert len(trap.findall(body(ir, name))) == 1, f'{name}: expected one fail-stop arm'


REFUSED = [
    ('intrinsic::atomicFence(0)', 'atomicFence does not admit Relaxed ordering'),
    ('intrinsic::atomicLoad64(x, 2)', 'atomicLoad64 does not admit Release ordering'),
    ('intrinsic::atomicLoad32(x, 3)', 'atomicLoad32 does not admit AcqRel ordering'),
    ('intrinsic::atomicStore64(x, 1, 1)', 'atomicStore64 does not admit Acquire ordering'),
    ('intrinsic::atomicStore32(x, 1, 3)', 'atomicStore32 does not admit AcqRel ordering'),
    ('intrinsic::atomicCmpXchg64(x, 0, 1, 2, 1)', 'atomicCmpXchg64 does not admit the ordering pair (Release, Acquire)'),
    ('intrinsic::atomicCmpXchg32(x, 0, 1, 0, 1)', 'atomicCmpXchg32 does not admit the ordering pair (Relaxed, Acquire)'),
    ('intrinsic::atomicCmpXchg64(x, 0, 1, 1, 4)', 'atomicCmpXchg64 does not admit the ordering pair (Acquire, SeqCst)'),
    ('intrinsic::atomicCmpXchg64(x, 0, 1, 4, 2)', 'atomicCmpXchg64 does not admit the ordering pair (SeqCst, Release)'),
]


def main(tersus):
    clang = shutil.which(os.environ.get('TERSUS_CLANG', 'clang'))
    assert clang, 'clang not found (set TERSUS_CLANG)'
    with tempfile.TemporaryDirectory() as tmp:
        src, checks = intrinsic_program()
        proc = run(tersus, ['llvm'], src, tmp, 'intrinsics')
        assert proc.returncode == 0, proc.stderr
        ir = proc.stdout
        for name, pattern in checks:
            only(body(ir, name), pattern, name)
        print(f'PASS {len(checks)} admitted intrinsic codes emit exactly their ordering, width and alignment')

        src, checks = wrapper_program()
        proc = run(tersus, ['llvm'], src, tmp, 'wrappers')
        assert proc.returncode == 0, proc.stderr
        check_wrapper_bodies(proc.stdout)
        print('PASS each std::atomic wrapper emits each admitted ordering exactly once')
        ll = Path(tmp) / 'wrappers.ll'
        ll.write_text(proc.stdout)
        opt = subprocess.run([clang, '-O2', '-S', '-emit-llvm', '-Wno-override-module', '-x', 'ir', str(ll),
                              '-o', '-'], capture_output=True, text=True, timeout=600)
        assert opt.returncode == 0, opt.stderr
        for name, pattern in checks:
            only(body(opt.stdout, name), pattern, f'{name} (clang -O2)')
        print(f'PASS {len(checks)} wrapper calls carry exactly the requested ordering after inlining')

        def refuse(i):
            expr, message = REFUSED[i]
            proc = run(tersus, ['llvm'], f'import std::atomic::atomic {{ AtomicInt }};\n\na = AtomicInt::new(0);\n'
                       f'x = a.rawAddr();\nreturn {expr};\n', tmp, f'refused{i}')
            assert proc.returncode != 0, f'{expr}: accepted'
            assert message in proc.stderr, f'{expr}: {proc.stderr}'
            assert not atomics(proc.stdout), f'{expr}: emitted {atomics(proc.stdout)}'

        with ThreadPoolExecutor(max_workers=3) as pool:
            list(pool.map(refuse, range(len(REFUSED))))
        print(f'PASS {len(REFUSED)} refused orderings and pairs emit no IR')


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve(strict=True))
