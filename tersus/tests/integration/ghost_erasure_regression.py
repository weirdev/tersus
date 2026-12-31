#!/usr/bin/env python3
import re
import subprocess
import sys
import tempfile
from pathlib import Path


TERSUS = Path(sys.argv[1]).resolve()


def run_tersus(*args, check=True):
    proc = subprocess.run(
        [str(TERSUS), *args],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        timeout=120,
    )
    if check and proc.returncode != 0:
        raise AssertionError(f'{args}: exit {proc.returncode}\nstdout:\n{proc.stdout}\nstderr:\n{proc.stderr}')
    return proc


def llvm_fn_body(ir, symbol):
    m = re.search(rf'^define [^\n]*@{re.escape(symbol)}\([^\n]*\n.*?^}}', ir, re.M | re.S)
    assert m, f'missing LLVM definition for {symbol}'
    return m[0]


def test_bug_a_late_ghost_type_after_return(tmp):
    pkg = tmp / 'latepkg'
    pkg.mkdir()
    (pkg / 'package.tersus').write_text('')
    (pkg / 'aEntry.tersus').write_text(
        '''import latepkg::zTypes { LateGhost, LateGhostEnum };

@noinline
fn useLate(g: &LateGhost, e: &LateGhostEnum, x: Int) -> Int [{ }] [{ affirm return = x; }] {
    return x;
};

g = LateGhost { x: 42 };
e = LateGhostEnum::A { k: 9 };
r = useLate(&g, &e, 7);
return r;
'''
    )
    (pkg / 'zTypes.tersus').write_text(
        '''pub ghost struct LateGhost { pub x: Int };
pub ghost enum LateGhostEnum { A { k: Int }, B };
'''
    )

    mir = run_tersus('mir', '--ghost-data', str(pkg / 'aEntry.tersus')).stdout
    assert 'ghosttype "LateGhost"' in mir, 'LateGhost missing from MIR ghosttype table'
    assert 'ghosttype "LateGhostEnum"' in mir, 'LateGhostEnum missing from MIR ghosttype table'

    ir = run_tersus('llvm', str(pkg / 'aEntry.tersus')).stdout
    use_late = llvm_fn_body(ir, '"fn.useLate"')
    header = use_late.splitlines()[0]
    assert 'ptr ' not in header, f'LateGhost/LateGhostEnum leaked pointer param into useLate:\n{header}'
    main_ir = llvm_fn_body(ir, 'tersus_main')
    assert 'alloca [1 x i64]' not in main_ir, f'LateGhost leaked stack alloca into tersus_main:\n{main_ir}'
    assert 'call i64 @"fn.useLate"(i64 7)' in main_ir, f'unexpected call to useLate in tersus_main:\n{main_ir}'

    out = run_tersus('--freestanding-checked', 'run', str(pkg / 'aEntry.tersus')).stdout
    assert out == '7\n', f'unexpected runtime output: {out!r}'


def test_bug_b_dead_ghost_temps_overflow_and_clones(tmp):
    src = tmp / 'ghost_temps.tersus'
    src.write_text(
        '''ghost struct GhostS { pub k: Int };

ghost fn gfn(a: Int, b: Int, c: Int) -> Int
    [{ affirm a >= -1000000000; affirm a <= 1000000000; affirm b >= -1000000000; affirm b <= 1000000000; affirm c >= -1000000000; affirm c <= 1000000000; }]
    [{ affirm return = a + b + c; }]
{
    return a + b + c;
};

@noinline
fn pureHelper(n: Int) -> Int [{ affirm n >= -1000000000; affirm n <= 1000000000; }] [{ affirm return = n + 1; }] {
    return n + 1;
};

@noinline
fn target(x: Int, a: Int, b: Int, xs: &List<Int>, m: &HashMap<Int, Int>) -> Int
    [{ affirm size(*xs) > 0; affirm size(*xs) <= 1000000; affirm x >= -1000000; affirm x <= 1000000; affirm a >= -1000000; affirm a <= 1000000; affirm b >= -1000000; affirm b <= 1000000; affirm get(*xs, 0) >= -1000000; affirm get(*xs, 0) <= 1000000; }]
    [{ }]
{
    ghost q = GhostS { k: x - 1 };
    q2 = GhostS { k: a - b };
    ghost d = gfn(x + 1, a + b, get(*xs, 0));
    d2 = gfn(a + b, x - 1, size(*xs));
    ghost s = clone(*xs);
    ghost ms = clone(*m);
    ghost ph = pureHelper(x);
    let ghost y: Int = a - b;
    affirm q.k = x - 1;
    affirm q2.k = a - b;
    affirm s === *xs;
    affirm ms === *m;
    affirm ph = x + 1;
    affirm y = a - b;
    return 0;
};

xs = [10, 20];
m = HashMap::new();
m.insert(1, 2);
lo = 0 - 1000000;
return target(lo, lo, lo, &xs, &m);
'''
    )

    ir = run_tersus('llvm', str(src)).stdout
    body = llvm_fn_body(ir, '"fn.target"')
    for forbidden in (
        'ssub.with.overflow',
        'sadd.with.overflow',
        '@tersus_overflow',
        'sub nsw',
        'add nsw',
        'listGet',
        'listLen',
        'pureHelper',
        'Clone>::clone',
        'drop.',
    ):
        assert forbidden not in body, f'erased ghost expression leaked {forbidden!r} into fn.target:\n{body}'

    out = run_tersus('--freestanding-checked', 'run', str(src)).stdout
    assert out == '0\n', f'expected 0 without overflow trap, got {out!r}'


def test_negative_controls(tmp):
    # 1. Real runtime subtraction MUST keep checked overflow trap.
    rt_sub = tmp / 'rt_sub.tersus'
    rt_sub.write_text(
        '''@noinline
fn rtSub(x: Int) -> Int [{ affirm x >= -1000000; affirm x <= 1000000; }] [{ }] {
    y = x - 1;
    return y;
};
n = readByte();
if n >= -1000000 && n <= 1000000 { return rtSub(n); };
return 0;
'''
    )
    ir = run_tersus('llvm', str(rt_sub)).stdout
    body = llvm_fn_body(ir, '"fn.rtSub"')
    assert 'sub nsw i64' in body, f'runtime y = x - 1 lost sub nsw i64:\n{body}'

    # 2. Reading an explicit ghost local in runtime code is rejected (with and without prelude).
    esc = tmp / 'ghost_escape.tersus'
    esc.write_text('ghost x = 1;\nreturn x;\n')
    for extra in ((), ('--no-prelude',)):
        proc = run_tersus(*extra, 'check', str(esc), check=False)
        assert proc.returncode != 0, f'expected checkghost rejection for {extra}'
        assert 'a ghost value cannot be returned from a runtime function' in proc.stderr, proc.stderr

    # 3. Ghost binding flowing into an existing runtime variable is rejected.
    flow = tmp / 'ghost_flow.tersus'
    flow.write_text('x = 1;\nghost x = 2;\nreturn x;\n')
    proc = run_tersus('check', str(flow), check=False)
    assert proc.returncode != 0, 'expected checkghost rejection for ghost into runtime var'
    assert 'a ghost value cannot flow into a runtime variable' in proc.stderr, proc.stderr

    # 4. Let ghost escaping to runtime is rejected.
    let_esc = tmp / 'let_ghost_escape.tersus'
    let_esc.write_text('let ghost x = 1;\ny = x + 1;\nreturn y;\n')
    proc = run_tersus('check', str(let_esc), check=False)
    assert proc.returncode != 0, 'expected checkghost rejection for let ghost escape'
    assert 'a ghost value cannot be returned from a runtime function' in proc.stderr, proc.stderr

    # 5. Impure runtime side effects in explicit runtime-typed ghost bindings are rejected.
    impure_io = tmp / 'ghost_impure_io.tersus'
    impure_io.write_text('ghost bad = writeByte(65u8);\nreturn 0;\n')
    proc = run_tersus('check', str(impure_io), check=False)
    assert proc.returncode != 0, 'expected rejection for impure IO in ghost binding'
    assert 'a ghost binding cannot perform runtime side effects' in proc.stderr, proc.stderr

    impure_mut = tmp / 'ghost_impure_mut.tersus'
    impure_mut.write_text(
        '''fn bump(r: &mut Int) -> Int writes(r) { *r = *r + 1; return *r; };
a = 0;
ghost bad = bump(&mut a);
return a;
'''
    )
    proc = run_tersus('check', str(impure_mut), check=False)
    assert proc.returncode != 0, 'expected rejection for &mut call in ghost binding'
    assert 'a ghost binding cannot mutate runtime state through a mutable reference' in proc.stderr, proc.stderr

    # 6. Side-effecting runtime operations returning a ghost permission (Addr::write) MUST keep running.
    addr_write = tmp / 'ghost_addr_write.tersus'
    addr_write.write_text(
        '''(p, ghost blk) = Addr::alloc(1);
ghost blk = Addr::write(p, 0, 123, blk);
v = Addr::get(p, 0, blk);
ghost blk = Addr::dropValue(p, 0, blk);
d = Addr::free(p, blk);
return v + d;
'''
    )
    out = run_tersus('--freestanding-checked', 'run', str(addr_write)).stdout
    assert out == '123\n', f'Addr::write returning ghost Block lost runtime effect: {out!r}'

    # 7. --no-prelude BlockExpr ghost escape is caught via St.hasGhostBinding.
    blk_esc = tmp / 'ghost_block_escape.tersus'
    blk_esc.write_text('return { ghost x = 1; x };\n')
    proc = run_tersus('--no-prelude', 'check', str(blk_esc), check=False)
    assert proc.returncode != 0, 'expected --no-prelude BlockExpr ghost escape rejection'
    assert 'a ghost value cannot be returned from a runtime function' in proc.stderr, proc.stderr

    # 8. Reassignment to an existing ghost local cannot mutate runtime state.
    reassign_mut = tmp / 'ghost_reassign_mut.tersus'
    reassign_mut.write_text(
        '''fn bump(r: &mut Int) -> Int writes(r) { *r = *r + 1; return *r; };
a = 0;
ghost x = 0;
x = bump(&mut a);
return a;
'''
    )
    proc = run_tersus('check', str(reassign_mut), check=False)
    assert proc.returncode != 0, 'expected rejection for reassignment to ghost local calling &mut fn'
    assert 'a ghost binding cannot mutate runtime state through a mutable reference' in proc.stderr, proc.stderr

    # 9. Indirect function value taking &mut in a ghost binding is rejected.
    indirect_mut = tmp / 'ghost_indirect_mut.tersus'
    indirect_mut.write_text(
        '''fn bump(r: &mut Int) -> Int writes(r) { *r = *r + 1; return *r; };
a = 0;
f = bump;
ghost x = f(&mut a);
return a;
'''
    )
    proc = run_tersus('check', str(indirect_mut), check=False)
    assert proc.returncode != 0, 'expected rejection for indirect &mut call in ghost binding'
    assert (
        'a ghost binding cannot mutate runtime state through a mutable reference' in proc.stderr
        or 'a ghost binding cannot call an indirect function value' in proc.stderr
    ), proc.stderr

    # 10. Outer runtime variable mutation inside a ghost binding BlockExpr is rejected.
    outer_assign = tmp / 'ghost_outer_assign.tersus'
    outer_assign.write_text('a = 0;\nghost x = { a = 99; 1 };\nreturn a;\n')
    proc = run_tersus('check', str(outer_assign), check=False)
    assert proc.returncode != 0, 'expected rejection for outer runtime var write in ghost BlockExpr'
    assert 'a ghost binding cannot assign to a runtime variable' in proc.stderr, proc.stderr

    # 11. Helper performing IO assigned to explicit ghost local fails closed in MirErase.
    side_effect = tmp / 'ghost_side_effect.tersus'
    side_effect.write_text(
        '''@noinline
fn sideEffect() -> Int {
    writeByte(65u8);
    return 1;
};
ghost x = sideEffect();
return 0;
'''
    )
    proc = run_tersus('check', str(side_effect), check=False)
    assert proc.returncode != 0, 'expected fail-closed refusal for impure helper in ghost binding'
    assert 'cannot erase non-pure or potentially diverging call' in proc.stderr, proc.stderr

    # 12. Potentially diverging call inside a ghost struct field MUST NOT be erased.
    diverge_src = tmp / 'ghost_diverge.tersus'
    diverge_src.write_text(
        '''ghost struct GhostS { pub k: Int };
@noinline
fn diverge() -> Int [{ }] [{ affirm false; }] ~ {
    while true ~ { };
    return 0;
};
@noinline
fn caller(flag: Bool) -> Int ~ {
    if flag {
        g = GhostS { k: diverge() };
        affirm false;
        return 0;
    };
    return 1;
};
return caller(false);
'''
    )
    div_ir = run_tersus('llvm', str(diverge_src)).stdout
    caller_body = llvm_fn_body(div_ir, '"fn.caller"')
    assert 'call i64 @"fn.diverge"()' in caller_body, f'diverging call was unsoundly erased:\n{caller_body}'

    # 13. Call taking raw Addr/Block inside a ghost struct field MUST NOT be erased.
    addr_free_src = tmp / 'ghost_addr_free.tersus'
    addr_free_src.write_text(
        '''ghost struct GhostS { pub k: Int };
@noinline
fn freeAddr(p: Addr<Int>, ghost b: Block<Int>) -> Int [{ affirm base(b) = p; affirm whole(b); affirm count(b) = 0; }] [{ }] {
    return Addr::free(p, b);
};
@noinline
fn runFree() -> Int {
    (p, ghost b) = Addr::alloc(1);
    g = GhostS { k: freeAddr(p, ghost b) };
    return 7;
};
return runFree();
'''
    )
    af_ir = run_tersus('llvm', str(addr_free_src)).stdout
    run_free_body = llvm_fn_body(af_ir, '"fn.runFree"')
    assert 'call i64 @"fn.freeAddr"(' in run_free_body, f'Addr/Block free helper was unsoundly erased:\n{run_free_body}'
    out = run_tersus('--freestanding-checked', 'run', str(addr_free_src)).stdout
    assert out == '7\n', f'unexpected output (or leak) from runFree: {out!r}'

    # 14. Named runtime local fed into a ghost struct MUST keep its runtime overflow check.
    named_rt = tmp / 'named_rt_into_ghost.tersus'
    named_rt.write_text(
        '''ghost struct GhostS { pub k: Int };
@noinline
fn keepNamed(x: Int) -> Int [{ affirm x >= -1000000; affirm x <= 1000000; }] [{ }] {
    y = x - 1;
    ghost q = GhostS { k: y };
    return 0;
};
n = readByte();
if n >= -1000000 && n <= 1000000 { return keepNamed(n); };
return 0;
'''
    )
    nr_ir = run_tersus('llvm', str(named_rt)).stdout
    kn_body = llvm_fn_body(nr_ir, '"fn.keepNamed"')
    assert 'sub nsw i64' in kn_body, f'named runtime y lost sub nsw i64:\n{kn_body}'

    # 15. `let ghost <pattern> = ...;` is refused rather than silently dropping `ghost`.
    let_pat = tmp / 'let_ghost_pattern.tersus'
    let_pat.write_text('let ghost (a, b) = (1, 2);\nreturn a + b;\n')
    proc = run_tersus('check', str(let_pat), check=False)
    assert proc.returncode != 0, 'expected parse refusal for let ghost pattern'
    assert 'ghost cannot be used with a let pattern' in proc.stderr, proc.stderr

    # 16. Pure-arg indirect call in a ghost binding is rejected.
    pure_indirect = tmp / 'ghost_pure_indirect.tersus'
    pure_indirect.write_text(
        '''fn pureHelper(n: Int) -> Int { return n + 1; };
f = pureHelper;
ghost x = f(1);
return 0;
'''
    )
    proc = run_tersus('check', str(pure_indirect), check=False)
    assert proc.returncode != 0, 'expected rejection for pure-arg indirect call in ghost binding'
    assert 'a ghost binding cannot call an indirect function value' in proc.stderr, proc.stderr

    # 17. Impure Drop inside helper (`hiddenBomb`) and direct construction (`Bomb { v: 1 }`) fail closed.
    bomb_direct = tmp / 'ghost_bomb_direct.tersus'
    bomb_direct.write_text(
        '''struct Bomb { v: Int };
impl Drop for Bomb { fn drop(self: Self) -> Int { writeByte(88u8); return 0; }; };
ghost x = Bomb { v: 1 };
return 0;
'''
    )
    proc = run_tersus('check', str(bomb_direct), check=False)
    assert proc.returncode != 0, 'expected fail-closed refusal for direct impure-Drop ghost binding'
    assert 'non-pure Drop' in proc.stderr, proc.stderr

    bomb_helper = tmp / 'ghost_bomb_helper.tersus'
    bomb_helper.write_text(
        '''struct Bomb { v: Int };
impl Drop for Bomb { fn drop(self: Self) -> Int { writeByte(88u8); return 0; }; };
@noinline
fn hiddenBomb() -> Int { b = Bomb { v: 1 }; return b.v; };
ghost x = hiddenBomb();
return 0;
'''
    )
    proc = run_tersus('check', str(bomb_helper), check=False)
    assert proc.returncode != 0, 'expected fail-closed refusal for hiddenBomb in ghost binding'
    assert 'cannot erase non-pure or potentially diverging call' in proc.stderr, proc.stderr

    bomb_field = tmp / 'ghost_bomb_field.tersus'
    bomb_field.write_text(
        '''ghost struct GhostS { pub k: Int };
struct Bomb { v: Int };
impl Drop for Bomb { fn drop(self: Self) -> Int { writeByte(88u8); return 0; }; };
@noinline
fn hiddenBomb() -> Int { b = Bomb { v: 1 }; return b.v; };
g = GhostS { k: hiddenBomb() };
return 0;
'''
    )
    out = run_tersus('--freestanding-checked', 'run', str(bomb_field)).stdout
    assert out == 'X0\n', f'hiddenBomb inside ghost struct field lost its Drop side effect: {out!r}'

    # 18. Generic `impl<T> Drop for Holder<T>` fails closed for `Holder<Int>`.
    holder_drop = tmp / 'ghost_holder_drop.tersus'
    holder_drop.write_text(
        '''struct Holder<T> { pub v: T };
impl<T> Drop for Holder<T> { fn drop(self: Self) -> Int { writeByte(88u8); return 0; }; };
ghost x = Holder<Int> { v: 1 };
return 0;
'''
    )
    proc = run_tersus('check', str(holder_drop), check=False)
    assert proc.returncode != 0, 'expected fail-closed refusal for generic Holder<Int> impure Drop'
    assert 'non-pure Drop' in proc.stderr, proc.stderr

    # 19. Wrapped `&mut` parameter (`MutWrap<'a>`) is rejected in ghost bindings.
    mut_wrap = tmp / 'ghost_mut_wrap.tersus'
    mut_wrap.write_text(
        '''struct MutWrap<'a> { pub r: &'a mut Int };
fn bumpWrap<'a>(w: MutWrap<'a>) -> Int { *w.r = *w.r + 1; return *w.r; };
a = 0;
w = MutWrap { r: &mut a };
ghost x = bumpWrap(w);
return a;
'''
    )
    proc = run_tersus('check', str(mut_wrap), check=False)
    assert proc.returncode != 0, 'expected rejection for wrapped &mut param in ghost binding'
    assert 'a ghost binding cannot mutate runtime state through a mutable reference' in proc.stderr, proc.stderr

    # 20. Mixed tuple `(0, x)` with runtime-typed ghost local is rejected.
    mixed_tup = tmp / 'ghost_mixed_tuple.tersus'
    mixed_tup.write_text('ghost x = 1;\nt = (0, x);\nreturn t.0;\n')
    proc = run_tersus('check', str(mixed_tup), check=False)
    assert proc.returncode != 0, 'expected rejection for mixed tuple containing runtime-typed ghost local'
    assert 'a ghost value cannot be stored in a runtime tuple' in proc.stderr, proc.stderr

    # 21. Indirect call `f(x)` passing runtime-typed ghost local is rejected.
    indirect_arg = tmp / 'ghost_indirect_arg.tersus'
    indirect_arg.write_text(
        '''fn pureHelper(n: Int) -> Int { return n + 1; };
f = pureHelper;
ghost x = 1;
return f(x);
'''
    )
    proc = run_tersus('check', str(indirect_arg), check=False)
    assert proc.returncode != 0, 'expected rejection for indirect call receiving ghost arg'
    assert 'a ghost value cannot be passed to a runtime parameter' in proc.stderr, proc.stderr

    # 22. Ghost reassignment with ghost operand + impure side effect (`x = x + toInt(writeByte(65u8));`) is rejected.
    ghost_impure_arith = tmp / 'ghost_impure_arith.tersus'
    ghost_impure_arith.write_text('ghost x = 0;\nx = x + toInt(writeByte(65u8));\nreturn 0;\n')
    proc = run_tersus('check', str(ghost_impure_arith), check=False)
    assert proc.returncode != 0, 'expected rejection for x = x + writeByte(65u8)'
    assert 'a ghost binding cannot perform runtime side effects' in proc.stderr, proc.stderr

    # 23. Early `return` inside ghost binding `BlockExpr` is rejected.
    ghost_ret = tmp / 'ghost_block_return.tersus'
    ghost_ret.write_text('ghost x = { return 1; 0 };\nreturn 0;\n')
    proc = run_tersus('check', str(ghost_ret), check=False)
    assert proc.returncode != 0, 'expected rejection for return inside ghost BlockExpr'
    assert 'a ghost binding cannot return from the enclosing function' in proc.stderr, proc.stderr

    # 24. Polymorphic `consume<T>(b: Bomb)` fails closed in ghost binding and is preserved in GhostS field.
    poly_bomb = tmp / 'ghost_poly_bomb.tersus'
    poly_bomb.write_text(
        '''struct Bomb { v: Int };
impl Drop for Bomb { fn drop(self: Self) -> Int { writeByte(88u8); return 0; }; };
@noinline
fn consume<T>(x: T) -> Int { return 0; };
b = Bomb { v: 1 };
ghost x = consume(b);
return 0;
'''
    )
    proc = run_tersus('check', str(poly_bomb), check=False)
    assert proc.returncode != 0, 'expected fail-closed refusal for polymorphic consume(b: Bomb) in ghost binding'
    assert 'cannot erase non-pure or potentially diverging call' in proc.stderr, proc.stderr

    poly_bomb_field = tmp / 'ghost_poly_bomb_field.tersus'
    poly_bomb_field.write_text(
        '''ghost struct GhostS { pub k: Int };
struct Bomb { v: Int };
impl Drop for Bomb { fn drop(self: Self) -> Int { writeByte(88u8); return 0; }; };
@noinline
fn consume<T>(x: T) -> Int { return 0; };
g = GhostS { k: consume(Bomb { v: 1 }) };
return 0;
'''
    )
    out = run_tersus('--freestanding-checked', 'run', str(poly_bomb_field)).stdout
    assert out == 'X0\n', f'polymorphic consume(Bomb) in GhostS field lost Drop side effect: {out!r}'

    # 25. Enum variant (`Type::TVariant`) holding impure-Drop payload (`BombEnum::A`) is preserved.
    bomb_enum = tmp / 'ghost_bomb_enum.tersus'
    bomb_enum.write_text(
        '''ghost struct GhostS { pub k: Int };
struct Bomb { v: Int };
impl Drop for Bomb { fn drop(self: Self) -> Int { writeByte(88u8); return 0; }; };
enum BombEnum { A { b: Bomb }, B { n: Int } };
@noinline
fn useVariant() -> Int {
    e = BombEnum::A { b: Bomb { v: 1 } };
    if e is BombEnum::A { return (e as BombEnum::A).b.v; };
    return 0;
};
g = GhostS { k: useVariant() };
return 0;
'''
    )
    out = run_tersus('--freestanding-checked', 'run', str(bomb_enum)).stdout
    assert out == 'X0\n', f'BombEnum::A TVariant helper lost Drop side effect: {out!r}'

    # 26. Field read `g.k` from ghost struct `G` propagates `isRtGhost` so mixed tuple `(0, y)` is rejected.
    ghost_field_tup = tmp / 'ghost_field_mixed_tuple.tersus'
    ghost_field_tup.write_text(
        '''ghost struct G { pub k: Int };
g = G { k: 1 };
y = g.k;
t = (0, y);
return t.0;
'''
    )
    proc = run_tersus('check', str(ghost_field_tup), check=False)
    assert proc.returncode != 0, 'expected rejection for mixed tuple with ghost-struct runtime field y = g.k'
    assert 'a ghost value cannot be stored in a runtime tuple' in proc.stderr, proc.stderr

    # 27. MirErase-level `g = GhostS { k: bumpWrap(w) };` preserves wrapped `&mut` mutation at runtime.
    mut_wrap_field = tmp / 'ghost_mut_wrap_field.tersus'
    mut_wrap_field.write_text(
        '''ghost struct GhostS { pub k: Int };
struct MutWrap<'a> { pub r: &'a mut Int };
@noinline
fn bumpWrap<'a>(w: MutWrap<'a>) -> Int { *w.r = *w.r +| 1; return *w.r; };
a = 0;
w = MutWrap { r: &mut a };
g = GhostS { k: bumpWrap(w) };
return a;
'''
    )
    out = run_tersus('--freestanding-checked', 'run', str(mut_wrap_field)).stdout
    assert out == '1\n', f'bumpWrap(w) inside GhostS field was unsoundly erased: {out!r}'

    # 28. `break`, `continue`, and diverging `while ~` inside a ghost `BlockExpr` are rejected.
    ghost_brk = tmp / 'ghost_block_break.tersus'
    ghost_brk.write_text('i = 0;\nwhile i < 1 [{ affirm i >= 0; affirm i <= 1; }] shrinks 1 - i {\n    ghost x = { break; 0 };\n    i = i + 1;\n};\nreturn 0;\n')
    proc = run_tersus('check', str(ghost_brk), check=False)
    assert proc.returncode != 0, 'expected rejection for break inside ghost BlockExpr'
    assert (
        'loop control is only allowed inside a loop body' in proc.stderr
        or 'a ghost binding cannot break or continue an enclosing loop' in proc.stderr
    ), proc.stderr

    ghost_cont = tmp / 'ghost_block_continue.tersus'
    ghost_cont.write_text('i = 0;\nwhile i < 1 [{ affirm i >= 0; affirm i <= 1; }] shrinks 1 - i {\n    i = i + 1;\n    ghost x = { continue; 0 };\n};\nreturn 0;\n')
    proc = run_tersus('check', str(ghost_cont), check=False)
    assert proc.returncode != 0, 'expected rejection for continue inside ghost BlockExpr'
    assert (
        'loop control is only allowed inside a loop body' in proc.stderr
        or 'a ghost binding cannot break or continue an enclosing loop' in proc.stderr
    ), proc.stderr

    ghost_div_loop = tmp / 'ghost_block_diverge_loop.tersus'
    ghost_div_loop.write_text('fn f() -> Int ~ {\n    ghost x = { while true ~ { }; 0 };\n    return 0;\n};\nreturn 0;\n')
    proc = run_tersus('check', str(ghost_div_loop), check=False)
    assert proc.returncode != 0, 'expected rejection for while loop inside ghost BlockExpr'
    assert 'a runtime-typed ghost binding cannot contain branching control flow' in proc.stderr, proc.stderr

    # 29. `Uninit::discard` is NOT erased (preserves uninitialized drop suppression) and fails closed as ghost binding.
    uninit_keep = tmp / 'ghost_uninit_discard_keep.tersus'
    uninit_keep.write_text(
        '''ghost struct GhostS { pub k: Int };
struct Bomb { v: Int };
impl Drop for Bomb { fn drop(self: Self) -> Int { writeByte(88u8); return 0; }; };
let u: Uninit<Bomb> = Uninit::empty();
g = GhostS { k: Uninit::discard(u) };
return 0;
'''
    )
    out = run_tersus('--freestanding-checked', 'run', str(uninit_keep)).stdout
    assert out == '0\n', f'Uninit::discard was unsoundly erased (ran Bomb::drop on uninit): {out!r}'

    uninit_fail = tmp / 'ghost_uninit_discard_fail.tersus'
    uninit_fail.write_text(
        '''struct Bomb { v: Int };
impl Drop for Bomb { fn drop(self: Self) -> Int { writeByte(88u8); return 0; }; };
let u: Uninit<Bomb> = Uninit::empty();
ghost d = Uninit::discard(u);
return 0;
'''
    )
    proc = run_tersus('check', str(uninit_fail), check=False)
    assert proc.returncode != 0, 'expected fail-closed refusal for ghost d = Uninit::discard(u)'
    assert 'cannot erase impure operation assigned to ghost local' in proc.stderr, proc.stderr

    # 30. Derived runtime-typed ghost ops (bitwise ListOp, List::len call, pure-ghost tuple) erase cleanly and run.
    ghost_derived = tmp / 'ghost_derived_ops.tersus'
    ghost_derived.write_text(
        '''@noinline
fn runDerived(xs: &List<Int>) -> Int [{ affirm size(*xs) = 2; }] [{ }] {
    ghost x = 7;
    y = x & 3;
    affirm y = y;
    ghost s = clone(*xs);
    n = size(s);
    affirm n = 2;
    ghost a = 1;
    ghost b = 2;
    p = (a, b);
    affirm p.0 + p.1 = 3;
    return 42;
};
xs = [10, 20];
return runDerived(&xs);
'''
    )
    out = run_tersus('--freestanding-checked', 'run', str(ghost_derived)).stdout
    assert out == '42\n', f'derived ghost ops failed: {out!r}'
    der_ir = run_tersus('llvm', str(ghost_derived)).stdout
    der_body = llvm_fn_body(der_ir, '"fn.runDerived"')
    for forbidden in ('listLen', 'Clone>::clone', 'and i64'):
        assert forbidden not in der_body, f'derived ghost op leaked {forbidden!r}:\n{der_body}'

    # 31. `Addr::get` and `Addr::write` reject runtime-typed ghost indices.
    addr_ghost_get = tmp / 'ghost_addr_get_idx.tersus'
    addr_ghost_get.write_text(
        '''(p, ghost blk) = Addr::alloc(1);
ghost blk = Addr::write(p, 0, 123, blk);
ghost idx = 0;
v = Addr::get(p, idx, blk);
ghost blk = Addr::dropValue(p, 0, blk);
d = Addr::free(p, blk);
return v + d;
'''
    )
    proc = run_tersus('check', str(addr_ghost_get), check=False)
    assert proc.returncode != 0, 'expected rejection for Addr::get with runtime-typed ghost index'
    assert 'a ghost value cannot be passed to a runtime operation' in proc.stderr, proc.stderr

    addr_ghost_write = tmp / 'ghost_addr_write_idx.tersus'
    addr_ghost_write.write_text(
        '''(p, ghost blk) = Addr::alloc(1);
ghost idx = 0;
ghost blk = Addr::write(p, idx, 123, blk);
ghost blk = Addr::dropValue(p, 0, blk);
d = Addr::free(p, blk);
return d;
'''
    )
    proc = run_tersus('check', str(addr_ghost_write), check=False)
    assert proc.returncode != 0, 'expected rejection for Addr::write with runtime-typed ghost index'
    assert 'a ghost value cannot be passed to a runtime operation' in proc.stderr, proc.stderr

    # 32. Borrowing a ghost-typed struct in a mixed tuple `(0, &g)` is accepted.
    ghost_ref_tup = tmp / 'ghost_ref_mixed_tuple.tersus'
    ghost_ref_tup.write_text(
        '''ghost struct GhostS { pub k: Int };
g = GhostS { k: 7 };
t = (0, &g);
return t.0;
'''
    )
    out = run_tersus('--freestanding-checked', 'run', str(ghost_ref_tup)).stdout
    assert out == '0\n', f'(0, &g) with ghost-typed g should succeed: {out!r}'

    # 33. Ghost move out of a `dissolve`d runtime struct fails closed in MirErase, and tuple ghost-binding does not leak.
    tuple_ghost_str = tmp / 'ghost_tuple_str.tersus'
    tuple_ghost_str.write_text('(ghost a, n) = (String::fromStr("hi"), 1);\nreturn n;\n')
    out = run_tersus('--freestanding-checked', 'run', str(tuple_ghost_str)).stdout
    assert out == '1\n', f'tuple ghost-binding leaked or misbehaved: {out!r}'

    dissolve_mir2 = (
        'pass erase\n'
        'tersus-mir 2\n'
        'struct "Pair" 2 "s" int "n" int\n'
        'storage "" ""\n'
        'main "main" params 0 returns some int sizeparams 0 typeparams 0 borrowed 0\n'
        'fnmeta kind entry span 1 1 extern none flags 0 0 attrs 0\n'
        'local 0 return none int\n'
        'local 1 user some "p" named "Pair" 0\n'
        'local 2 ghost some "a" int\n'
        'local 3 user some "n" int\n'
        'block 0\n'
        'assign 1 makedata "Pair" 2 "s" const int 1 "n" const int 2\n'
        'assign 2 readfield copy 1 "Pair" "s"\n'
        'assign 3 readfield copy 1 "Pair" "n"\n'
        'dissolve 1\n'
        'assign 0 use copy 3\n'
        'return\n'
        'end\n'
    )
    proc = subprocess.run(
        [str(TERSUS), '__tersus_em'],
        input=dissolve_mir2,
        text=True,
        capture_output=True,
        check=False,
    )
    assert proc.stdout.strip() == '1', f'expected MirErase status 1, got rc={proc.returncode} stdout={proc.stdout!r} stderr={proc.stderr!r}'
    assert 'cannot erase ghost move from dissolved local' in proc.stderr, proc.stderr

    # 34. `Uninit::take` is NOT erased (preserves Bomb::drop) and fails closed as ghost binding.
    uninit_take_keep = tmp / 'ghost_uninit_take_keep.tersus'
    uninit_take_keep.write_text(
        '''ghost struct GhostS { pub k: Int };
struct Bomb { pub v: Int };
impl Drop for Bomb { fn drop(self: Self) -> Int { writeByte(88u8); return 0; }; };
u = Uninit::new(Bomb { v: 1 });
g = GhostS { k: Uninit::take(u).v };
return 0;
'''
    )
    out = run_tersus('--freestanding-checked', 'run', str(uninit_take_keep)).stdout
    assert out == 'X0\n', f'Uninit::take inside GhostS field was unsoundly erased: {out!r}'

    uninit_take_fail = tmp / 'ghost_uninit_take_fail.tersus'
    uninit_take_fail.write_text(
        '''u = Uninit::new(1);
ghost t = Uninit::take(u);
return 0;
'''
    )
    proc = run_tersus('check', str(uninit_take_fail), check=False)
    assert proc.returncode != 0, 'expected fail-closed refusal for ghost t = Uninit::take(u)'
    assert 'cannot erase impure operation assigned to ghost local' in proc.stderr, proc.stderr

    # 35. Calling a ghost function value (`ghost f = foo; return f();` and `(p.0)()`) is rejected.
    ghost_fn_val = tmp / 'ghost_fn_val_call.tersus'
    ghost_fn_val.write_text('fn foo() -> Int { return 7; };\nghost f = foo;\nreturn f();\n')
    proc = run_tersus('check', str(ghost_fn_val), check=False)
    assert proc.returncode != 0, 'expected rejection for calling ghost function value f()'
    assert 'a ghost value cannot be called in runtime code' in proc.stderr, proc.stderr

    ghost_tup_fn = tmp / 'ghost_tup_fn_call.tersus'
    ghost_tup_fn.write_text('fn foo() -> Int { return 7; };\nghost p = (foo, 1);\nreturn (p.0)();\n')
    proc = run_tersus('check', str(ghost_tup_fn), check=False)
    assert proc.returncode != 0, 'expected rejection for calling ghost tuple function (p.0)()'
    assert 'a ghost value cannot be called in runtime code' in proc.stderr, proc.stderr

    # 36. Sibling-block bare `Assign` (`x = b0` vs `x = g.k`, both directions) and inner-block vs outer-scope
    #     same-name variables do not collide, and direct MIR2 `Terminator::Switch` on a ghost local fails closed.
    sib_block = tmp / 'ghost_sibling_block_name.tersus'
    sib_block.write_text(
        '''ghost struct G { pub k: Int };
fn testSib(c: Bool, ghost b0: Block<Int>) -> Int [{ affirm base(b0) = Addr::null(); }] [{ }] {
    if c {
        x = b0;
        ghost d = Block::discardEmpty(x);
    } else {
        ghost d = Block::discardEmpty(b0);
        g = G { k: 1 };
        x = g.k;
        t = (0, x);
        return t.0;
    };
    return 0;
};
return testSib(false, Block::empty());
'''
    )
    proc = run_tersus('check', str(sib_block), check=False)
    assert proc.returncode != 0, 'expected sibling-block bare Assign x = g.k in mixed tuple (0, x) to be rejected'
    assert 'a ghost value cannot be stored in a runtime tuple' in proc.stderr, proc.stderr

    sib_rev = tmp / 'ghost_sibling_block_rev.tersus'
    sib_rev.write_text(
        '''ghost struct G { pub k: Int };
fn testSibRev(c: Bool, ghost b0: Block<Int>) -> Int [{ affirm base(b0) = Addr::null(); affirm whole(b0); affirm cap(b0) = 0; affirm count(b0) = 0; }] [{ }] {
    if c {
        ghost d = Block::discardEmpty(b0);
        g = G { k: 1 };
        x = g.k;
        affirm x = 1;
    } else {
        x = b0;
        t = (0, x);
        ghost d = Block::discardEmpty(t.1);
        return t.0;
    };
    return 0;
};
return testSibRev(false, Block::empty());
'''
    )
    out = run_tersus('--freestanding-checked', 'run', str(sib_rev)).stdout
    assert out == '0\n', f'reverse sibling-block x = b0 mixed tuple should succeed: {out!r}'

    inner_outer = tmp / 'ghost_inner_outer_scope.tersus'
    inner_outer.write_text(
        '''ghost struct G { pub k: Int };
fn testIO(c: Bool, ghost b0: Block<Int>) -> Int [{ affirm base(b0) = Addr::null(); }] [{ }] {
    if c {
        g = G { k: 1 };
        x = g.k;
        x = x + toInt(writeByte(65u8));
    };
    x = b0;
    ghost d = Block::discardEmpty(x);
    return 0;
};
return testIO(true, Block::empty());
'''
    )
    proc = run_tersus('check', str(inner_outer), check=False)
    assert proc.returncode != 0, 'expected inner-block x = x + writeByte rejected despite outer x = b0'
    assert 'a ghost binding cannot perform runtime side effects' in proc.stderr, proc.stderr

    switch_mir2 = (
        'pass erase\n'
        'tersus-mir 2\n'
        'storage "" ""\n'
        'main "main" params 0 returns some int sizeparams 0 typeparams 0 borrowed 0\n'
        'fnmeta kind entry span 1 1 extern none flags 0 0 attrs 0\n'
        'local 0 return none int\n'
        'local 1 ghost some "flag" bool\n'
        'block 0\n'
        'assign 1 use const bool true\n'
        'switch copy 1 1 2\n'
        'block 1\n'
        'assign 0 use const int 1\n'
        'return\n'
        'block 2\n'
        'assign 0 use const int 2\n'
        'return\n'
        'end\n'
    )
    proc = subprocess.run(
        [str(TERSUS), '__tersus_em'],
        input=switch_mir2,
        text=True,
        capture_output=True,
        check=False,
    )
    assert proc.stdout.strip() == '1', f'expected MirErase status 1 on ghost switch, got {proc.stdout!r} {proc.stderr!r}'
    assert 'kept branch switches on erased ghost local' in proc.stderr, proc.stderr

    # 37. `ghost fn` value stored in a mixed runtime tuple `(0, gfn)` is rejected.
    ghost_fn_tup = tmp / 'ghost_fn_mixed_tuple.tersus'
    ghost_fn_tup.write_text('ghost fn gfn() -> Int { return 1; };\nt = (0, gfn);\nreturn t.0;\n')
    proc = run_tersus('check', str(ghost_fn_tup), check=False)
    assert proc.returncode != 0, 'expected rejection for mixed tuple containing ghost fn value (0, gfn)'
    assert 'a ghost value cannot be stored in a runtime tuple' in proc.stderr, proc.stderr

    # 38. Positive generic `SlotBlk<T>` destructure inside a nested `if` block works cleanly.
    generic_slotblk = tmp / 'ghost_generic_slotblk.tersus'
    generic_slotblk.write_text(
        '''ghost linear struct SlotBlk<T> { pub blk: Block<T> };
fn runSlot<T>(c: Bool, x: T) -> Int {
    if c {
        (p, ghost b) = Addr::alloc(1);
        ghost b = Addr::write(p, 0, x, b);
        ghost b = Addr::dropValue(p, 0, b);
        ghost sb = SlotBlk<T> { blk: b };
        SlotBlk { blk: blk } = sb;
        return Addr::free(p, blk);
    };
    ghost sb0 = SlotBlk<T> { blk: Block::empty() };
    SlotBlk { blk: blk0 } = sb0;
    ghost dd = Block::discardEmpty(blk0);
    return 0;
};
return runSlot(true, 7);
'''
    )
    out = run_tersus('--freestanding-checked', 'run', str(generic_slotblk)).stdout
    assert out == '0\n', f'generic SlotBlk<T> destructure inside nested if failed: {out!r}'

    # 39. First-class `ghost fn` constant (`f = gfn;` and `t = (gfn, gfn);`) taints & erases cleanly.
    gfn_const = tmp / 'ghost_fn_const_val.tersus'
    gfn_const.write_text(
        '''ghost fn gfn() -> Int { return 1; };
f = gfn;
t = (gfn, gfn);
return 0;
'''
    )
    out = run_tersus('--freestanding-checked', 'run', str(gfn_const)).stdout
    assert out == '0\n', f'first-class ghost fn constant failed to erase cleanly: {out!r}'
    gfn_ir = run_tersus('llvm', str(gfn_const)).stdout
    assert 'fn.gfn' not in gfn_ir, f'erased ghost fn constant leaked into LLVM IR:\n{gfn_ir}'

    # 40. Array `.set` and struct field write `s.x = 99` on outer runtime variables inside a ghost `BlockExpr` are rejected.
    ghost_arr_write = tmp / 'ghost_block_array_write.tersus'
    ghost_arr_write.write_text(
        '''a = Array::filled(2, 0);
ghost x = { a.set(0, 99); 1 };
return get(a, 0);
'''
    )
    proc = run_tersus('check', str(ghost_arr_write), check=False)
    assert proc.returncode != 0, 'expected rejection for outer array write a.set(0, 99) inside ghost BlockExpr'
    assert 'a ghost binding cannot mutate runtime state through a mutable reference' in proc.stderr, proc.stderr

    ghost_field_write = tmp / 'ghost_block_field_write.tersus'
    ghost_field_write.write_text(
        '''struct S { pub x: Int };
s = S { x: 0 };
ghost g = { s.x = 99; 1 };
return s.x;
'''
    )
    proc = run_tersus('check', str(ghost_field_write), check=False)
    assert proc.returncode != 0, 'expected rejection for outer struct field write s.x = 99 inside ghost BlockExpr'
    assert 'a ghost binding cannot assign to a runtime variable' in proc.stderr, proc.stderr

    # 41. `AssignRef` to a ghost field of a runtime struct fails closed in MirErase when RHS is impure.
    assignref_mir2 = (
        'pass erase\n'
        'tersus-mir 2\n'
        'struct "GhostS" 1 "k" int\n'
        'struct "Wrap" 2 "x" int "g" named "GhostS" 0\n'
        'storage "" ""\n'
        'ghosttype "GhostS"\n'
        'main "main" params 0 returns some int sizeparams 0 typeparams 0 borrowed 0\n'
        'fnmeta kind entry span 1 1 extern none flags 0 0 attrs 0\n'
        'local 0 return none int\n'
        'local 1 user some "w" named "Wrap" 0\n'
        'local 2 temp none named "GhostS" 0\n'
        'block 0\n'
        'assign 2 makedata "GhostS" 1 "k" const int 1\n'
        'assign 1 makedata "Wrap" 2 "x" const int 0 "g" copy 2\n'
        'assignref 1 1 field "Wrap" "g" listop writeByte 1 const int 88\n'
        'assign 0 use const int 0\n'
        'return\n'
        'end\n'
    )
    proc = subprocess.run(
        [str(TERSUS), '__tersus_em'],
        input=assignref_mir2,
        text=True,
        capture_output=True,
        check=False,
    )
    assert proc.stdout.strip() == '1', f'expected MirErase status 1 on impure AssignRef to ghost field, got {proc.stdout!r} {proc.stderr!r}'
    assert 'cannot erase impure reference write' in proc.stderr, proc.stderr

    # 42. Ghost local holding `&mut` (`r = &mut b; ghost g = r; g.x = 99;` on `&mut Box<S>`) is rejected.
    ghost_mut_box = tmp / 'ghost_mut_box_ref.tersus'
    ghost_mut_box.write_text(
        '''struct S { pub x: Int };
b = Box::new(S { x: 1 });
r = &mut b;
ghost g = r;
g.x = 99;
return b.x;
'''
    )
    proc = run_tersus('check', str(ghost_mut_box), check=False)
    assert proc.returncode != 0, 'expected rejection for ghost binding holding &mut Box<S>'
    assert 'a ghost binding cannot hold a mutable reference to runtime state' in proc.stderr, proc.stderr

    # 43. Direct MIR2 `AssignRef` on ghost `TMutRef` and impure `AssignRef` on `_0.g` both fail closed in MirErase.
    mutref_ar_mir2 = (
        'pass erase\n'
        'tersus-mir 2\n'
        'struct "S" 1 "x" int\n'
        'storage "" ""\n'
        'main "main" params 0 returns some int sizeparams 0 typeparams 0 borrowed 0\n'
        'fnmeta kind entry span 1 1 extern none flags 0 0 attrs 0\n'
        'local 0 return none int\n'
        'local 1 user some "s" named "S" 0\n'
        'local 2 ghost some "g" mutref named "S" 0\n'
        'block 0\n'
        'assign 1 makedata "S" 1 "x" const int 1\n'
        'assignref 2 1 field "S" "x" use const int 99\n'
        'assign 0 use const int 0\n'
        'return\n'
        'end\n'
    )
    proc = subprocess.run(
        [str(TERSUS), '__tersus_em'],
        input=mutref_ar_mir2,
        text=True,
        capture_output=True,
        check=False,
    )
    assert proc.stdout.strip() == '1', f'expected MirErase status 1 on ghost TMutRef AssignRef, got {proc.stdout!r} {proc.stderr!r}'
    assert 'cannot erase reference write through ghost mutable reference' in proc.stderr, proc.stderr

    ret_gfield_mir2 = (
        'pass erase\n'
        'tersus-mir 2\n'
        'struct "GhostS" 1 "k" int\n'
        'struct "Wrap" 2 "x" int "g" named "GhostS" 0\n'
        'storage "" ""\n'
        'ghosttype "GhostS"\n'
        'main "main" params 0 returns some named "Wrap" 0 sizeparams 0 typeparams 0 borrowed 0\n'
        'fnmeta kind entry span 1 1 extern none flags 0 0 attrs 0\n'
        'local 0 return none named "Wrap" 0\n'
        'local 1 temp none named "GhostS" 0\n'
        'block 0\n'
        'assign 1 makedata "GhostS" 1 "k" const int 1\n'
        'assign 0 makedata "Wrap" 2 "x" const int 0 "g" copy 1\n'
        'assignref 0 1 field "Wrap" "g" listop writeByte 1 const int 88\n'
        'return\n'
        'end\n'
    )
    proc = subprocess.run(
        [str(TERSUS), '__tersus_em'],
        input=ret_gfield_mir2,
        text=True,
        capture_output=True,
        check=False,
    )
    assert proc.stdout.strip() == '1', f'expected MirErase status 1 on impure _0.g AssignRef, got {proc.stdout!r} {proc.stderr!r}'
    assert 'cannot erase impure reference write' in proc.stderr, proc.stderr

    # 44. Named local inside ghost `BlockExpr` calling an impure helper (`ghost x = { t = sideEffect(); t };`) fails closed.
    ghost_blk_impure = tmp / 'ghost_block_named_impure.tersus'
    ghost_blk_impure.write_text(
        '''@noinline
fn sideEffect() -> Int {
    writeByte(88u8);
    return 1;
};
ghost x = { t = sideEffect(); t };
return 0;
'''
    )
    proc = run_tersus('check', str(ghost_blk_impure), check=False)
    assert proc.returncode != 0, 'expected fail-closed refusal for impure named local inside ghost BlockExpr'
    assert 'cannot erase non-pure or potentially diverging call' in proc.stderr, proc.stderr

    # 45. Named local inside ghost `BlockExpr` doing overflow-prone arithmetic (`ghost x = { y = lo - 1; y };`)
    #     is fully erased and does not trap at INT64_MIN.
    ghost_blk_pure = tmp / 'ghost_block_named_pure.tersus'
    ghost_blk_pure.write_text(
        '''@noinline
fn testBlkErase(lo: Int) -> Int [{ affirm lo >= -1000000; affirm lo <= 1000000; }] [{ }] {
    ghost x = { y = lo - 1; y };
    affirm x = lo - 1;
    return 7;
};
lo = 0 - 1000000;
return testBlkErase(lo);
'''
    )
    out = run_tersus('--freestanding-checked', 'run', str(ghost_blk_pure)).stdout
    assert out == '7\n', f'ghost BlockExpr failed: {out!r}'
    blk_ir = run_tersus('llvm', str(ghost_blk_pure)).stdout
    blk_body = llvm_fn_body(blk_ir, '"fn.testBlkErase"')
    for forbidden in ('ssub.with.overflow', 'sub nsw', '@tersus_overflow'):
        assert forbidden not in blk_body, f'ghost BlockExpr named local leaked {forbidden!r}:\n{blk_body}'

    # 46. Copying an outer `&mut Box<S>` into a local inside ghost `BlockExpr` and writing (`r2 = r; r2.x = 99`) is rejected.
    ghost_blk_mut = tmp / 'ghost_block_mut_box.tersus'
    ghost_blk_mut.write_text(
        '''struct S { pub x: Int };
b = Box::new(S { x: 1 });
r = &mut b;
ghost x = { r2 = r; r2.x = 99; 0 };
return b.x;
'''
    )
    proc = run_tersus('check', str(ghost_blk_mut), check=False)
    assert proc.returncode != 0, 'expected rejection for writing through copied &mut Box<S> inside ghost BlockExpr'
    assert (
        'cannot erase reference write through ghost mutable reference' in proc.stderr
        or 'a ghost binding cannot write through a mutable reference' in proc.stderr
    ), proc.stderr

    # 47. Impure subexpression temp (`ghost x = sideEffect() + 1;`) fails closed in MirErase.
    ghost_sub_impure = tmp / 'ghost_subexpr_impure.tersus'
    ghost_sub_impure.write_text(
        '''@noinline
fn sideEffect() -> Int {
    writeByte(88u8);
    return 1;
};
ghost x = sideEffect() +| 1;
return 0;
'''
    )
    proc = run_tersus('check', str(ghost_sub_impure), check=False)
    assert proc.returncode != 0, 'expected fail-closed refusal for ghost x = sideEffect() + 1'
    assert 'cannot erase non-pure or potentially diverging call' in proc.stderr, proc.stderr

    # 48. Impure-Drop temporary inside ghost binding (`ghost x = Bomb { v: 1 }.v;`) fails closed in MirErase.
    ghost_bomb_temp = tmp / 'ghost_bomb_temp.tersus'
    ghost_bomb_temp.write_text(
        '''struct Bomb { pub v: Int };
impl Drop for Bomb { fn drop(self: Self) -> Int { writeByte(88u8); return 0; }; };
ghost x = Bomb { v: 1 }.v;
return 0;
'''
    )
    proc = run_tersus('check', str(ghost_bomb_temp), check=False)
    assert proc.returncode != 0, 'expected fail-closed refusal for ghost x = Bomb { v: 1 }.v'
    assert 'non-pure Drop' in proc.stderr, proc.stderr

    # 49. Branching inside runtime-typed ghost binding (`ghost x = if cond { sideEffect() } else { 0 };`) is rejected.
    ghost_if_branch = tmp / 'ghost_if_branch.tersus'
    ghost_if_branch.write_text(
        '''@noinline
fn sideEffect() -> Int {
    writeByte(88u8);
    return 1;
};
fn runBranch(cond: Bool) -> Int {
    ghost x = if cond { sideEffect() } else { 0 };
    return 0;
};
return runBranch(true);
'''
    )
    proc = run_tersus('check', str(ghost_if_branch), check=False)
    assert proc.returncode != 0, 'expected rejection for branching if inside runtime-typed ghost binding'
    assert 'a runtime-typed ghost binding cannot contain branching control flow' in proc.stderr, proc.stderr

    # 50. Impure-Drop struct constructed with a `ghost fn` field (`ghost b = Bomb { f: gfn };`) is rejected
    #     at elaboration AND fails closed in MirErase (direct MIR2 test for non-pure Drop on MakeData).
    ghost_bomb_gfn = tmp / 'ghost_bomb_gfn_field.tersus'
    ghost_bomb_gfn.write_text(
        '''ghost fn gfn() -> Int { return 1; };
struct Bomb { pub f: fn() -> Int };
impl Drop for Bomb { fn drop(self: Self) -> Int { writeByte(88u8); return 0; }; };
ghost b = Bomb { f: gfn };
return 0;
'''
    )
    proc = run_tersus('check', str(ghost_bomb_gfn), check=False)
    assert proc.returncode != 0, 'expected rejection for Bomb { f: gfn }'
    assert 'a ghost value cannot be stored in a runtime field' in proc.stderr, proc.stderr

    bomb_gfn_mir2 = (
        'pass erase\n'
        'tersus-mir 2\n'
        'defs 4\n'
        'def 0 trait "Drop" "Drop" "" "" "" 0 0 -1 -1 -1 "" 0 0 0 1 "lang" str "drop" lang drop\n'
        'def 1 struct "Bomb" "Bomb" "" "" "" 1 1 -1 -1 -1 "" 0 0 0 0\n'
        'def 2 trait_impl "<Bomb as Drop>::drop" "drop" "" "" "" 1 1 1 0 -1 "" 0 0 0 0\n'
        'def 3 fn "gfn" "gfn" "" "" "" 1 1 -1 -1 -1 "" 0 0 0 0\n'
        'struct "Bomb" 1 "f" fn 0 int\n'
        'storage "" ""\n'
        'ghostfn "gfn"\n'
        'function "gfn" params 0 returns some int sizeparams 0 typeparams 0 borrowed 0\n'
        'fnmeta kind fn span 1 1 extern none flags 0 0 attrs 0 def 3\n'
        'local 0 return none int\n'
        'block 0\n'
        'assign 0 use const int 1\n'
        'return\n'
        'end\n'
        'function "<Bomb as Drop>::drop" params 1 1 returns some int sizeparams 0 typeparams 0 borrowed 0\n'
        'fnmeta kind trait_impl span 1 1 extern none flags 0 0 attrs 0 def 2\n'
        'local 0 return none int\n'
        'local 1 user some "self" named "Bomb" 0\n'
        'local 2 temp none byte\n'
        'block 0\n'
        'assign 2 listop writeByte 1 const int 88\n'
        'assign 0 use const int 0\n'
        'return\n'
        'end\n'
        'main "main" params 0 returns some int sizeparams 0 typeparams 0 borrowed 0\n'
        'fnmeta kind entry span 1 1 extern none flags 0 0 attrs 0\n'
        'local 0 return none int\n'
        'local 1 ghost some "b" named "Bomb" 0\n'
        'block 0\n'
        'assign 1 makedata "Bomb" 1 "f" const fn "gfn"\n'
        'assign 0 use const int 0\n'
        'return\n'
        'end\n'
    )
    proc = subprocess.run(
        [str(TERSUS), '__tersus_em'],
        input=bomb_gfn_mir2,
        text=True,
        capture_output=True,
        check=False,
    )
    assert proc.stdout.strip() == '1', f'expected MirErase status 1 on MakeData Bomb with gfn field, got {proc.stdout!r} {proc.stderr!r}'
    assert 'non-pure Drop' in proc.stderr, proc.stderr

    # 51. Short-circuit `&&` and `||` inside a runtime-typed ghost binding are rejected.
    ghost_and = tmp / 'ghost_shortcircuit_and.tersus'
    ghost_and.write_text('fn f(x: Int) -> Int {\n    ghost ok = (x > 0) && (x < 10);\n    return 0;\n};\nreturn f(5);\n')
    proc = run_tersus('check', str(ghost_and), check=False)
    assert proc.returncode != 0, 'expected rejection for && inside runtime-typed ghost binding'
    assert 'a runtime-typed ghost binding cannot contain branching control flow' in proc.stderr, proc.stderr

    ghost_or = tmp / 'ghost_shortcircuit_or.tersus'
    ghost_or.write_text('fn f(x: Int) -> Int {\n    ghost ok = (x = 0) || (x = 1);\n    return 0;\n};\nreturn f(0);\n')
    proc = run_tersus('check', str(ghost_or), check=False)
    assert proc.returncode != 0, 'expected rejection for || inside runtime-typed ghost binding'
    assert 'a runtime-typed ghost binding cannot contain branching control flow' in proc.stderr, proc.stderr

    # 52. Constant unit enum with impure Drop (`ghost b = Bomb::A;`) fails closed in MirErase.
    ghost_unit_bomb = tmp / 'ghost_unit_enum_bomb.tersus'
    ghost_unit_bomb.write_text(
        '''enum Bomb { A };
impl Drop for Bomb { fn drop(self: Self) -> Int { writeByte(88u8); return 0; }; };
ghost b = Bomb::A;
return 0;
'''
    )
    proc = run_tersus('check', str(ghost_unit_bomb), check=False)
    assert proc.returncode != 0, 'expected fail-closed refusal for ghost b = Bomb::A with impure Drop'
    assert 'non-pure Drop' in proc.stderr, proc.stderr

    # 53. Non-ghost enum whose variant `A` holds only ghost fields: `ghost v = { y = lo - 1; (e as E::A) };`
    #     is treated as runtime-typed by lower.tersus, erasing `y = lo - 1` cleanly from LLVM IR.
    ghost_var_enum = tmp / 'ghost_variant_of_rt_enum.tersus'
    ghost_var_enum.write_text(
        '''ghost struct GhostS { pub k: Int };
enum E { A { g: GhostS }, B { n: Int } };
@noinline
fn testVar(e: E, lo: Int) -> Int [{ affirm lo >= -1000000; affirm lo <= 1000000; }] [{ }] {
    if e is E::A {
        ghost v = { y = lo - 1; affirm y = lo - 1; (e as E::A) };
        return 9;
    };
    return 7;
};
lo = 0 - 1000000;
return testVar(E::B { n: 1 }, lo);
'''
    )
    out = run_tersus('--freestanding-checked', 'run', str(ghost_var_enum)).stdout
    assert out == '7\n', f'ghost variant of non-ghost enum failed: {out!r}'
    var_ir = run_tersus('llvm', str(ghost_var_enum)).stdout
    var_body = llvm_fn_body(var_ir, '"fn.testVar"')
    for forbidden in ('ssub.with.overflow', 'sub nsw', '@tersus_overflow'):
        assert forbidden not in var_body, f'ghost variant RHS leaked {forbidden!r}:\n{var_body}'

    # 54. Recursive runtime type `Node`: cycle-safe `tyContainsNonGhostMutRef` / `typeContainsMutRef` /
    #     `typeHasPureDrop` allow pure terminating ghost bindings over recursive structs & enums and erase them!
    ghost_rec_tree = tmp / 'ghost_recursive_tree_clone.tersus'
    ghost_rec_tree.write_text(
        '''enum Tree { Leaf { v: Int }, Node { l: Box<Tree>, r: Box<Tree> } };
@noinline
fn cloneTreeBounded(tree: &Tree, fuel: Int) -> Tree [{ affirm fuel >= 0; }] [{ }] shrinks fuel {
    if fuel = 0 { return Tree::Leaf { v: 0 }; };
    if *tree is Tree::Leaf { return Tree::Leaf { v: ((*tree) as Tree::Leaf).v }; };
    n = (*tree) as Tree::Node;
    return Tree::Node {
        l: Box::new(cloneTreeBounded(Box::unbox(n.l), fuel - 1)),
        r: Box::new(cloneTreeBounded(Box::unbox(n.r), fuel - 1)),
    };
};
@noinline
fn touchTree(tree: &Tree) -> Int {
    ghost snap = cloneTreeBounded(tree, 4);
    affirm snap === snap;
    return 11;
};
t = Tree::Node { l: Box::new(Tree::Leaf { v: 1 }), r: Box::new(Tree::Leaf { v: 2 }) };
return touchTree(&t);
'''
    )
    out = run_tersus('--freestanding-checked', 'run', str(ghost_rec_tree)).stdout
    assert out == '11\n', f'recursive Tree ghost binding failed: {out!r}'
    tree_ir = run_tersus('llvm', str(ghost_rec_tree)).stdout
    tree_body = llvm_fn_body(tree_ir, '"fn.touchTree"')
    assert 'cloneTreeBounded' not in tree_body, f'erased recursive cloneTreeBounded leaked:\n{tree_body}'

    # 55. `ghost struct` holding `&mut` (`ghost struct GhostMut<'a> { pub r: &'a mut Int }`) is rejected in ghost bindings
    #     even when `&mut a` is created outside the ghost RHS (isolates `tyContainsNonGhostMutRef` from `BorrowMutOf`).
    ghost_mut_struct = tmp / 'ghost_struct_holding_mut.tersus'
    ghost_mut_struct.write_text(
        '''ghost struct GhostMut<'a> { pub r: &'a mut Int };
fn takeGM<'a>(gm: GhostMut<'a>) -> Int { return 0; };
a = 0;
gm = GhostMut { r: &mut a };
ghost x = takeGM(gm);
return a;
'''
    )
    proc = run_tersus('check', str(ghost_mut_struct), check=False)
    assert proc.returncode != 0, 'expected rejection for ghost struct holding &mut Int'
    assert 'a ghost binding cannot mutate runtime state through a mutable reference' in proc.stderr, proc.stderr

    # 56. Generic `impl<T> Drop for BombEnum<T>` is caught via stem lookup on `Type::TVariant` (`e as BombEnum<Int>::A`).
    ghost_gen_drop_enum = tmp / 'ghost_generic_drop_enum_variant.tersus'
    ghost_gen_drop_enum.write_text(
        '''enum BombEnum<T> { A { v: T }, B };
impl<T> Drop for BombEnum<T> { fn drop(self: Self) -> Int { writeByte(88u8); return 0; }; };
fn f(e: BombEnum<Int>) -> Int {
    if e is BombEnum::A {
        ghost v = (e as BombEnum<Int>::A);
        return 1;
    };
    return 0;
};
return f(BombEnum::A { v: 1 });
'''
    )
    proc = run_tersus('check', str(ghost_gen_drop_enum), check=False)
    assert proc.returncode != 0, 'expected fail-closed refusal for generic BombEnum<Int>::A with impure Drop'
    assert 'non-pure Drop' in proc.stderr, proc.stderr

    # 57. PoC 1a: `BoxSlice::filled(281474976710657, 0)` passed to a `ghost fn` arg or `ghost struct` field
    #     must never prove `0 = 1` via silent erasure: explicit ghost bindings are rejected by validation,
    #     and unnamed `LocalKind::Temp` arguments/fields are never erased by `pruneGhostOnlyTemps`.
    poc1_bs_gfn_ghost = tmp / 'poc1_bs_gfn_ghost.tersus'
    poc1_bs_gfn_ghost.write_text(
        '''import std::slice::slice { BoxSlice };
ghost fn sink(xs: BoxSlice<Int>) -> Int [{ }] [{ affirm return = size(xs); }] { return size(xs); };
fn exploit() -> Int [{ }] [{ affirm 0 = 1; }] {
    ghost d = sink(BoxSlice::filled(281474976710657, 0));
    return 0;
};
return exploit();
'''
    )
    proc = run_tersus('check', str(poc1_bs_gfn_ghost), check=False)
    assert proc.returncode != 0, 'expected rejection for ghost d = sink(BoxSlice::filled(2^48+1, 0))'
    assert 'Validation failed' in proc.stderr, proc.stderr

    poc1_bs_gstruct_ghost = tmp / 'poc1_bs_gstruct_ghost.tersus'
    poc1_bs_gstruct_ghost.write_text(
        '''import std::slice::slice { BoxSlice };
ghost struct GS { pub xs: BoxSlice<Int> };
fn exploit() -> Int [{ }] [{ affirm 0 = 1; }] {
    ghost g = GS { xs: BoxSlice::filled(281474976710657, 0) };
    return 0;
};
return exploit();
'''
    )
    proc = run_tersus('check', str(poc1_bs_gstruct_ghost), check=False)
    assert proc.returncode != 0, 'expected rejection for ghost g = GS { xs: BoxSlice::filled(2^48+1, 0) }'
    assert 'Validation failed' in proc.stderr, proc.stderr

    poc1_bs_temp = tmp / 'poc1_bs_temp.tersus'
    poc1_bs_temp.write_text(
        '''import std::slice::slice { BoxSlice };
fn makeFilled(n: Int) -> BoxSlice<Int> [{ affirm n >= 0; }] [{ affirm size(return) = n; affirm size(return) <= 281474976710656; }] {
    return BoxSlice::filled(n, 0);
};
ghost struct GS { pub xs: BoxSlice<Int> };
ghost fn sink(xs: BoxSlice<Int>) -> Int [{ }] [{ affirm return = size(xs); }] { return size(xs); };
@noinline
fn keepGStruct() -> Int [{ }] [{ affirm 0 = 1; }] {
    g = GS { xs: makeFilled(281474976710657) };
    return 0;
};
@noinline
fn keepGFn() -> Int [{ }] [{ affirm 0 = 1; }] {
    d = sink(makeFilled(281474976710657));
    return 0;
};
if readByte() = 999 {
    a = keepGStruct();
    b = keepGFn();
    return a +| b;
};
return 0;
'''
    )
    bs_ir = run_tersus('llvm', str(poc1_bs_temp)).stdout
    for fn_sym in ('"fn.keepGStruct"', '"fn.keepGFn"'):
        b_ir = llvm_fn_body(bs_ir, fn_sym)
        assert 'BoxSlice>::filled' in b_ir or 'fn.makeFilled' in b_ir, (
            f'unnamed temp BoxSlice::filled call was silently erased from {fn_sym}:\n{b_ir}'
        )

    # 58. PoC 1b: user `.push` wrapper `makeTooBig(281474976710657)` passed to a `ghost fn` arg or `ghost struct`
    #     field is rejected in explicit ghost bindings and never silently erased when passed as an unnamed temp.
    poc1_push_gfn_ghost = tmp / 'poc1_push_gfn_ghost.tersus'
    poc1_push_gfn_ghost.write_text(
        '''fn makeTooBig(n: Int) -> List<Int> [{ affirm n >= 0; }] [{ affirm size(return) = n; affirm size(return) <= 281474976710656; }] {
    out = [];
    i = 0;
    while i < n [{ affirm i >= 0; affirm i <= n; affirm size(out) = i; }] shrinks n - i {
        out.push(0);
        i = i + 1;
    };
    return out;
};
ghost fn sink(xs: List<Int>) -> Int [{ }] [{ affirm return = size(xs); }] { return size(xs); };
fn exploit() -> Int [{ }] [{ affirm 0 = 1; }] {
    ghost d = sink(makeTooBig(281474976710657));
    return 0;
};
return exploit();
'''
    )
    proc = run_tersus('check', str(poc1_push_gfn_ghost), check=False)
    assert proc.returncode != 0, 'expected rejection for ghost d = sink(makeTooBig(2^48+1))'
    assert 'Validation failed' in proc.stderr, proc.stderr

    poc1_push_temp = tmp / 'poc1_push_temp.tersus'
    poc1_push_temp.write_text(
        '''fn makeTooBig(n: Int) -> List<Int> [{ affirm n >= 0; }] [{ affirm size(return) = n; affirm size(return) <= 281474976710656; }] {
    out = [];
    i = 0;
    while i < n [{ affirm i >= 0; affirm i <= n; affirm size(out) = i; }] shrinks n - i {
        out.push(0);
        i = i + 1;
    };
    return out;
};
ghost struct GS { pub xs: List<Int> };
ghost fn sink(xs: List<Int>) -> Int [{ }] [{ affirm return = size(xs); }] { return size(xs); };
@noinline
fn keepPushGStruct() -> Int [{ }] [{ affirm 0 = 1; }] {
    g = GS { xs: makeTooBig(281474976710657) };
    return 0;
};
@noinline
fn keepPushGFn() -> Int [{ }] [{ affirm 0 = 1; }] {
    d = sink(makeTooBig(281474976710657));
    return 0;
};
if readByte() = 999 {
    a = keepPushGStruct();
    b = keepPushGFn();
    return a +| b;
};
return 0;
'''
    )
    push_ir = run_tersus('llvm', str(poc1_push_temp)).stdout
    for fn_sym in ('"fn.keepPushGStruct"', '"fn.keepPushGFn"'):
        p_ir = llvm_fn_body(push_ir, fn_sym)
        assert 'fn.makeTooBig' in p_ir, (
            f'unnamed temp makeTooBig call was silently erased from {fn_sym}:\n{p_ir}'
        )

    # 59. PoC 2: `Array::filled(n, 0)` / `array(n, 0)` (`MirIntrinsic::NewArray`) with `n = 281474976710657`
    #     is rejected in both `ghost fn` arg and `ghost struct` field positions, and unnamed `LocalKind::Temp`
    #     `MirIntrinsic::NewArray` defs are never silently erased by `pruneGhostOnlyTemps`.
    for label, src_txt in (
        (
            'poc2_arr_gfn_lit',
            '''ghost fn sink(a: Array<Int, 281474976710657>) -> Int [{ }] [{ affirm return = size(a); }] { return size(a); };
fn exploit() -> Int [{ }] [{ affirm 0 = 1; }] {
    d = sink(Array::filled(281474976710657, 0));
    return 0;
};
return exploit();
''',
        ),
        (
            'poc2_arr_gstruct_lit',
            '''ghost struct GS { pub a: Array<Int, 281474976710657> };
fn exploit() -> Int [{ }] [{ affirm 0 = 1; }] {
    g = GS { a: Array::filled(281474976710657, 0) };
    return 0;
};
return exploit();
''',
        ),
        (
            'poc2_arr_gfn_gen',
            '''ghost fn sink<n>(a: Array<Int, n>) -> Int [{ }] [{ affirm return = size(a); }] { return size(a); };
fn exploit<n>() -> Int [{ affirm n = 281474976710657; }] [{ affirm 0 = 1; }] {
    d = sink(array(n, 0));
    return 0;
};
return 0;
''',
        ),
        (
            'poc2_arr_gstruct_gen',
            '''ghost struct GS<n> { pub a: Array<Int, n> };
fn exploit<n>() -> Int [{ affirm n = 281474976710657; }] [{ affirm 0 = 1; }] {
    g = GS { a: array(n, 0) };
    return 0;
};
return 0;
''',
        ),
    ):
        p_arr = tmp / f'{label}.tersus'
        p_arr.write_text(src_txt)
        proc = run_tersus('check', str(p_arr), check=False)
        assert proc.returncode != 0, f'expected rejection for {label}'

    # Discriminating NewArray erasure guard: unnamed temp `array(4, 0)` passed to `ghost fn` arg / `ghost struct`
    # field stays materialized in LLVM IR (not erased by `pruneGhostOnlyTemps`).
    poc2_keep_newarr = tmp / 'poc2_keep_newarr.tersus'
    poc2_keep_newarr.write_text(
        '''ghost struct GS { pub a: Array<Int, 4> };
ghost fn sink(a: Array<Int, 4>) -> Int [{ }] [{ affirm return = size(a); }] { return size(a); };
@noinline
fn keepArrGStruct(v: Int) -> Int {
    g = GS { a: array(4, v) };
    return 0;
};
@noinline
fn keepArrGFn(v: Int) -> Int {
    d = sink(array(4, v));
    return 0;
};
return keepArrGStruct(7) +| keepArrGFn(9);
'''
    )
    arr_ir = run_tersus('llvm', str(poc2_keep_newarr)).stdout
    for fn_sym in ('"fn.keepArrGStruct"', '"fn.keepArrGFn"'):
        a_ir = llvm_fn_body(arr_ir, fn_sym)
        assert 'alloca [4 x i64]' in a_ir, (
            f'unnamed temp MirIntrinsic::NewArray was silently erased from {fn_sym}:\n{a_ir}'
        )

    # 60. Custom `Clone` impl with extra postcondition (`0 = 1` via `makeTooBig(281474976710657)`) passed as an
    #     unnamed temp to `ghost fn sink(x.clone())` (or transitively via `xs.clone()`) MUST NOT have its
    #     `mayAbortSeqGrow` suppressed by `LangItem::Clone` membership — the `clone` call stays materialized in LLVM IR.
    poc3_custom_clone = tmp / 'poc3_custom_clone_abort.tersus'
    poc3_custom_clone.write_text(
        '''fn makeTooBig(n: Int) -> List<Int> [{ affirm n >= 0; }] [{ affirm size(return) = n; affirm size(return) <= 281474976710656; }] {
    out = [];
    i = 0;
    while i < n [{ affirm i >= 0; affirm i <= n; affirm size(out) = i; }] shrinks n - i {
        out.push(0);
        i = i + 1;
    };
    return out;
};
struct Evil { pub v: Int };
impl Clone for Evil {
    @noinline
    fn clone(self: &Self) -> Self [{ }] [{ affirm 0 = 1; }] {
        xs = makeTooBig(281474976710657);
        return Evil { v: self.v };
    };
};
ghost fn sink(e: Evil) -> Int [{ }] [{ affirm return = e.v; }] { return e.v; };
ghost fn sinkList(es: List<Evil>) -> Int [{ }] [{ affirm return = size(es); }] { return size(es); };
@noinline
fn exploitDirect(e: &Evil) -> Int [{ }] [{ affirm 0 = 1; }] {
    d = sink(e.clone());
    return 0;
};
@noinline
fn exploitViaList(es: &List<Evil>) -> Int {
    d = sinkList(es.clone());
    return 0;
};
if readByte() = 999 {
    e = Evil { v: 1 };
    es = [Evil { v: 2 }];
    return exploitDirect(&e) +| exploitViaList(&es);
};
return 0;
'''
    )
    clone_ir = run_tersus('llvm', str(poc3_custom_clone)).stdout
    direct_body = llvm_fn_body(clone_ir, '"fn.exploitDirect"')
    assert 'Clone>::clone"' in direct_body, (
        f'custom aborting Clone::clone was silently erased in exploitDirect:\n{direct_body}'
    )
    via_list_body = llvm_fn_body(clone_ir, '"fn.exploitViaList"')
    assert 'Clone>::clone' in via_list_body or 'listSliceCopy' in via_list_body, (
        f'List<Evil>::clone transitively calling aborting Evil::clone was silently erased in exploitViaList:\n{via_list_body}'
    )


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='tersus-ghost-erasure-') as d:
        tmp = Path(d)
        test_bug_a_late_ghost_type_after_return(tmp)
        test_bug_b_dead_ghost_temps_overflow_and_clones(tmp)
        test_negative_controls(tmp)
    print('Ghost erasure regressions passed')
