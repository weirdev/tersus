#!/usr/bin/env python3
"""Verify Step 9 (Rule 3 niche optimization for &T and &mut T):
1. Sizes & representations across normal (-O0), -O2, and --freestanding-checked -O2:
   - Option<&Int> (8, 8), Option<&mut Int> (8, 8), reversed MaybeRef (8, 8),
     SecondPtr (16, 8), Nested (16, 8), MultiPtr (24, 8), Array<Option<&Int>, 8> (64, 8),
     List<Option<&Int>>.
   - Exclusions that MUST keep explicit tags:
     Option<Uninit<&Int>> (16, 8) + Step 7 e5 returning 21,
     Option<Option<&Int>> (16, 8), Option<Addr<Int>> (16, 8), Option<Int> (16, 8),
     Option<Cell<&Int>>, Option<RefCell<&Int>>, Option<@sharedMutable wrapper> (16, 8),
     Tri (3 variants, 16, 8), SameSize (byte + &Int, 16, 8).
2. LLVM IR checks:
   - Option<&Int> and Option<&mut Int> are passed and returned in registers as `{ ptr }`,
     NOT `[1 x i64]` / `i64`.
   - Option<(Int, &Int)> -> `{ i64, ptr }`, Option<(&Int, Int)> -> `{ ptr, i64 }`.
   - Niche checks use `icmp eq ptr ..., null` / `icmp ne ptr ..., null`, and empty
     variant construction uses `store ptr null` (8 B) or `llvm.memset` (16+ B).
3. Runtime behavior:
   - Moves, match, is, &mut borrows, printing in declaration order, intrinsic::staticRef
     (empty and payload variants), closures, threads, Block::cast (accept Option<&Int> <-> Int,
     refuse Option<&Int> <-> (Int, Int)), and exact-once Drop (0 drops for empty, 1 for payload).
"""

import re
import subprocess
import sys
import tempfile
from pathlib import Path

IR_PASSING_SRC = r'''
@noinline
fn idOptRef(o: Option<&Int>) -> Option<&Int> from (o) [{}] [{}] {
    return o;
};

@noinline
fn makeOptMut(y: &mut Int, some: Bool) -> Option<&mut Int> from (y) [{}] [{}] {
    if some { return Option::Some { value: &mut *y }; };
    return Option::None;
};

@noinline
fn idOptPairIR(o: Option<(Int, &Int)>) -> Option<(Int, &Int)> from (o) [{}] [{}] {
    return o;
};

@noinline
fn idOptPairRI(o: Option<(&Int, Int)>) -> Option<(&Int, Int)> from (o) [{}] [{}] {
    return o;
};

@noinline
fn unwrapOr(o: Option<&Int>, fallback: Int) -> Int [{}] [{}] {
    return match o {
        Option::None => fallback,
        Option::Some { value } => *value,
    };
};

x = 19;
y = 23;
a = idOptRef(Option::Some { value: &x });
b = idOptRef(Option::None);
omSome = makeOptMut(&mut y, true);
omHit = 0;
if omSome is Option::Some {
    r = (omSome as Option::Some).value;
    *r = *r +| 1;
    omHit = 1;
};
omNone = makeOptMut(&mut y, false);
p1 = idOptPairIR(Option::Some { value: (3, &x) });
p2 = idOptPairRI(Option::Some { value: (&x, 7) });
s1 = match p1 { Option::None => 0, Option::Some { value } => value.0 +| *(value.1) };
s2 = match p2 { Option::None => 0, Option::Some { value } => *(value.0) +| value.1 };
n0 = if omHit = 1 && omNone is Option::None { 1 } else { 0 };
return unwrapOr(a, 0) +| unwrapOr(b, 5) +| y +| s1 +| s2 +| n0;
'''

CORE_RUNTIME_SRC = r'''
import std::cell { Cell, RefCell };
import std::atomic::atomic { AtomicInt, Ordering };
import std::thread { Thread };

struct Wrap<'a> { pub r: &'a Int };
enum MaybeRef<'a> { Present { r: &'a Int }, Absent };
enum SecondPtr<'a> { Empty, Full { n: Int, r: &'a Int } };
enum SecondStatic { Empty, Full { n: Int, r: &'static Int } };
enum Nested<'a> { Empty, Full { pair: (Int, Wrap<'a>) } };
enum MultiPtr<'a> { Empty, Full { a: (Int, &'a Int), b: &'a Int } };
enum Tri<'a> { A, B, C { r: &'a Int } };
enum SameSize<'a> { Empty, Full { b: Byte, r: &'a Int } };
enum Out<T> { Missing, Found { v: T } };

@sharedMutable
struct SharedRef<'a> { pub r: &'a Int };

struct DropTracker<'a> { pub tag: Int, pub counter: &'a AtomicInt };
impl<'a> Drop for DropTracker<'a> {
    fn drop(self: Self) -> Int {
        d = self.counter.fetchAdd(self.tag, Ordering::SeqCst);
        return 0;
    };
};

enum DropNiche<'a> { Empty, Full { d: DropTracker<'a>, r: &'a Int } };
enum DropNicheRev<'a> { Full { r: &'a Int, d: DropTracker<'a> }, Empty };

fn dropBothEmpty() -> Int ~ {
    let dn0: DropNiche<'_> = DropNiche::Empty;
    let dr0: DropNicheRev<'_> = DropNicheRev::Empty;
    return 0;
};

fn dropBothFull(cnt: &AtomicInt, x: &Int, y: &Int) -> Int ~ {
    let dn1: DropNiche<'_> = DropNiche::Full { d: DropTracker { tag: 10, counter: &cnt }, r: &x };
    let dr1: DropNicheRev<'_> = DropNicheRev::Full { r: &y, d: DropTracker { tag: 100, counter: &cnt } };
    return 0;
};

fn dropOverwriteFullWithEmpty(cnt: &AtomicInt, x: &Int) -> Int ~ {
    let mutSlot: DropNiche<'_> = DropNiche::Full { d: DropTracker { tag: 1000, counter: &cnt }, r: &x };
    mutSlot = DropNiche::Empty;
    return 0;
};

fn applyNicheCl(f: &Closure<fn(Int) -> Int>, k: Int) -> Int ~ {
    return f(k);
};

fn runE5() -> Int ~ {
    let o: Out<Uninit<&Int>> = Out::Found { v: Uninit::empty() };
    return match o { Out::Missing => 0, Out::Found { v: _ } => 21 };
};

fn runCore() -> Int ~ {
    // 1. Sizes & alignments
    let pOptRef: Addr<Option<&Int>> = Addr::null();
    let pOptMut: Addr<Option<&mut Int>> = Addr::null();
    let pMaybe: Addr<MaybeRef<'_>> = Addr::null();
    let pSecond: Addr<SecondPtr<'_>> = Addr::null();
    let pNested: Addr<Nested<'_>> = Addr::null();
    let pMulti: Addr<MultiPtr<'_>> = Addr::null();
    let pUninit: Addr<Option<Uninit<&Int>>> = Addr::null();
    let pNestOpt: Addr<Option<Option<&Int>>> = Addr::null();
    let pAddr: Addr<Option<Addr<Int>>> = Addr::null();
    let pInt: Addr<Option<Int>> = Addr::null();
    let pCell: Addr<Cell<&Int>> = Addr::null();
    let pOptCell: Addr<Option<Cell<&Int>>> = Addr::null();
    let pRefCell: Addr<RefCell<&Int>> = Addr::null();
    let pOptRefCell: Addr<Option<RefCell<&Int>>> = Addr::null();
    let pShared: Addr<SharedRef<'_>> = Addr::null();
    let pOptShared: Addr<Option<SharedRef<'_>>> = Addr::null();
    let pTri: Addr<Tri<'_>> = Addr::null();
    let pSame: Addr<SameSize<'_>> = Addr::null();
    let pArr: Addr<Array<Option<&Int>, 8>> = Addr::null();

    if intrinsic::slotSize(pOptRef) != 8 || intrinsic::slotAlign(pOptRef) != 8 { return 1; };
    if intrinsic::slotSize(pOptMut) != 8 || intrinsic::slotAlign(pOptMut) != 8 { return 2; };
    if intrinsic::slotSize(pMaybe) != 8 || intrinsic::slotAlign(pMaybe) != 8 { return 3; };
    if intrinsic::slotSize(pSecond) != 16 || intrinsic::slotAlign(pSecond) != 8 { return 4; };
    if intrinsic::slotSize(pNested) != 16 || intrinsic::slotAlign(pNested) != 8 { return 5; };
    if intrinsic::slotSize(pMulti) != 24 || intrinsic::slotAlign(pMulti) != 8 { return 6; };
    if intrinsic::slotSize(pUninit) != 16 || intrinsic::slotAlign(pUninit) != 8 { return 7; };
    if intrinsic::slotSize(pNestOpt) != 16 || intrinsic::slotAlign(pNestOpt) != 8 { return 8; };
    if intrinsic::slotSize(pAddr) != 16 || intrinsic::slotAlign(pAddr) != 8 { return 9; };
    if intrinsic::slotSize(pInt) != 16 || intrinsic::slotAlign(pInt) != 8 { return 10; };
    if intrinsic::slotSize(pOptCell) <= intrinsic::slotSize(pCell) { return 11; };
    if intrinsic::slotSize(pOptRefCell) <= intrinsic::slotSize(pRefCell) { return 12; };
    if intrinsic::slotSize(pShared) != 8 || intrinsic::slotSize(pOptShared) != 16 { return 13; };
    if intrinsic::slotSize(pTri) != 16 || intrinsic::slotSize(pSame) != 16 { return 14; };
    if intrinsic::slotSize(pArr) != 64 || intrinsic::slotAlign(pArr) != 8 { return 15; };
    if runE5() != 21 { return 16; };

    // 2. Moves, match, is, &mut borrows, Option<Option<&Int>>, Cell/RefCell
    x = 100;
    y = 200;
    let m1: MaybeRef<'_> = MaybeRef::Present { r: &x };
    let m2: MaybeRef<'_> = MaybeRef::Absent;
    if !(m1 is MaybeRef::Present) || !(m2 is MaybeRef::Absent) { return 17; };
    mv = m1;
    if match mv { MaybeRef::Present { r } => *r, MaybeRef::Absent => 0 } != 100 { return 18; };

    mutVal = 50;
    let om: Option<&mut Int> = Option::Some { value: &mut mutVal };
    match om {
        Option::None => { return 19; },
        Option::Some { value } => { *value = *value +| 7; },
    };
    if mutVal != 57 { return 20; };

    let oo0: Option<Option<&Int>> = Option::None;
    let oo1: Option<Option<&Int>> = Option::Some { value: Option::None };
    oo2 = Option::Some { value: Option::Some { value: &y } };
    if !(oo0 is Option::None) { return 21; };
    if match oo1 { Option::None => 1, Option::Some { value } => if value is Option::None { 0 } else { 2 } } != 0 { return 22; };
    if match oo2 { Option::None => 0, Option::Some { value } => match value { Option::None => 0, Option::Some { value: r } => *r } } != 200 { return 23; };

    rx = intrinsic::staticRef(100);
    ry = intrinsic::staticRef(200);
    let c0: Option<Cell<&'static Int>> = Option::Some { value: Cell::new(rx) };
    if match c0 { Option::None => 0, Option::Some { value } => *(value.intoInner()) } != 100 { return 24; };
    let rc0: Option<RefCell<&'static Int>> = Option::Some { value: RefCell::new(ry) };
    if match rc0 { Option::None => 0, Option::Some { value } => *(value.intoInner()) } != 200 { return 25; };
    let sh0: Option<SharedRef<'_>> = Option::Some { value: SharedRef { r: &x } };
    if match sh0 { Option::None => 0, Option::Some { value } => *(value.r) } != 100 { return 38; };

    // 3. Array<Option<&Int>, 8> & List<Option<&Int>>
    let arr: Array<Option<&'static Int>, 8> = array(8, Option::None);
    da1 = set(&mut arr, 1, Option::Some { value: rx });
    da2 = set(&mut arr, 2, Option::Some { value: ry });
    da3 = set(&mut arr, 5, Option::Some { value: rx });
    da4 = set(&mut arr, 7, Option::Some { value: ry });
    sumA = 0;
    for i in 0..8 {
        sumA = sumA +| match get(arr, i) { Option::None => 0, Option::Some { value } => *value };
    };
    if sumA != 600 { return 26; };
    let lst: List<Option<&'static Int>> = [];
    lst.push(Option::None);
    lst.push(Option::Some { value: rx });
    lst.push(Option::None);
    lst.push(Option::Some { value: ry });
    sumL = 0;
    for i in 0..size(&lst) {
        sumL = sumL +| match get(&lst, i) { Option::None => 0, Option::Some { value } => *value };
    };
    if sumL != 300 { return 27; };

    // 4. staticRef for empty & payload variants
    let sNone: &'static Option<&'static Int> = intrinsic::staticRef(Option<&'static Int>::None);
    let sSome: &'static Option<&'static Int> = intrinsic::staticRef(Option<&'static Int>::Some { value: intrinsic::staticRef(333) });
    let sSecE: &'static SecondStatic = intrinsic::staticRef(SecondStatic::Empty);
    let sSecF: &'static SecondStatic = intrinsic::staticRef(SecondStatic::Full { n: 400, r: intrinsic::staticRef(44) });
    if !((*sNone) is Option::None) { return 28; };
    if match *sSome { Option::None => 0, Option::Some { value } => *value } != 333 { return 29; };
    if !((*sSecE) is SecondStatic::Empty) { return 30; };
    if match *sSecF { SecondStatic::Empty => 0, SecondStatic::Full { n, r } => n +| *r } != 444 { return 31; };

    // 5. Exact-once Drop (0 for Empty, 1 for Full, both normal and reversed variants)
    cnt = AtomicInt::new(0);
    dd0 = dropBothEmpty();
    if cnt.load(Ordering::SeqCst) != 0 { return 32; };
    dd1 = dropBothFull(&cnt, &x, &y);
    if cnt.load(Ordering::SeqCst) != 110 { return 33; };
    // Overwriting Full with Empty drops old Full exactly once, then Empty drops 0 times.
    dd2 = dropOverwriteFullWithEmpty(&cnt, &x);
    if cnt.load(Ordering::SeqCst) != 1110 { return 34; };

    // 6. Closures capturing niche enums
    let cSome: Option<&'static Int> = Option::Some { value: intrinsic::staticRef(100) };
    let cNone: Option<&'static Int> = Option::None;
    let cl: Closure<fn(Int) -> Int> = move fn(&self, k: Int) -> Int =>
        (match cSome { Option::None => 0, Option::Some { value } => *value })
        +| (match cNone { Option::None => 0, Option::Some { value } => *value })
        +| k;
    if applyNicheCl(&cl, 7) != 107 { return 35; };

    // 7. Thread passing static niche enum
    let thOpt: Option<&'static Int> = Option::Some { value: intrinsic::staticRef(88) };
    th = Thread::spawn(move fn() -> Int =>
        match thOpt { Option::None => 0, Option::Some { value } => *value }
    );
    if th.join() != 88 { return 36; };

    let thNone: Option<&'static Int> = Option::None;
    th2 = Thread::spawn(move fn() -> Int =>
        match thNone { Option::None => 99, Option::Some { value } => *value }
    );
    if th2.join() != 99 { return 37; };

    return 0;
};

return runCore();
'''

PRINT_NICHE_SRC = r'''
enum SecondPtr { Empty, Full { n: Int, r: &'static Int } };
enum MaybeRef { Present { r: &'static Int }, Absent };
struct ShowNiche {
    pub o0: Option<&'static Int>,
    pub o1: Option<&'static Int>,
    pub s0: SecondPtr,
    pub s1: SecondPtr,
    pub m0: MaybeRef,
    pub m1: MaybeRef,
};
r = intrinsic::staticRef(42);
return ShowNiche {
    o0: Option::None,
    o1: Option::Some { value: r },
    s0: SecondPtr::Empty,
    s1: SecondPtr::Full { n: 7, r: r },
    m0: MaybeRef::Absent,
    m1: MaybeRef::Present { r: r },
};
'''

CAST_ACCEPT_SRC = r'''
fn castOptRefIntRoundTrip() -> Int ~ {
    (p, b) = Addr::alloc(2);
    let pI: Addr<Int> = p;
    let bI: Block<Int> = b;
    let pO: Addr<Option<&Int>> = Addr::cast(pI);
    let bO: Block<Option<&Int>> = Block::cast(bI);
    affirm whole(bO);
    x = 123;
    bO = Addr::write(pO, 0, Option::Some { value: &x }, bO);
    bO = Addr::write(pO, 1, Option::None, bO);
    v0 = Addr::get(pO, 0, bO);
    v1 = Addr::get(pO, 1, bO);
    bO = Addr::dropValue(pO, 0, bO);
    bO = Addr::dropValue(pO, 1, bO);
    let pBack: Addr<Int> = Addr::cast(pO);
    let bBack: Block<Int> = Block::cast(bO);
    affirm whole(bBack);
    d = Addr::free(pBack, bBack);
    r0 = match v0 { Option::None => -1, Option::Some { value } => *value };
    r1 = match v1 { Option::None => 1000, Option::Some { value } => *value };
    return r0 +% r1;
};

return castOptRefIntRoundTrip();
'''

CAST_REFUSE_16_SRC = r'''
(p, b) = Addr::alloc(1);
let pO: Addr<Option<&Int>> = p;
let bO: Block<Option<&Int>> = b;
let pPair: Addr<(Int, Int)> = Addr::cast(pO);
let bPair: Block<(Int, Int)> = Block::cast(bO);
d = Addr::free(pPair, bPair);
return 0;
'''

CAST_REFUSE_UNINIT_TO_INT_SRC = r'''
(p, b) = Addr::alloc(1);
let pU: Addr<Option<Uninit<&Int>>> = p;
let bU: Block<Option<Uninit<&Int>>> = b;
let pI: Addr<Int> = Addr::cast(pU);
let bI: Block<Int> = Block::cast(bU);
d = Addr::free(pI, bI);
return 0;
'''

CAST_GHOST_TUPLES_SRC = r'''
ghost struct G { pub x: Int };
ghost struct GhostRef<'a> { pub r: &'a Int };
struct Holder { pub x: Option<(Int, Block<Int>)> };
enum GhostEmpty<'a> { Empty { ghost p: Block<Int> }, Full { r: &'a Int } };
enum NicheInGhostStruct<'a> { Empty, Full { g: GhostRef<'a> } };

fn testGhostCasts() -> Int ~ {
    // 1. Option<(Int, Block<Int>)> (16, 8) <-> Option<Int> (16, 8)
    (p1, b1) = Addr::alloc(1);
    let pA1: Addr<Option<(Int, Block<Int>)>> = p1;
    let bA1: Block<Option<(Int, Block<Int>)>> = b1;
    let pB1: Addr<Option<Int>> = Addr::cast(pA1);
    let bB1: Block<Option<Int>> = Block::cast(bA1);
    affirm whole(bB1);
    d1 = Addr::free(pB1, bB1);

    // 2. Option<(&Int, Block<Int>)> (8, 8) <-> Int (8, 8)
    (p2, b2) = Addr::alloc(1);
    let pA2: Addr<Option<(&Int, Block<Int>)>> = p2;
    let bA2: Block<Option<(&Int, Block<Int>)>> = b2;
    let pB2: Addr<Int> = Addr::cast(pA2);
    let bB2: Block<Int> = Block::cast(bA2);
    affirm whole(bB2);
    d2 = Addr::free(pB2, bB2);

    // 3. Option<(&Int, G)> (8, 8) <-> Int (8, 8)
    (p3, b3) = Addr::alloc(1);
    let pA3: Addr<Option<(&Int, G)>> = p3;
    let bA3: Block<Option<(&Int, G)>> = b3;
    let pB3: Addr<Int> = Addr::cast(pA3);
    let bB3: Block<Int> = Block::cast(bA3);
    affirm whole(bB3);
    d3 = Addr::free(pB3, bB3);

    // 4. struct Holder { x: Option<(Int, Block<Int>)> } (16, 8) <-> (Int, Int) (16, 8)
    (p4, b4) = Addr::alloc(1);
    let pA4: Addr<Holder> = p4;
    let bA4: Block<Holder> = b4;
    let pB4: Addr<(Int, Int)> = Addr::cast(pA4);
    let bB4: Block<(Int, Int)> = Block::cast(bA4);
    affirm whole(bB4);
    d4 = Addr::free(pB4, bB4);

    // 5. GhostEmpty (8, 8) <-> Int (8, 8) and NicheInGhostStruct (1, 1) <-> Byte (1, 1)
    (p5, b5) = Addr::alloc(1);
    let pA5: Addr<GhostEmpty<'_>> = p5;
    let bA5: Block<GhostEmpty<'_>> = b5;
    let pB5: Addr<Int> = Addr::cast(pA5);
    let bB5: Block<Int> = Block::cast(bA5);
    affirm whole(bB5);
    d5 = Addr::free(pB5, bB5);

    (p6, b6) = Addr::alloc(1);
    let pA6: Addr<NicheInGhostStruct<'_>> = p6;
    let bA6: Block<NicheInGhostStruct<'_>> = b6;
    let pB6: Addr<Byte> = Addr::cast(pA6);
    let bB6: Block<Byte> = Block::cast(bA6);
    affirm whole(bB6);
    d6 = Addr::free(pB6, bB6);

    return 42;
};

return testGhostCasts();
'''

IR_MIXED_NICHE_SRC = r'''
@repr(C)
struct CAddr { pub p: Addr<Int>, pub a: Byte };

enum ZeroArrNiche<'a> { Empty, Full { z: Array<Int, 0>, r: &'a Int } };
enum FloatNiche<'a> { Empty, Full { x: F64, r: &'a Int } };
enum SubWordNiche<'a> { Empty, Full { a: I32, b: I32, r: &'a Int } };
enum EnumWithReprC<'a> { Empty, Full { c: CAddr, r: &'a Int } };

@noinline
fn idZeroArr(o: ZeroArrNiche<'_>) -> ZeroArrNiche<'_> from (o) [{}] [{}] {
    return o;
};

@noinline
fn idFloatNiche(o: FloatNiche<'_>) -> FloatNiche<'_> from (o) [{}] [{}] {
    return o;
};

@noinline
fn idSubWord(o: SubWordNiche<'_>) -> SubWordNiche<'_> from (o) [{}] [{}] {
    return o;
};

@noinline
fn checkReprC(o: EnumWithReprC<'_>) -> Int [{}] [{}] {
    return match o {
        EnumWithReprC::Empty => 0,
        EnumWithReprC::Full { c, r } => toInt(c.a) +| *r,
    };
};

x = 17;
z1 = idZeroArr(ZeroArrNiche::Full { z: array(0, 0), r: &x });
z0 = idZeroArr(ZeroArrNiche::Empty);
f1 = idFloatNiche(FloatNiche::Full { x: F64::fromInt(5), r: &x });
f0 = idFloatNiche(FloatNiche::Empty);
s1 = idSubWord(SubWordNiche::Full { a: I32::from(10), b: I32::from(20), r: &x });
s0 = idSubWord(SubWordNiche::Empty);
let pNull: Addr<Int> = Addr::null();
rc1 = checkReprC(EnumWithReprC::Full { c: CAddr { p: pNull, a: toByte(3) }, r: &x });
rc0 = checkReprC(EnumWithReprC::Empty);

vz = match z1 { ZeroArrNiche::Empty => 0, ZeroArrNiche::Full { z: _, r } => *r };
vz0 = if z0 is ZeroArrNiche::Empty { 1 } else { 0 };
vf = match f1 { FloatNiche::Empty => 0, FloatNiche::Full { x: fx, r } => (if fx = F64::fromInt(5) { 5 } else { 0 }) +| *r };
vf0 = if f0 is FloatNiche::Empty { 1 } else { 0 };
vs = match s1 { SubWordNiche::Empty => 0, SubWordNiche::Full { a, b, r } => I32::toInt(a) +| I32::toInt(b) +| *r };
vs0 = if s0 is SubWordNiche::Empty { 1 } else { 0 };
// 17 + 1 + 22 + 1 + 47 + 1 + 20 + 0 = 109
return vz +| vz0 +| vf +| vf0 +| vs +| vs0 +| rc1 +| rc0;
'''


def run_cmd(cmd, **kwargs):
    return subprocess.run(cmd, capture_output=True, text=True, **kwargs)


def main():
    if len(sys.argv) < 2:
        print("usage: layout_niche_tags_step9.py <tersus-binary>", file=sys.stderr)
        return 2
    tersus = str(Path(sys.argv[1]).resolve())
    with tempfile.TemporaryDirectory(prefix="tersus-layout-step9-") as td:
        root = Path(td)

        # 1. Core runtime suite under -O0, -O2, and --freestanding-checked -O2
        f_core = root / "core_niche.tersus"
        f_core.write_text(CORE_RUNTIME_SRC)
        for extra in (["-O0"], ["-O2"], ["--freestanding-checked", "-O2"]):
            r = run_cmd([tersus, *extra, "run", str(f_core)])
            assert r.returncode == 0 and r.stdout.strip() == "0", (extra, r.returncode, r.stdout, r.stderr)

        # 2. Register passing & niche LLVM IR checks
        f_ir = root / "ir_passing.tersus"
        f_ir.write_text(IR_PASSING_SRC)
        for extra in (["-O0"], ["-O2"], ["--freestanding-checked", "-O2"]):
            r = run_cmd([tersus, *extra, "run", str(f_ir)])
            # 19 + 5 + 24 + (3+19) + (19+7) + 1 = 97
            assert r.returncode == 0 and r.stdout.strip() == "97", (extra, r.returncode, r.stdout, r.stderr)
        r_ir = run_cmd([tersus, "llvm", str(f_ir)])
        assert r_ir.returncode == 0, (r_ir.returncode, r_ir.stderr)
        ir = r_ir.stdout
        assert re.search(r'define [^{]*\{ ptr \} @"fn\.idOptRef"\(\{ ptr \} %p\.\d+\)', ir), \
            "idOptRef must pass and return Option<&Int> as { ptr }, not i64"
        assert re.search(r'define [^{]*\{ ptr \} @"fn\.makeOptMut"\(ptr noalias nonnull', ir), \
            "makeOptMut must return Option<&mut Int> as { ptr }, not i64"
        assert re.search(r'define [^{]*\{ i64, ptr \} @"fn\.idOptPairIR"\(\{ i64, ptr \} %p\.\d+\)', ir), \
            "idOptPairIR must pass and return Option<(Int, &Int)> as { i64, ptr }"
        assert re.search(r'define [^{]*\{ ptr, i64 \} @"fn\.idOptPairRI"\(\{ ptr, i64 \} %p\.\d+\)', ir), \
            "idOptPairRI must pass and return Option<(&Int, Int)> as { ptr, i64 }"
        assert re.search(r'define [^{]*i64 @"fn\.unwrapOr"\(\{ ptr \} %p\.\d+, i64 noundef %p\.\d+\)', ir), \
            "unwrapOr must take Option<&Int> as { ptr }"
        assert "icmp eq ptr " in ir or "icmp ne ptr " in ir, "niche discriminant check must compare ptr against null"
        assert "store ptr null, ptr " in ir, "8-byte niche empty variant must store ptr null"

        # 3. Printing niche enums (declaration order)
        f_pr = root / "print_niche.tersus"
        f_pr.write_text(PRINT_NICHE_SRC)
        want_pr = "ShowNiche { o0: std$core$types$Option::None, o1: std$core$types$Option::Some { value:  }, s0: SecondPtr::Empty, s1: SecondPtr::Full { n: 7, r:  }, m0: MaybeRef::Absent, m1: MaybeRef::Present { r:  } }\n"
        for extra in (["-O0"], ["--freestanding-checked", "-O2"]):
            r = run_cmd([tersus, *extra, "run", str(f_pr)])
            assert r.returncode == 0 and r.stdout == want_pr, (extra, r.returncode, r.stdout, r.stderr)

        # 4. Block::cast accept & refuse under --freestanding-checked
        f_acc = root / "cast_accept.tersus"
        f_acc.write_text(CAST_ACCEPT_SRC)
        r = run_cmd([tersus, "--freestanding-checked", "-O2", "run", str(f_acc)])
        assert r.returncode == 0 and r.stdout.strip() == "1123", (r.returncode, r.stdout, r.stderr)

        for name, src, needle in (
            ("cast_refuse_16.tersus", CAST_REFUSE_16_SRC, "(8,8) and (16,8)"),
            ("cast_refuse_uninit.tersus", CAST_REFUSE_UNINIT_TO_INT_SRC, "(16,8) and (8,8)"),
        ):
            fp = root / name
            fp.write_text(src)
            r = run_cmd([tersus, "--freestanding-checked", "check", str(fp)])
            assert r.returncode != 0 and needle in (r.stderr + r.stdout), (name, r.returncode, r.stdout, r.stderr)

        # 5. Block::cast with ghost-bearing tuples & ghost structs under --freestanding-checked
        f_gt = root / "cast_ghost_tuples.tersus"
        f_gt.write_text(CAST_GHOST_TUPLES_SRC)
        r = run_cmd([tersus, "--freestanding-checked", "-O2", "run", str(f_gt)])
        assert r.returncode == 0 and r.stdout.strip() == "42", (r.returncode, r.stdout, r.stderr)

        # 6. Mixed-field niche enums (Array<T,0>, F64, sub-word I32, @repr(C) CAddr) — runtime + LLVM IR ptr provenance
        f_mx = root / "ir_mixed_niche.tersus"
        f_mx.write_text(IR_MIXED_NICHE_SRC)
        for extra in (["-O0"], ["-O2"], ["--freestanding-checked", "-O2"]):
            r = run_cmd([tersus, *extra, "run", str(f_mx)])
            assert r.returncode == 0 and r.stdout.strip() == "109", (extra, r.returncode, r.stdout, r.stderr)
        r_mx = run_cmd([tersus, "llvm", str(f_mx)])
        assert r_mx.returncode == 0, (r_mx.returncode, r_mx.stderr)
        mx_ir = r_mx.stdout
        assert re.search(r'define [^{]*\{ ptr \} @"fn\.idZeroArr"\(\{ ptr \} %p\.\d+\)', mx_ir), \
            "idZeroArr must pass and return ZeroArrNiche as { ptr }"
        assert re.search(r'define [^{]*\{ i64, ptr \} @"fn\.idFloatNiche"\(\{ i64, ptr \} %p\.\d+\)', mx_ir), \
            "idFloatNiche must pass and return FloatNiche as { i64, ptr }"
        assert re.search(r'define [^{]*\{ i64, ptr \} @"fn\.idSubWord"\(\{ i64, ptr \} %p\.\d+\)', mx_ir), \
            "idSubWord must pass and return SubWordNiche as { i64, ptr }"
        assert re.search(r'define [^{]*i64 @"fn\.checkReprC"\(\{ ptr, i64, ptr \} %p\.\d+\)', mx_ir), \
            "checkReprC must pass EnumWithReprC as { ptr, i64, ptr }"

    print("LAYOUT_NICHE_TAGS_STEP9_OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
