#!/usr/bin/env python3
"""Verify Step 5 (Rule 1 ascending-alignment struct/tuple/enum-payload field reordering):
1. Size & alignment checks: Header (16 B), (Byte, Int, Byte) (16 B), @repr(C) CHeader (24 B),
   mixed alignments with I128/U16/I32/Bool/Byte/ZST, generic Wrap<Header>, and reordered enum payloads.
2. Block::cast with --freestanding-checked: Header -> Tri (16 vs 24) refused, Header <-> (Int, Int)
   (16 == 16) accepted, @repr(C) CHeader <-> Tri (24 == 24) accepted, CHeader -> Header refused.
3. Runtime strides (Array<Header, 4>, List<Header>, Addr::offset on Header and Wrap<Header>),
   static records (reordered, I128, ZST, nested, @repr(C), enum), partial moves, &mut updates,
   Clone, declaration-order drop and print, closures, threads, and pointer-bearing register aggregates
   under both fast and --freestanding-checked modes.
4. LLVM IR inspection confirming reordered 16-byte static record vs 24-byte @repr(C) static record.
"""

import subprocess
import sys
import tempfile
from pathlib import Path

CAST_ACCEPT_SRC = r'''
struct Header { first: Byte, length: Int, last: Byte };
impl Clone for Header { };
impl Copy for Header { };

@repr(C)
struct CHeader { first: Byte, length: Int, last: Byte };
impl Clone for CHeader { };
impl Copy for CHeader { };

struct Tri { a: Int, b: Int, c: Int };
impl Clone for Tri { };
impl Copy for Tri { };

fn castHeaderToPair() -> Int ~ {
    (p, b) = Addr::alloc(1);
    let pH: Addr<Header> = p;
    let bH: Block<Header> = b;
    let pPair: Addr<(Int, Int)> = Addr::cast(pH);
    let bPair: Block<(Int, Int)> = Block::cast(bH);
    affirm whole(bPair);
    bPair = Addr::write(pPair, 0, (111, 222), bPair);
    v = Addr::get(pPair, 0, bPair);
    bPair = Addr::dropValue(pPair, 0, bPair);
    let pBack: Addr<Header> = Addr::cast(pPair);
    let bBack: Block<Header> = Block::cast(bPair);
    affirm whole(bBack);
    bBack = Addr::write(pBack, 0, Header { first: 9, length: 777, last: 5 }, bBack);
    h = Addr::get(pBack, 0, bBack);
    bBack = Addr::dropValue(pBack, 0, bBack);
    d = Addr::free(pBack, bBack);
    return v.0 +% v.1 +% toInt(h.first) +% h.length +% toInt(h.last);
};

fn castCHeaderToTri() -> Int ~ {
    (p, b) = Addr::alloc(1);
    let pC: Addr<CHeader> = p;
    let bC: Block<CHeader> = b;
    let pT: Addr<Tri> = Addr::cast(pC);
    let bT: Block<Tri> = Block::cast(bC);
    affirm whole(bT);
    bT = Addr::write(pT, 0, Tri { a: 10, b: 20, c: 30 }, bT);
    t = Addr::get(pT, 0, bT);
    bT = Addr::dropValue(pT, 0, bT);
    d = Addr::free(pT, bT);
    return t.a +% t.b +% t.c;
};

return castHeaderToPair() +% castCHeaderToTri();
'''

CAST_REFUSE_HEADER_TO_TRI_SRC = r'''
struct Header { first: Byte, length: Int, last: Byte };
struct Tri { a: Int, b: Int, c: Int };
(p, b) = Addr::alloc(1);
let pH: Addr<Header> = p;
let bH: Block<Header> = b;
let pT: Addr<Tri> = Addr::cast(pH);
let bT: Block<Tri> = Block::cast(bH);
affirm whole(bT);
d = Addr::free(pT, bT);
return 0;
'''

CAST_REFUSE_CHEADER_TO_HEADER_SRC = r'''
struct Header { first: Byte, length: Int, last: Byte };
@repr(C)
struct CHeader { first: Byte, length: Int, last: Byte };
(p, b) = Addr::alloc(1);
let pC: Addr<CHeader> = p;
let bC: Block<CHeader> = b;
let pH: Addr<Header> = Addr::cast(pC);
let bH: Block<Header> = Block::cast(bC);
affirm whole(bH);
d = Addr::free(pH, bH);
return 0;
'''

STATIC_IR_SRC = r'''
struct Header { first: Byte, length: Int, last: Byte };
@repr(C)
struct CHeader { first: Byte, length: Int, last: Byte };
struct PtrAfterInt { n: Int, p: Addr<Byte> };
struct PtrBeforeInt { p: Addr<Byte>, n: Int };

fn bounceA(x: PtrAfterInt) -> PtrAfterInt ~ { return x; };
fn bounceB(x: PtrBeforeInt) -> PtrBeforeInt ~ { return x; };

h = intrinsic::staticRef(Header { first: 11, length: 2222, last: 33 });
c = intrinsic::staticRef(CHeader { first: 44, length: 5555, last: 66 });
a = bounceA(PtrAfterInt { n: 7, p: Addr::null() });
b = bounceB(PtrBeforeInt { p: Addr::null(), n: 8 });
return toInt((*h).first) +% (*h).length +% toInt((*h).last) +% toInt((*c).first) +% (*c).length +% toInt((*c).last) +% a.n +% b.n;
'''

PRINT_ORDER_SRC = r'''
struct Header { pub first: Byte, pub length: Int, pub last: Byte };
enum ReordEnum { A { a: Byte, b: Int, c: Byte }, B };
struct PrintAll { pub h: Header, pub t: (Byte, Int, Byte), pub e: ReordEnum };

return PrintAll {
    h: Header { first: 1, length: 200, last: 3 },
    t: (toByte(4), 500, toByte(6)),
    e: ReordEnum::A { a: 7, b: 800, c: 9 },
};
'''

FULL_RUNTIME_SRC = r'''
struct Empty { };
impl Clone for Empty { };
impl Copy for Empty { };

struct Header { pub first: Byte, pub length: Int, pub last: Byte };
impl Clone for Header { };
impl Copy for Header { };
impl Eq for Header { };

@repr(C)
struct CHeader { pub first: Byte, pub length: Int, pub last: Byte };
impl Clone for CHeader { };
impl Copy for CHeader { };

struct Wrap<T> { pub lead: Byte, pub inner: T, pub trail: Byte };
impl<T: Clone> Clone for Wrap<T> { };
impl Copy for Wrap<Header> { };

struct MixedI128 {
    pub a: Byte,
    pub big: I128,
    pub u: U16,
    pub mid: Int,
    pub flag: Bool,
    pub small: I32,
    pub z: Empty,
    pub tail: Byte,
};
impl Clone for MixedI128 { };
impl Copy for MixedI128 { };

struct NestedStatic {
    pub tag: Byte,
    pub hdr: Header,
    pub chdr: CHeader,
    pub z: Empty,
    pub end: Byte,
};

enum Wide { A { flag: Byte, n: Int }, B };
impl Clone for Wide { };

enum ReordEnum { A { a: Byte, b: Int, c: Byte }, B };
impl Clone for ReordEnum { };

enum WideI128Enum { A { a: Byte, x: I128, b: Byte }, B };

struct DropWide { pub id: Int, pub pad: Int };
impl Drop for DropWide {
    fn drop(self: Self) -> Int ~ {
        code = 65 +% self.id;
        if code >= 0 && code < 256 { d = writeByte(toByte(code)); };
        return 0;
    };
};

struct DropNarrow { pub id: Byte };
impl Drop for DropNarrow {
    fn drop(self: Self) -> Int ~ {
        code = 97 +% toInt(self.id);
        if code >= 0 && code < 256 { d = writeByte(toByte(code)); };
        return 0;
    };
};

// Memory order puts DropNarrow (align 1) before DropWide (align 8),
// but drop order MUST follow declaration order: w0 (A), n1 (b), w2 (C), n3 (d).
struct DropHolder {
    pub w0: DropWide,
    pub n1: DropNarrow,
    pub w2: DropWide,
    pub n3: DropNarrow,
};

struct OwnedReord {
    pub tag: Byte,
    pub xs: List<Int>,
    pub flag: Bool,
    pub ys: List<Int>,
    pub end: Byte,
};
impl Clone for OwnedReord { };

struct RegPtr1 { pub flag: Byte, pub p: Addr<Byte>, pub n: Int };
impl Clone for RegPtr1 { };
impl Copy for RegPtr1 { };

struct RegPtr2 { pub n: Int, pub p: Addr<Byte> };
impl Clone for RegPtr2 { };
impl Copy for RegPtr2 { };

struct RegPtr3 { pub p: Addr<Byte>, pub flag: Byte, pub n: Int };
impl Clone for RegPtr3 { };
impl Copy for RegPtr3 { };

struct RegPtrZst { pub z: Empty, pub p: Addr<Byte>, pub n: Int };
impl Clone for RegPtrZst { };
impl Copy for RegPtrZst { };

fn passReg1(v: RegPtr1) -> RegPtr1 [{ }] [{ affirm return.p = v.p; }] ~ { return RegPtr1 { flag: v.flag, p: v.p, n: v.n +% 1 }; };
fn passReg2(v: RegPtr2) -> RegPtr2 [{ }] [{ affirm return.p = v.p; }] ~ { return RegPtr2 { n: v.n +% 2, p: v.p }; };
fn passReg3(v: RegPtr3) -> RegPtr3 [{ }] [{ affirm return.p = v.p; }] ~ { return RegPtr3 { p: v.p, flag: v.flag, n: v.n +% 3 }; };
fn passRegZ(v: RegPtrZst) -> RegPtrZst [{ }] [{ affirm return.p = v.p; }] ~ { return RegPtrZst { z: v.z, p: v.p, n: v.n +% 4 }; };

fn checkHeaderAddrStride() -> Int ~ {
    (qH, bH) = Addr::alloc(4);
    bH = Addr::write(qH, 0, Header { first: 10, length: 1000, last: 11 }, bH);
    affirm whole(bH);
    bH = Addr::write(qH, 3, Header { first: 40, length: 4000, last: 41 }, bH);
    affirm whole(bH);
    dH = Addr::toInt(Addr::offset(qH, 3)) -% Addr::toInt(qH);
    h3 = Addr::get(qH, 3, bH);
    bH = Addr::dropValue(qH, 0, bH);
    affirm whole(bH);
    bH = Addr::dropValue(qH, 3, bH);
    affirm whole(bH);
    df1 = Addr::free(qH, bH);
    if dH != 48 || toInt(h3.first) != 40 || h3.length != 4000 || toInt(h3.last) != 41 { return 12; };
    return 0;
};

fn checkWrapAddrStride() -> Int ~ {
    (qW, bW) = Addr::alloc(3);
    bW = Addr::write(qW, 2, Wrap { lead: 9, inner: Header { first: 2, length: 500, last: 3 }, trail: 8 }, bW);
    affirm whole(bW);
    dW = Addr::toInt(Addr::offset(qW, 2)) -% Addr::toInt(qW);
    w2 = Addr::get(qW, 2, bW);
    bW = Addr::dropValue(qW, 2, bW);
    affirm whole(bW);
    df2 = Addr::free(qW, bW);
    if dW != 48 || toInt(w2.lead) != 9 || w2.inner.length != 500 || toInt(w2.trail) != 8 { return 13; };
    return 0;
};

fn checkSizesAndStrides() -> Int ~ {
    let pH: Addr<Header> = Addr::null();
    let pT: Addr<(Byte, Int, Byte)> = Addr::null();
    let pC: Addr<CHeader> = Addr::null();
    let pW: Addr<Wrap<Header>> = Addr::null();
    let pM: Addr<MixedI128> = Addr::null();
    let pE1: Addr<Wide> = Addr::null();
    let pE2: Addr<ReordEnum> = Addr::null();
    let pE3: Addr<WideI128Enum> = Addr::null();
    if intrinsic::slotSize(pH) != 16 || intrinsic::slotAlign(pH) != 8 { return 1; };
    if intrinsic::slotSize(pT) != 16 || intrinsic::slotAlign(pT) != 8 { return 2; };
    if intrinsic::slotSize(pC) != 24 || intrinsic::slotAlign(pC) != 8 { return 3; };
    if intrinsic::slotSize(pW) != 24 || intrinsic::slotAlign(pW) != 8 { return 4; };
    if intrinsic::slotSize(pM) != 48 || intrinsic::slotAlign(pM) != 16 { return 5; };
    if intrinsic::slotSize(pE1) != 24 || intrinsic::slotAlign(pE1) != 8 { return 6; };
    if intrinsic::slotSize(pE2) != 24 || intrinsic::slotAlign(pE2) != 8 { return 7; };
    if intrinsic::slotSize(pE3) != 48 || intrinsic::slotAlign(pE3) != 16 { return 8; };

    // Array<Header, 4> and List<Header> strides
    let arr: Array<Header, 4> = Array::fromList([
        Header { first: 1, length: 100, last: 2 },
        Header { first: 3, length: 200, last: 4 },
        Header { first: 5, length: 300, last: 6 },
        Header { first: 7, length: 400, last: 8 },
    ]);
    let pArr: Addr<Array<Header, 4>> = Addr::null();
    if intrinsic::slotSize(pArr) != 64 { return 9; };
    sumArr = 0;
    for i in 0..4 {
        h = get(arr, i);
        sumArr = sumArr +% toInt(h.first) +% h.length +% toInt(h.last);
    };
    if sumArr != 1036 { return 10; };

    let xs: List<Header> = [];
    for i in 0..4 { xs.push(get(arr, i)); };
    sumList = 0;
    for i in 0..size(&xs) {
        h = get(&xs, i);
        sumList = sumList +% toInt(h.first) +% h.length +% toInt(h.last);
    };
    if sumList != 1036 { return 11; };

    rcH = checkHeaderAddrStride();
    if rcH != 0 { return rcH; };
    return checkWrapAddrStride();
};

fn checkStaticRecords() -> Int ~ {
    sh = intrinsic::staticRef(Header { first: 17, length: 9876543210, last: 29 });
    if toInt((*sh).first) != 17 || (*sh).length != 9876543210 || toInt((*sh).last) != 29 { return 20; };

    sc = intrinsic::staticRef(CHeader { first: 31, length: -123456789, last: 47 });
    if toInt((*sc).first) != 31 || (*sc).length != -123456789 || toInt((*sc).last) != 47 { return 21; };

    sm = intrinsic::staticRef(MixedI128 {
        a: 3,
        big: 1000000000000i128,
        u: 60000u16,
        mid: -777777,
        flag: true,
        small: -12345i32,
        z: Empty { },
        tail: 99,
    });
    if toInt((*sm).a) != 3 || (*sm).big != 1000000000000i128 || (*sm).u != 60000u16
        || (*sm).mid != -777777 || !(*sm).flag || (*sm).small != -12345i32 || toInt((*sm).tail) != 99 {
        return 22;
    };

    sn = intrinsic::staticRef(NestedStatic {
        tag: 5,
        hdr: Header { first: 6, length: 700, last: 8 },
        chdr: CHeader { first: 9, length: 1000, last: 11 },
        z: Empty { },
        end: 12,
    });
    if toInt((*sn).tag) != 5 || toInt((*sn).hdr.first) != 6 || (*sn).hdr.length != 700 || toInt((*sn).hdr.last) != 8
        || toInt((*sn).chdr.first) != 9 || (*sn).chdr.length != 1000 || toInt((*sn).chdr.last) != 11 || toInt((*sn).end) != 12 {
        return 23;
    };

    se = intrinsic::staticRef(ReordEnum::A { a: 7, b: 8888, c: 9 });
    match *se {
        ReordEnum::A { a, b, c } => {
            if toInt(a) != 7 || b != 8888 || toInt(c) != 9 { return 24; };
        },
        ReordEnum::B => { return 25; },
    };
    return 0;
};

fn applyClosure(f: &Closure<fn(Int) -> Int>, x: Int) -> Int ~ { return f(x); };

fn checkRegPtrInner(bp: Addr<Byte>, ghost bb: &Block<Byte>) -> Int
    [{ affirm base(*bb) = bp; affirm cap(*bb) = 2; affirm frac(*bb) > 0; affirm filled(*bb, 0) = true; affirm filled(*bb, 1) = true; }]
    [{ }]
~ {
    r1 = passReg1(RegPtr1 { flag: 3, p: bp, n: 10 });
    r2 = passReg2(RegPtr2 { n: 20, p: bp });
    r3 = passReg3(RegPtr3 { p: bp, flag: 5, n: 30 });
    rz = passRegZ(RegPtrZst { z: Empty { }, p: bp, n: 40 });
    v0 = Addr::get(r1.p, 0, *bb);
    v1 = Addr::get(r2.p, 1, *bb);
    v2 = Addr::get(r3.p, 0, *bb);
    v3 = Addr::get(rz.p, 1, *bb);
    if toInt(r1.flag) != 3 || r1.n != 11 || r2.n != 22 || toInt(r3.flag) != 5 || r3.n != 33 || rz.n != 44 { return 35; };
    if toInt(v0) != 77 || toInt(v1) != 88 || toInt(v2) != 77 || toInt(v3) != 88 { return 36; };
    return 0;
};

fn checkRegPtr() -> Int ~ {
    // Pointer-bearing register aggregates
    (bp, bb) = Addr::alloc(2);
    bb = Addr::write(bp, 0, toByte(77), bb);
    affirm whole(bb);
    bb = Addr::write(bp, 1, toByte(88), bb);
    affirm whole(bb);
    rc = checkRegPtrInner(bp, &bb);
    bb = Addr::dropValue(bp, 0, bb);
    affirm whole(bb);
    bb = Addr::dropValue(bp, 1, bb);
    affirm whole(bb);
    df = Addr::free(bp, bb);
    return rc;
};

fn checkPartialMoveMutCloneClosureThreadAndRegPtr() -> Int ~ {
    // Partial moves, &mut updates, Clone on reordered struct and tuple
    o = OwnedReord { tag: 4, xs: [10, 20], flag: true, ys: [30, 40, 50], end: 9 };
    oCopy = clone(o);
    o.tag = 5;
    o.xs.push(25);
    o.end = 11;
    takenXs = o.xs;
    takenYs = o.ys;
    if toInt(o.tag) != 5 || !o.flag || toInt(o.end) != 11 || size(&takenXs) != 3 || size(&takenYs) != 3 { return 30; };
    if toInt(oCopy.tag) != 4 || size(&oCopy.xs) != 2 || size(&oCopy.ys) != 3 || toInt(oCopy.end) != 9 { return 31; };

    t = (toByte(3), [1, 2], toByte(7));
    tCopy = clone(t);
    t.0 = toByte(4);
    t.1.push(3);
    t.2 = toByte(8);
    if toInt(t.0) != 4 || size(&t.1) != 3 || toInt(t.2) != 8 || toInt(tCopy.0) != 3 || size(&tCopy.1) != 2 || toInt(tCopy.2) != 7 {
        return 32;
    };

    // Closures capturing reordered struct and tuple
    capH = Header { first: 12, length: 340, last: 56 };
    capT = (toByte(1), 200, toByte(3));
    let f: Closure<fn(Int) -> Int> = move fn(&self, k: Int) -> Int =>
        toInt(capH.first) +% capH.length +% toInt(capH.last) +% toInt(capT.0) +% capT.1 +% toInt(capT.2) +% k;
    if applyClosure(&f, 10) != 622 { return 33; };

    // Threads sending and returning reordered struct + tuple
    thH = Header { first: 2, length: 900, last: 5 };
    thT = (toByte(6), 100, toByte(7));
    jh = Thread::spawn(move fn() -> (Byte, Header, Byte) => (thT.0, Header { first: thH.first, length: thH.length +% thT.1, last: thH.last }, thT.2));
    res = jh.join();
    if toInt(res.0) != 6 || toInt(res.1.first) != 2 || res.1.length != 1000 || toInt(res.1.last) != 5 || toInt(res.2) != 7 {
        return 34;
    };

    return checkRegPtr();
};

fn checkDropOrder() -> Int ~ {
    "DROP:".print();
    if true {
        dh = DropHolder {
            w0: DropWide { id: 0, pad: 10 },
            n1: DropNarrow { id: 1 },
            w2: DropWide { id: 2, pad: 20 },
            n3: DropNarrow { id: 3 },
        };
    };
    "\n".print();
    return 0;
};

r1 = checkSizesAndStrides();
if r1 != 0 { return r1; };
r2 = checkStaticRecords();
if r2 != 0 { return r2; };
r3 = checkPartialMoveMutCloneClosureThreadAndRegPtr();
if r3 != 0 { return r3; };
return checkDropOrder();
'''


def run_cmd(cmd, **kwargs):
    return subprocess.run(cmd, capture_output=True, text=True, **kwargs)


def main():
    if len(sys.argv) < 2:
        print("usage: layout_reorder_step5.py <tersus-binary>", file=sys.stderr)
        return 2
    tersus = str(Path(sys.argv[1]).resolve())
    with tempfile.TemporaryDirectory(prefix="tersus-layout-step5-") as td:
        root = Path(td)

        # 1. Block::cast acceptance with --freestanding-checked
        f_acc = root / "cast_accept.tersus"
        f_acc.write_text(CAST_ACCEPT_SRC)
        r = run_cmd([tersus, "--freestanding-checked", "run", str(f_acc)])
        assert r.returncode == 0 and r.stdout.strip() == "1184", (r.returncode, r.stdout, r.stderr)

        # 2. Block::cast refusals with --freestanding-checked
        f_ref1 = root / "cast_refuse_h_tri.tersus"
        f_ref1.write_text(CAST_REFUSE_HEADER_TO_TRI_SRC)
        r = run_cmd([tersus, "--freestanding-checked", "check", str(f_ref1)])
        assert r.returncode != 0 and "(16,8) and (24,8)" in (r.stderr + r.stdout), (r.returncode, r.stdout, r.stderr)

        f_ref2 = root / "cast_refuse_c_h.tersus"
        f_ref2.write_text(CAST_REFUSE_CHEADER_TO_HEADER_SRC)
        r = run_cmd([tersus, "--freestanding-checked", "check", str(f_ref2)])
        assert r.returncode != 0 and "(24,8) and (16,8)" in (r.stderr + r.stdout), (r.returncode, r.stdout, r.stderr)

        # 3. Declaration-order printing of reordered struct, tuple, and enum
        f_pr = root / "print_order.tersus"
        f_pr.write_text(PRINT_ORDER_SRC)
        want_pr = "PrintAll { h: Header { first: 1, length: 200, last: 3 }, t: (4, 500, 6), e: ReordEnum::A { a: 7, b: 800, c: 9 } }\n"
        for extra in ([], ["--freestanding-checked"]):
            r = run_cmd([tersus, *extra, "run", str(f_pr)])
            assert r.returncode == 0 and r.stdout == want_pr, (extra, r.returncode, r.stdout, r.stderr)

        # 4. Full runtime suite under both fast and --freestanding-checked
        f_rt = root / "full_runtime.tersus"
        f_rt.write_text(FULL_RUNTIME_SRC)
        expected_out = "DROP:AbCd\n0\n"
        for extra in ([], ["--freestanding-checked"]):
            r = run_cmd([tersus, *extra, "run", str(f_rt)])
            assert r.returncode == 0 and r.stdout == expected_out, (extra, r.returncode, r.stdout, r.stderr)

        # 5. LLVM IR verification of static records and pointer-bearing register aggregates
        f_ir = root / "static_ir.tersus"
        f_ir.write_text(STATIC_IR_SRC)
        r = run_cmd([tersus, "llvm", str(f_ir)])
        assert r.returncode == 0, (r.returncode, r.stderr)
        ir = r.stdout
        assert "<{ i8, i8, [6 x i8], i64 }> <{ i8 11, i8 33, [6 x i8] zeroinitializer, i64 2222 }>" in ir, "missing reordered 16-byte Header static record"
        assert "<{ i8, [7 x i8], i64, i8, [7 x i8] }> <{ i8 44, [7 x i8] zeroinitializer, i64 5555, i8 66, [7 x i8] zeroinitializer }>" in ir, "missing @repr(C) 24-byte CHeader static record"
        assert "{ i64, ptr }" in ir and "{ ptr, i64 }" in ir, "missing pointer-bearing register aggregate types"

    print("LAYOUT_REORDER_STEP5_OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
