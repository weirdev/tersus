#!/usr/bin/env python3
"""Verify Step 6 (Rule 2 narrow enum tags and separate per-variant packing):
1. Sizes & alignments under -O0, -O2, and --freestanding-checked -O2:
   Option<Byte> (2, 1), Wide (16, 8), RevWide (16, 8), Small3 (1, 1), Single (1, 1),
   Option<Int> (16, 8), Option<Addr<Int>> (16, 8), arrays/lists/structs holding narrow enums.
2. Neighboring 1-byte and 2-byte enums in Array<Small3, 16>, Array<Option<Byte>, 16>,
   List<Option<Byte>>, List<Small3>, structs, and tuples never overwrite each other across
   varied write orders and &mut mutations (normal + --freestanding-checked + -O2).
3. Block::cast under --freestanding-checked:
   - U16 (2,2) -> Option<Byte> (2,1), Option<Byte> (2,1) <-> Array<Byte, 2> (2,1),
     Small3 (1,1) <-> Byte (1,1), Wide (16,8) <-> (Int, Int) (16,8) accepted.
   - Option<Byte> (2,1) -> Int (8,8), Option<Byte> (2,1) -> U16 (2,2) (stricter align),
     Small3 (1,1) -> I32 (4,4) refused.
4. Generated 256-variant (1-byte i8 tag: 0, 127, 128, 255) and 260-variant (2-byte i16 tag:
   0, 127, 128, 255, 256, 259) enums exercising MakeData, IsVariant, 3+-arm switch,
   staticRef, custom Drop, print, and IR inspection confirming i8/i16 tag ops with zero
   zext/sext widening.
5. Static records, custom impl Drop, printing, closures, threads, and by-value pass/return
   of narrow enums and small structs containing narrow enums.
"""

import re
import subprocess
import sys
import tempfile
from pathlib import Path

CAST_ACCEPT_SRC = r'''
enum Small3 { A, B, C };
impl Clone for Small3 { };
impl Copy for Small3 { };

enum Wide { A { flag: Byte, n: Int }, B };
impl Clone for Wide { };
impl Copy for Wide { };

fn castU16ToOptByte() -> Int ~ {
    (p, b) = Addr::alloc(2);
    let pU: Addr<U16> = p;
    let bU: Block<U16> = b;
    let pO: Addr<Option<Byte>> = Addr::cast(pU);
    let bO: Block<Option<Byte>> = Block::cast(bU);
    affirm whole(bO);
    bO = Addr::write(pO, 0, Option::Some { value: toByte(42) }, bO);
    bO = Addr::write(pO, 1, Option::None, bO);
    v0 = Addr::get(pO, 0, bO);
    v1 = Addr::get(pO, 1, bO);
    bO = Addr::dropValue(pO, 0, bO);
    bO = Addr::dropValue(pO, 1, bO);
    d = Addr::free(pO, bO);
    ok0 = match v0 { Option::Some { value } => toInt(value), Option::None => -1 };
    ok1 = match v1 { Option::Some { value: _ } => -1, Option::None => 100 };
    return ok0 +% ok1;
};

fn castOptByteArr2RoundTrip() -> Int ~ {
    (p, b) = Addr::alloc(1);
    let pO: Addr<Option<Byte>> = p;
    let bO: Block<Option<Byte>> = b;
    let pA: Addr<Array<Byte, 2>> = Addr::cast(pO);
    let bA: Block<Array<Byte, 2>> = Block::cast(bO);
    affirm whole(bA);
    let pBack: Addr<Option<Byte>> = Addr::cast(pA);
    let bBack: Block<Option<Byte>> = Block::cast(bA);
    affirm whole(bBack);
    bBack = Addr::write(pBack, 0, Option::Some { value: toByte(77) }, bBack);
    v = Addr::get(pBack, 0, bBack);
    bBack = Addr::dropValue(pBack, 0, bBack);
    d = Addr::free(pBack, bBack);
    return match v { Option::Some { value } => toInt(value), Option::None => -1 };
};

fn castSmall3ByteRoundTrip() -> Int ~ {
    (p, b) = Addr::alloc(2);
    let pS: Addr<Small3> = p;
    let bS: Block<Small3> = b;
    let pB: Addr<Byte> = Addr::cast(pS);
    let bB: Block<Byte> = Block::cast(bS);
    affirm whole(bB);
    let pBack: Addr<Small3> = Addr::cast(pB);
    let bBack: Block<Small3> = Block::cast(bB);
    affirm whole(bBack);
    bBack = Addr::write(pBack, 0, Small3::B, bBack);
    bBack = Addr::write(pBack, 1, Small3::C, bBack);
    s0 = Addr::get(pBack, 0, bBack);
    s1 = Addr::get(pBack, 1, bBack);
    bBack = Addr::dropValue(pBack, 0, bBack);
    bBack = Addr::dropValue(pBack, 1, bBack);
    d = Addr::free(pBack, bBack);
    r0 = match s0 { Small3::A => 1, Small3::B => 20, Small3::C => 300 };
    r1 = match s1 { Small3::A => 1, Small3::B => 20, Small3::C => 300 };
    return r0 +% r1;
};

fn castWideToPair() -> Int ~ {
    (p, b) = Addr::alloc(1);
    let pW: Addr<Wide> = p;
    let bW: Block<Wide> = b;
    let pP: Addr<(Int, Int)> = Addr::cast(pW);
    let bP: Block<(Int, Int)> = Block::cast(bW);
    affirm whole(bP);
    let pBack: Addr<Wide> = Addr::cast(pP);
    let bBack: Block<Wide> = Block::cast(bP);
    affirm whole(bBack);
    bBack = Addr::write(pBack, 0, Wide::A { flag: toByte(9), n: 500 }, bBack);
    w = Addr::get(pBack, 0, bBack);
    bBack = Addr::dropValue(pBack, 0, bBack);
    d = Addr::free(pBack, bBack);
    return match w { Wide::A { flag, n } => toInt(flag) +% n, Wide::B => -1 };
};

return castU16ToOptByte() +% castOptByteArr2RoundTrip() +% castSmall3ByteRoundTrip() +% castWideToPair();
'''

CAST_REFUSE_OPTBYTE_TO_INT_SRC = r'''
(p, b) = Addr::alloc(1);
let pO: Addr<Option<Byte>> = p;
let bO: Block<Option<Byte>> = b;
let pI: Addr<Int> = Addr::cast(pO);
let bI: Block<Int> = Block::cast(bO);
affirm whole(bI);
d = Addr::free(pI, bI);
return 0;
'''

CAST_REFUSE_OPTBYTE_TO_U16_SRC = r'''
(p, b) = Addr::alloc(1);
let pO: Addr<Option<Byte>> = p;
let bO: Block<Option<Byte>> = b;
let pU: Addr<U16> = Addr::cast(pO);
let bU: Block<U16> = Block::cast(bO);
affirm whole(bU);
d = Addr::free(pU, bU);
return 0;
'''

CAST_REFUSE_SMALL3_TO_I32_SRC = r'''
enum Small3 { A, B, C };
(p, b) = Addr::alloc(1);
let pS: Addr<Small3> = p;
let bS: Block<Small3> = b;
let pI: Addr<I32> = Addr::cast(pS);
let bI: Block<I32> = Block::cast(bS);
affirm whole(bI);
d = Addr::free(pI, bI);
return 0;
'''

CORE_RUNTIME_SRC = r'''
struct Zst { };
impl Clone for Zst { };
impl Copy for Zst { };

enum Small3 { A, B, C };
impl Clone for Small3 { };
impl Copy for Small3 { };
impl Eq for Small3 { };

enum Single { Only };

enum Wide { A { flag: Byte, n: Int }, B };
impl Clone for Wide { };
impl Copy for Wide { };
impl Eq for Wide { };

enum RevWide { A { n: Int, flag: Byte }, B };
impl Clone for RevWide { };
impl Copy for RevWide { };
impl Eq for RevWide { };

enum ZstVar { Empty { z: Zst }, Payload { b: Byte } };
impl Clone for ZstVar { };
impl Copy for ZstVar { };

struct Adj {
    pub a: Small3,
    pub b: Option<Byte>,
    pub c: Small3,
    pub d: Option<Byte>,
};
impl Clone for Adj { };
impl Copy for Adj { };

struct SmallWrap { pub e: Option<Byte>, pub n: Int };
impl Clone for SmallWrap { };
impl Copy for SmallWrap { };

struct PtrWrap { pub e: Option<Byte>, pub p: Addr<Byte> };
impl Clone for PtrWrap { };
impl Copy for PtrWrap { };

enum DropSmall { D0, D1, D2 };
impl Drop for DropSmall {
    fn drop(self: Self) -> Int ~ {
        code = match self { DropSmall::D0 => 65, DropSmall::D1 => 66, DropSmall::D2 => 67 };
        d = writeByte(toByte(code));
        return 0;
    };
};

struct DropByte { pub id: Byte };
impl Drop for DropByte {
    fn drop(self: Self) -> Int ~ {
        code = 97 +% toInt(self.id);
        if code >= 0 && code < 256 { d = writeByte(toByte(code)); };
        return 0;
    };
};

struct DropInt { pub id: Int };
impl Drop for DropInt {
    fn drop(self: Self) -> Int ~ {
        code = 65 +% self.id;
        if code >= 0 && code < 256 { d = writeByte(toByte(code)); };
        return 0;
    };
};

enum DropRev {
    Pair { big: DropInt, small: DropByte },
    Empty
};

fn small3Code(s: Small3) -> Int [{}] [{}] {
    return match s { Small3::A => 1, Small3::B => 2, Small3::C => 3 };
};

fn optByteCode(o: Option<Byte>) -> Int [{}] [{}] {
    return match o { Option::None => -1, Option::Some { value } => toInt(value) };
};

fn bounceSmall3(s: Small3) -> Small3 [{}] [{}] {
    return match s { Small3::A => Small3::B, Small3::B => Small3::C, Small3::C => Small3::A };
};

fn bounceOptByte(o: Option<Byte>) -> Option<Byte> [{}] [{}] {
    match o {
        Option::None => { return Option::Some { value: toByte(255) }; },
        Option::Some { value } => {
            v = (toInt(value) +% 1) % 256;
            if v < 0 { v = 0; };
            return Option::Some { value: toByte(v) };
        },
    };
};

fn bounceWide(w: Wide) -> Wide ~ {
    return match w {
        Wide::A { flag, n } => Wide::A { flag: flag, n: n +% 10 },
        Wide::B => Wide::B,
    };
};

fn bounceSmallWrap(w: SmallWrap) -> SmallWrap ~ {
    return SmallWrap { e: bounceOptByte(w.e), n: w.n +% 1 };
};

fn bouncePtrWrap(w: PtrWrap) -> PtrWrap [{ }] [{ affirm return.p = w.p; }] ~ {
    return PtrWrap { e: bounceOptByte(w.e), p: w.p };
};

fn mutateAdj(x: &mut Adj, slot: Int) -> Int writes(x) ~ {
    if slot = 0 { (*x).a = Small3::C; }
    else if slot = 1 { (*x).b = Option::Some { value: toByte(200) }; }
    else if slot = 2 { (*x).c = Small3::A; }
    else { (*x).d = Option::None; };
    return 0;
};

fn mutateSmall3Slot(s: &mut Small3, v: Small3) -> Int writes(s) ~ {
    *s = v;
    return 0;
};

fn mutateOptSlot(o: &mut Option<Byte>, v: Option<Byte>) -> Int writes(o) ~ {
    *o = v;
    return 0;
};

fn checkSizes() -> Int ~ {
    let pOb: Addr<Option<Byte>> = Addr::null();
    let pW: Addr<Wide> = Addr::null();
    let pRw: Addr<RevWide> = Addr::null();
    let pS3: Addr<Small3> = Addr::null();
    let pSg: Addr<Single> = Addr::null();
    let pOi: Addr<Option<Int>> = Addr::null();
    let pOa: Addr<Option<Addr<Int>>> = Addr::null();
    let pA1: Addr<Array<Small3, 16>> = Addr::null();
    let pA2: Addr<Array<Option<Byte>, 16>> = Addr::null();
    let pAdj: Addr<Adj> = Addr::null();
    let pZv: Addr<ZstVar> = Addr::null();
    let pSw: Addr<SmallWrap> = Addr::null();
    let pPw: Addr<PtrWrap> = Addr::null();
    if intrinsic::slotSize(pOb) != 2 || intrinsic::slotAlign(pOb) != 1 { return 1; };
    if intrinsic::slotSize(pW) != 16 || intrinsic::slotAlign(pW) != 8 { return 2; };
    if intrinsic::slotSize(pRw) != 16 || intrinsic::slotAlign(pRw) != 8 { return 3; };
    if intrinsic::slotSize(pS3) != 1 || intrinsic::slotAlign(pS3) != 1 { return 4; };
    if intrinsic::slotSize(pSg) != 1 || intrinsic::slotAlign(pSg) != 1 { return 5; };
    if intrinsic::slotSize(pOi) != 16 || intrinsic::slotAlign(pOi) != 8 { return 6; };
    if intrinsic::slotSize(pOa) != 16 || intrinsic::slotAlign(pOa) != 8 { return 7; };
    if intrinsic::slotSize(pA1) != 16 || intrinsic::slotAlign(pA1) != 1 { return 8; };
    if intrinsic::slotSize(pA2) != 32 || intrinsic::slotAlign(pA2) != 1 { return 9; };
    if intrinsic::slotSize(pAdj) != 6 || intrinsic::slotAlign(pAdj) != 1 { return 10; };
    if intrinsic::slotSize(pZv) != 2 || intrinsic::slotAlign(pZv) != 1 { return 11; };
    if intrinsic::slotSize(pSw) != 16 || intrinsic::slotAlign(pSw) != 8 { return 12; };
    if intrinsic::slotSize(pPw) != 16 || intrinsic::slotAlign(pPw) != 8 { return 13; };
    return 0;
};

fn expectedSmall3(i: Int) -> Small3 [{}] [{}] {
    r = i % 3;
    if r = 0 { return Small3::A; };
    if r = 1 { return Small3::B; };
    return Small3::C;
};

fn expectedOptByte(i: Int) -> Option<Byte> [{}] [{}] {
    if (i % 3) = 0 { return Option::None; };
    v = (i *% 17 +% 5) % 256;
    if v < 0 { v = 0; };
    return Option::Some { value: toByte(v) };
};

fn checkNeighborIntegrity() -> Int ~ {
    // 1. Array<Small3, 16>: write in reverse, odd/even, then mutate individual slots via &mut.
    let a1: Array<Small3, 16> = array(16, Small3::A);
    i = 15;
    while i >= 0 [{ affirm i >= -1; affirm i < 16; }] shrinks i + 1 {
        dS1 = set(&mut a1, i, expectedSmall3(i));
        i = i - 1;
    };
    for j in 0..16 {
        if small3Code(get(a1, j)) != small3Code(expectedSmall3(j)) { return 20; };
    };
    // Mutate odd slots via &mut without disturbing even neighbors.
    for j in 0..16 {
        if (j % 2) = 1 {
            dM = mutateSmall3Slot(&mut get(a1, j), Small3::C);
        };
    };
    for j in 0..16 {
        want = if (j % 2) = 1 { Small3::C } else { expectedSmall3(j) };
        if small3Code(get(a1, j)) != small3Code(want) { return 21; };
    };

    // 2. Array<Option<Byte>, 16>: write in permuted order (step 5 mod 16), then mutate via &mut.
    let a2: Array<Option<Byte>, 16> = array(16, Option::None);
    for step in 0..16 {
        idx = (step * 5 + 3) % 16;
        dS2 = set(&mut a2, idx, expectedOptByte(idx));
    };
    for j in 0..16 {
        if optByteCode(get(a2, j)) != optByteCode(expectedOptByte(j)) { return 22; };
    };
    for j in 0..16 {
        if (j % 4) = 2 {
            dM2 = mutateOptSlot(&mut get(a2, j), Option::Some { value: toByte(250) });
        };
    };
    for j in 0..16 {
        want = if (j % 4) = 2 { 250 } else { optByteCode(expectedOptByte(j)) };
        if optByteCode(get(a2, j)) != want { return 23; };
    };

    // 3. List<Option<Byte>> and List<Small3> with push, set, &mut, clone.
    let lo: List<Option<Byte>> = [];
    let ls: List<Small3> = [];
    for j in 0..32 {
        lo.push(expectedOptByte(j));
        ls.push(expectedSmall3(j));
    };
    for j in 0..32 {
        if (j % 5) = 0 {
            lo.set(j, Option::Some { value: toByte(255) });
            ls.set(j, Small3::B);
        };
    };
    loCopy = clone(lo);
    lsCopy = clone(ls);
    for j in 0..32 {
        wO = if (j % 5) = 0 { 255 } else { optByteCode(expectedOptByte(j)) };
        wS = if (j % 5) = 0 { small3Code(Small3::B) } else { small3Code(expectedSmall3(j)) };
        if optByteCode(get(&lo, j)) != wO || optByteCode(get(&loCopy, j)) != wO { return 24; };
        if small3Code(get(&ls, j)) != wS || small3Code(get(&lsCopy, j)) != wS { return 25; };
    };

    // 4. Struct and tuple with adjacent narrow enums mutated in place via &mut.
    adj = Adj { a: Small3::A, b: Option::Some { value: toByte(11) }, c: Small3::B, d: Option::Some { value: toByte(22) } };
    d0 = mutateAdj(&mut adj, 1);
    if small3Code(adj.a) != 1 || optByteCode(adj.b) != 200 || small3Code(adj.c) != 2 || optByteCode(adj.d) != 22 { return 26; };
    d1 = mutateAdj(&mut adj, 0);
    if small3Code(adj.a) != 3 || optByteCode(adj.b) != 200 || small3Code(adj.c) != 2 || optByteCode(adj.d) != 22 { return 27; };
    d2 = mutateAdj(&mut adj, 3);
    if small3Code(adj.a) != 3 || optByteCode(adj.b) != 200 || small3Code(adj.c) != 2 || optByteCode(adj.d) != -1 { return 28; };
    d3 = mutateAdj(&mut adj, 2);
    if small3Code(adj.a) != 3 || optByteCode(adj.b) != 200 || small3Code(adj.c) != 1 || optByteCode(adj.d) != -1 { return 29; };

    tup = (Small3::B, Option::Some { value: toByte(129) }, Small3::C, Option::None);
    tup.1 = Option::Some { value: toByte(254) };
    tup.3 = Option::Some { value: toByte(1) };
    if small3Code(tup.0) != 2 || optByteCode(tup.1) != 254 || small3Code(tup.2) != 3 || optByteCode(tup.3) != 1 { return 30; };

    // 5. Addr::offset stride on 1-byte Small3 and 2-byte Option<Byte>.
    (pS, bS) = Addr::alloc(8);
    for j in 0..8 [{
        affirm base(bS) = pS;
        affirm cap(bS) = 8;
        affirm count(bS) = j;
        affirm whole(bS);
        affirm forall k in 0..j: filled(bS, k) = true;
        affirm forall k in j..8: filled(bS, k) = false;
    }] {
        bS = Addr::write(pS, j, expectedSmall3(j), bS);
    };
    strideS = Addr::toInt(Addr::offset(pS, 7)) -% Addr::toInt(pS);
    okS = true;
    for j in 0..8 [{
        affirm base(bS) = pS;
        affirm cap(bS) = 8;
        affirm count(bS) = 8 - j;
        affirm whole(bS);
        affirm forall k in 0..j: filled(bS, k) = false;
        affirm forall k in j..8: filled(bS, k) = true;
    }] {
        if small3Code(Addr::get(pS, j, bS)) != small3Code(expectedSmall3(j)) { okS = false; };
        bS = Addr::dropValue(pS, j, bS);
    };
    dfS = Addr::free(pS, bS);
    if strideS != 7 || !okS { return 31; };

    (pO, bO) = Addr::alloc(8);
    for j in 0..8 [{
        affirm base(bO) = pO;
        affirm cap(bO) = 8;
        affirm count(bO) = j;
        affirm whole(bO);
        affirm forall k in 0..j: filled(bO, k) = true;
        affirm forall k in j..8: filled(bO, k) = false;
    }] {
        bO = Addr::write(pO, j, expectedOptByte(j), bO);
    };
    strideO = Addr::toInt(Addr::offset(pO, 7)) -% Addr::toInt(pO);
    okO = true;
    for j in 0..8 [{
        affirm base(bO) = pO;
        affirm cap(bO) = 8;
        affirm count(bO) = 8 - j;
        affirm whole(bO);
        affirm forall k in 0..j: filled(bO, k) = false;
        affirm forall k in j..8: filled(bO, k) = true;
    }] {
        if optByteCode(Addr::get(pO, j, bO)) != optByteCode(expectedOptByte(j)) { okO = false; };
        bO = Addr::dropValue(pO, j, bO);
    };
    dfO = Addr::free(pO, bO);
    if strideO != 14 || !okO { return 32; };
    return 0;
};

fn checkStaticRecords() -> Int ~ {
    s0 = intrinsic::staticRef(Small3::C);
    s1 = intrinsic::staticRef(Single::Only);
    rNone = intrinsic::staticRef(Option<Byte>::None);
    s3 = intrinsic::staticRef(Option<Byte>::Some { value: 244 });
    s4 = intrinsic::staticRef(Wide::A { flag: 7, n: 9001 });
    s5 = intrinsic::staticRef(RevWide::A { n: -12345, flag: 251 });
    s6 = intrinsic::staticRef(ZstVar::Empty { z: Zst { } });
    s7 = intrinsic::staticRef(ZstVar::Payload { b: 88 });
    s8 = intrinsic::staticRef(Adj {
        a: Small3::B,
        b: Option<Byte>::Some { value: 13 },
        c: Small3::C,
        d: Option<Byte>::None,
    });
    if small3Code(*s0) != 3 { return 40; };
    okSg = match *s1 { Single::Only => true };
    if !okSg { return 41; };
    if optByteCode(*rNone) != -1 || optByteCode(*s3) != 244 { return 42; };
    okW = match *s4 { Wide::A { flag, n } => toInt(flag) = 7 && n = 9001, Wide::B => false };
    okRw = match *s5 { RevWide::A { n, flag } => n = -12345 && toInt(flag) = 251, RevWide::B => false };
    if !okW || !okRw { return 43; };
    okZ0 = match *s6 { ZstVar::Empty { z: _ } => true, ZstVar::Payload { b: _ } => false };
    okZ1 = match *s7 { ZstVar::Empty { z: _ } => false, ZstVar::Payload { b } => toInt(b) = 88 };
    if !okZ0 || !okZ1 { return 44; };
    if small3Code((*s8).a) != 2 || optByteCode((*s8).b) != 13 || small3Code((*s8).c) != 3 || optByteCode((*s8).d) != -1 { return 45; };
    return 0;
};

fn applyCl(f: &Closure<fn(Int) -> Int>, x: Int) -> Int ~ { return f(x); };

fn checkPtrWrapInner(bp: Addr<Byte>, ghost bb: &Block<Byte>) -> Int
    [{ affirm base(*bb) = bp; affirm cap(*bb) = 1; affirm frac(*bb) > 0; affirm filled(*bb, 0) = true; }]
    [{ }]
~ {
    r = bouncePtrWrap(PtrWrap { e: Option::Some { value: toByte(99) }, p: bp });
    v = Addr::get(r.p, 0, *bb);
    if optByteCode(r.e) != 100 || toInt(v) != 55 { return 55; };
    return 0;
};

fn checkCallsClosuresThreads() -> Int ~ {
    if small3Code(bounceSmall3(Small3::B)) != 3 { return 50; };
    if optByteCode(bounceOptByte(Option::None)) != 255 { return 51; };
    if optByteCode(bounceOptByte(Option::Some { value: toByte(254) })) != 255 { return 52; };
    w = bounceWide(Wide::A { flag: toByte(5), n: 90 });
    okW = match w { Wide::A { flag, n } => toInt(flag) = 5 && n = 100, Wide::B => false };
    if !okW { return 53; };
    sw = bounceSmallWrap(SmallWrap { e: Option::Some { value: toByte(41) }, n: 99 });
    if optByteCode(sw.e) != 42 || sw.n != 100 { return 54; };

    (bp, bb) = Addr::alloc(1);
    bb = Addr::write(bp, 0, toByte(55), bb);
    affirm whole(bb);
    rcP = checkPtrWrapInner(bp, &bb);
    bb = Addr::dropValue(bp, 0, bb);
    affirm whole(bb);
    df = Addr::free(bp, bb);
    if rcP != 0 { return rcP; };

    // Closures capturing narrow enums
    cS = Small3::C;
    cO = Option::Some { value: toByte(40) };
    cRw = RevWide::A { n: 600, flag: toByte(3) };
    let cl: Closure<fn(Int) -> Int> = move fn(&self, k: Int) -> Int =>
        small3Code(cS) +% optByteCode(cO) +% (match cRw { RevWide::A { n, flag } => n +% toInt(flag), RevWide::B => 0 }) +% k;
    if applyCl(&cl, 10) != 656 { return 56; };

    // Threads sending & returning narrow enums and structs containing them
    tS = Small3::B;
    tO = Option::Some { value: toByte(120) };
    jh = Thread::spawn(move fn() -> (Small3, Option<Byte>, Wide) => (
        bounceSmall3(tS),
        bounceOptByte(tO),
        Wide::A { flag: toByte(8), n: 400 }
    ));
    tr = jh.join();
    okTr = match tr.2 { Wide::A { flag, n } => toInt(flag) = 8 && n = 400, Wide::B => false };
    if small3Code(tr.0) != 3 || optByteCode(tr.1) != 121 || !okTr { return 57; };
    return 0;
};

fn checkDrops() -> Int ~ {
    "DROP:".print();
    if true {
        d0 = DropSmall::D0;
        d1 = DropSmall::D1;
        d2 = DropSmall::D2;
        dr = DropRev::Pair { big: DropInt { id: 3 }, small: DropByte { id: 4 } };
    };
    "\n".print();
    return 0;
};

r1 = checkSizes();
if r1 != 0 { return r1; };
r2 = checkNeighborIntegrity();
if r2 != 0 { return r2; };
r3 = checkStaticRecords();
if r3 != 0 { return r3; };
r4 = checkCallsClosuresThreads();
if r4 != 0 { return r4; };
return checkDrops();
'''

PRINT_NARROW_SRC = r'''
enum Small3 { A, B, C };
enum Single { Only };
enum RevWide { A { n: Int, flag: Byte }, B };
struct ShowAll {
    pub s: Small3,
    pub o0: Option<Byte>,
    pub o1: Option<Byte>,
    pub sg: Single,
    pub rw: RevWide,
};
return ShowAll {
    s: Small3::C,
    o0: Option::None,
    o1: Option::Some { value: toByte(255) },
    sg: Single::Only,
    rw: RevWide::A { n: 42, flag: toByte(9) },
};
'''


def gen_256_enum_src() -> str:
    variants = []
    for i in range(256):
        if i == 127:
            variants.append("    V127 { b: Byte }")
        elif i == 128:
            variants.append("    V128 { n: Int, b: Byte }")
        elif i == 255:
            variants.append("    V255 { b: Byte }")
        else:
            variants.append(f"    V{i}")
    unit_variants = [f"    U{i}" for i in range(256)]
    return (
        "enum E256 {\n"
        + ",\n".join(variants)
        + "\n};\n\n"
        "enum U256 {\n"
        + ",\n".join(unit_variants)
        + "\n};\n"
        "impl Drop for U256 {\n"
        "    fn drop(self: Self) -> Int ~ {\n"
        "        code = if self is U256::U255 { 90 } else if self is U256::U128 { 89 } else if self is U256::U127 { 88 } else { 87 };\n"
        "        d = writeByte(toByte(code));\n"
        "        return 0;\n"
        "    };\n"
        "};\n\n"
        "fn classify256(x: &E256) -> Int ~ {\n"
        "    return match *x {\n"
        "        E256::V0 => 1000,\n"
        "        E256::V127 { b } => 2000 +% toInt(b),\n"
        "        E256::V128 { n, b } => 3000 +% n +% toInt(b),\n"
        "        E256::V255 { b } => 4000 +% toInt(b),\n"
        "        _ => -1,\n"
        "    };\n"
        "};\n\n"
        "fn checkOne256(x: &E256) -> Int ~ {\n"
        "    if *x is E256::V255 { return 255; };\n"
        "    if *x is E256::V128 { return 128; };\n"
        "    return 0;\n"
        "};\n\n"
        "let pE: Addr<E256> = Addr::null();\n"
        "let pU: Addr<U256> = Addr::null();\n"
        "if intrinsic::slotSize(pE) != 16 || intrinsic::slotAlign(pE) != 8 { return E256::V0; };\n"
        "if intrinsic::slotSize(pU) != 1 || intrinsic::slotAlign(pU) != 1 { return E256::V0; };\n"
        "e0 = E256::V0;\n"
        "e127 = E256::V127 { b: toByte(7) };\n"
        "e128 = E256::V128 { n: 50, b: toByte(8) };\n"
        "e255 = E256::V255 { b: toByte(9) };\n"
        "s128 = intrinsic::staticRef(E256::V128 { n: 60, b: 4 });\n"
        "s255 = intrinsic::staticRef(E256::V255 { b: 11 });\n"
        "sum = classify256(&e0) +% classify256(&e127) +% classify256(&e128) +% classify256(&e255)\n"
        "    +% classify256(s128) +% classify256(s255) +% checkOne256(&e255) +% checkOne256(s128);\n"
        "if sum != 17532 { return E256::V0; };\n"
        "if true {\n"
        "    u0 = U256::U0;\n"
        "    u127 = U256::U127;\n"
        "    u128 = U256::U128;\n"
        "    u255 = U256::U255;\n"
        "};\n"
        "\"|\".print();\n"
        "return e255;\n"
    )


def gen_260_enum_src() -> str:
    variants = []
    for i in range(260):
        if i == 255:
            variants.append("    W255 { b: Byte }")
        elif i == 256:
            variants.append("    W256 { u: U16, b: Byte }")
        elif i == 259:
            variants.append("    W259 { n: Int, b: Byte }")
        else:
            variants.append(f"    W{i}")
    unit_variants = [f"    T{i}" for i in range(260)]
    return (
        "enum E260 {\n"
        + ",\n".join(variants)
        + "\n};\n\n"
        "enum U260 {\n"
        + ",\n".join(unit_variants)
        + "\n};\n"
        "impl Drop for U260 {\n"
        "    fn drop(self: Self) -> Int ~ {\n"
        "        code = if self is U260::T259 { 90 } else if self is U260::T256 { 89 } else if self is U260::T255 { 88 } else { 87 };\n"
        "        d = writeByte(toByte(code));\n"
        "        return 0;\n"
        "    };\n"
        "};\n\n"
        "fn classify260(x: &E260) -> Int ~ {\n"
        "    return match *x {\n"
        "        E260::W0 => 1000,\n"
        "        E260::W255 { b } => 2000 +% toInt(b),\n"
        "        E260::W256 { u, b } => 3000 +% u.toInt() +% toInt(b),\n"
        "        E260::W259 { n, b } => 4000 +% n +% toInt(b),\n"
        "        _ => -1,\n"
        "    };\n"
        "};\n\n"
        "fn checkOne260(x: &E260) -> Int ~ {\n"
        "    if *x is E260::W259 { return 259; };\n"
        "    if *x is E260::W256 { return 256; };\n"
        "    return 0;\n"
        "};\n\n"
        "let pE: Addr<E260> = Addr::null();\n"
        "let pU: Addr<U260> = Addr::null();\n"
        "if intrinsic::slotSize(pE) != 16 || intrinsic::slotAlign(pE) != 8 { return E260::W0; };\n"
        "if intrinsic::slotSize(pU) != 2 || intrinsic::slotAlign(pU) != 2 { return E260::W0; };\n"
        "e0 = E260::W0;\n"
        "e255 = E260::W255 { b: toByte(5) };\n"
        "e256 = E260::W256 { u: 300u16, b: toByte(6) };\n"
        "e259 = E260::W259 { n: 70, b: toByte(9) };\n"
        "s256 = intrinsic::staticRef(E260::W256 { u: 400u16, b: 2 });\n"
        "s259 = intrinsic::staticRef(E260::W259 { n: 80, b: 3 });\n"
        "sum = classify260(&e0) +% classify260(&e255) +% classify260(&e256) +% classify260(&e259)\n"
        "    +% classify260(s256) +% classify260(s259) +% checkOne260(&e259) +% checkOne260(s256);\n"
        "if sum != 18390 { return E260::W0; };\n"
        "if true {\n"
        "    u0 = U260::T0;\n"
        "    u255 = U260::T255;\n"
        "    u256 = U260::T256;\n"
        "    u259 = U260::T259;\n"
        "};\n"
        "\"|\".print();\n"
        "return e259;\n"
    )


def assert_no_tag_widening(ir: str, tag_ty: str, label: str) -> None:
    """Confirm no enum tag load (%tN or %tag) is widened via zext/sext."""
    tag_load_re = re.compile(rf"^\s*(%(?:t\d+|tag))\s*=\s*load\s+{tag_ty},\s*ptr\b")
    widen_re = re.compile(rf"\b(?:zext|sext)\s+{tag_ty}\s+(%(?:t\d+|tag))\s+to\b")
    loaded = set()
    for line in ir.splitlines():
        m = tag_load_re.match(line)
        if m:
            loaded.add(m.group(1))
        mw = widen_re.search(line)
        if mw and mw.group(1) in loaded:
            raise AssertionError(f"{label}: enum tag widened in IR line: {line}")


def run_cmd(cmd, **kwargs):
    return subprocess.run(cmd, capture_output=True, text=True, **kwargs)


def main():
    if len(sys.argv) < 2:
        print("usage: layout_narrow_tags_step6.py <tersus-binary>", file=sys.stderr)
        return 2
    tersus = str(Path(sys.argv[1]).resolve())
    with tempfile.TemporaryDirectory(prefix="tersus-layout-step6-") as td:
        root = Path(td)

        # 1. Core runtime suite under -O0, -O2, and --freestanding-checked -O2
        f_core = root / "core_runtime.tersus"
        f_core.write_text(CORE_RUNTIME_SRC)
        # Drop order: reverse local declaration order (dr before d2 before d1 before d0),
        # and inside DropRev::Pair fields drop in declaration order (big='D', small='e').
        want_core = "DROP:DeCBA\n0\n"
        for extra in (["-O0"], ["-O2"], ["--freestanding-checked", "-O2"]):
            r = run_cmd([tersus, *extra, "run", str(f_core)])
            assert r.returncode == 0 and r.stdout == want_core, (extra, r.returncode, r.stdout, r.stderr)

        # 2. Printing narrow enums (declaration order)
        f_pr = root / "print_narrow.tersus"
        f_pr.write_text(PRINT_NARROW_SRC)
        want_pr = "ShowAll { s: Small3::C, o0: std$core$types$Option::None, o1: std$core$types$Option::Some { value: 255 }, sg: Single::Only, rw: RevWide::A { n: 42, flag: 9 } }\n"
        for extra in (["-O0"], ["--freestanding-checked", "-O2"]):
            r = run_cmd([tersus, *extra, "run", str(f_pr)])
            assert r.returncode == 0 and r.stdout == want_pr, (extra, r.returncode, r.stdout, r.stderr)

        # 3. Block::cast acceptance & refusal under --freestanding-checked
        f_acc = root / "cast_accept.tersus"
        f_acc.write_text(CAST_ACCEPT_SRC)
        r = run_cmd([tersus, "--freestanding-checked", "-O2", "run", str(f_acc)])
        assert r.returncode == 0 and r.stdout.strip() == "1048", (r.returncode, r.stdout, r.stderr)

        for name, src, needle in (
            ("cast_refuse_ob_int.tersus", CAST_REFUSE_OPTBYTE_TO_INT_SRC, "(2,1) and (8,8)"),
            ("cast_refuse_ob_u16.tersus", CAST_REFUSE_OPTBYTE_TO_U16_SRC, "(2,1) and (2,2)"),
            ("cast_refuse_s3_i32.tersus", CAST_REFUSE_SMALL3_TO_I32_SRC, "(1,1) and (4,4)"),
        ):
            fp = root / name
            fp.write_text(src)
            r = run_cmd([tersus, "--freestanding-checked", "check", str(fp)])
            assert r.returncode != 0 and needle in (r.stderr + r.stdout), (name, r.returncode, r.stdout, r.stderr)

        # 4. 256-variant enum (1-byte i8 tag: 0, 127, 128, 255) — execute + IR check
        f_256 = root / "enum_256.tersus"
        f_256.write_text(gen_256_enum_src())
        want_256 = "ZYXW|E256::V255 { b: 9 }\n"
        for extra in (["-O0"], ["-O2"], ["--freestanding-checked", "-O2"]):
            r = run_cmd([tersus, *extra, "run", str(f_256)])
            assert r.returncode == 0 and r.stdout == want_256, ("256", extra, r.returncode, r.stdout, r.stderr)
        r_ir256 = run_cmd([tersus, "llvm", str(f_256)])
        assert r_ir256.returncode == 0, (r_ir256.returncode, r_ir256.stderr)
        ir256 = r_ir256.stdout
        assert "store i8 255, ptr" in ir256, "E256 missing store i8 255"
        assert "store i8 128, ptr" in ir256, "E256 missing store i8 128"
        assert "icmp eq i8 " in ir256 and ", 255" in ir256, "E256 missing icmp eq i8 ..., 255"
        assert "switch i8 " in ir256 and "i8 255, label" in ir256 and "i8 128, label" in ir256, "E256 missing switch i8 with 128/255"
        assert "<{ i8, i8, [14 x i8] }> <{ i8 255, i8 11, [14 x i8] zeroinitializer }>" in ir256, "E256 missing i8 255 static record"
        assert "<{ i8, i8, [6 x i8], i64 }> <{ i8 128, i8 4, [6 x i8] zeroinitializer, i64 60 }>" in ir256, "E256 missing i8 128 static record"
        assert_no_tag_widening(ir256, "i8", "E256")

        # 5. 260-variant enum (2-byte i16 tag: 0, 255, 256, 259) — execute + IR check
        f_260 = root / "enum_260.tersus"
        f_260.write_text(gen_260_enum_src())
        want_260 = "ZYXW|E260::W259 { n: 70, b: 9 }\n"
        for extra in (["-O0"], ["-O2"], ["--freestanding-checked", "-O2"]):
            r = run_cmd([tersus, *extra, "run", str(f_260)])
            assert r.returncode == 0 and r.stdout == want_260, ("260", extra, r.returncode, r.stdout, r.stderr)
        r_ir260 = run_cmd([tersus, "llvm", str(f_260)])
        assert r_ir260.returncode == 0, (r_ir260.returncode, r_ir260.stderr)
        ir260 = r_ir260.stdout
        assert "store i16 259, ptr" in ir260, "E260 missing store i16 259"
        assert "store i16 256, ptr" in ir260, "E260 missing store i16 256"
        assert "icmp eq i16 " in ir260 and ", 259" in ir260, "E260 missing icmp eq i16 ..., 259"
        assert "switch i16 " in ir260 and "i16 259, label" in ir260 and "i16 256, label" in ir260, "E260 missing switch i16 with 256/259"
        assert "<{ i16, i8, [5 x i8], i64 }> <{ i16 259, i8 3, [5 x i8] zeroinitializer, i64 80 }>" in ir260, "E260 missing i16 259 static record"
        assert "<{ i16, i8, [1 x i8], i16, [10 x i8] }> <{ i16 256, i8 2, [1 x i8] zeroinitializer, i16 400, [10 x i8] zeroinitializer }>" in ir260, "E260 missing i16 256 static record"
        assert_no_tag_widening(ir260, "i16", "E260")

    print("LAYOUT_NARROW_TAGS_STEP6_OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
