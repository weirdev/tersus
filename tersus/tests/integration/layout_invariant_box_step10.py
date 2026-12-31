#!/usr/bin/env python3
"""Verify Step 10 (Non-null pointer niches from top-level struct invariants, then Box):
1. Sizes & representations across normal (-O0), -O2, and --freestanding-checked (-O0 and -O2):
   - Option<Box<Int>> (8, 8), Option<Box<Empty>> (8, 8, ZST Box allocates 1 byte -> non-null),
     user-defined Handle (8, 8), generic MyHandle<Byte> (8, 8), reversed MaybeBox<Int> (8, 8),
     nested Option<(Int, Box<Int>)> (16, 8) and Option<(Box<Int>, Int)> (16, 8),
     Array<Option<Box<Int>>, 8> (64, 8), List<Option<Box<Int>>>.
   - Cross-package .ti round-trip for non-generic, unbounded generic, inline-bounded generic,
     and where-bounded generic structs carrying top-level `affirm raw != Addr::null();`.
   - Exclusions that MUST keep explicit tags:
     Option<Uninit<Box<Int>>> (16, 8), Option<Option<Box<Int>>> (16, 8),
     Option<Cell<Handle>>, Option<RefCell<Handle>>, Option<@sharedMutable Handle> (16, 8),
     Option<Addr<Int>> (16, 8), conditional invariant `flag => raw != Addr::null()` and
     `true => raw != Addr::null()` (16, 8).
   - Parser refuses user-written `@$nonNullField("raw")`.
2. LLVM IR checks:
   - Option<Box<Int>> and Option<Handle> pass/return as `{ ptr }` (with ptr provenance, not i64).
   - Option<(Int, Box<Int>)> passes/returns as `{ i64, ptr }`, Option<(Box<Int>, Int)> as `{ ptr, i64 }`.
   - Niche checks use `icmp eq/ne ptr ..., null` and 8-byte empty stores use `store ptr null`.
3. Validation & soundness checks:
   - Constructing `Handle { raw: Addr::null() }` -> refused by validator.
   - Direct field write `h.raw = Addr::null()` -> refused by validator.
   - Callee taking `&mut Handle` and setting `(*h).raw = Addr::null()` (leaving null or restoring) -> refused by validator.
   - Callee taking `&mut Addr<Int>` (`&mut h.raw`) leaving null -> refused by validator.
   - Callee taking `&mut Addr<Int>` (`&mut ((opt as Option::Some).value.raw)`) with postcondition
     `affirm *p != Addr::null();` that temporarily sets null and restores non-null -> accepted & runs safely.
   - `tersus assumptions` lists an `assume` that could forge a null `Handle`.
4. Runtime behavior:
   - Exact-once Drop on `Option<Box<DropTracker>>` (0 drops on None, 1 on Some, 1 on overwrite Some -> None),
     zero leaks / double-frees under `--freestanding-checked`.
   - Deref (`*b`), Box::unbox, Box::clone, List<Option<Box<Int>>>, Array<Option<Box<Int>>, 8>,
     Block::cast (`Option<Box<Int>>` <-> `Int` accepted, `<-> (Int, Int)` refused),
     staticRef of `Option<Handle>::None`, printing, closures, and threads.
"""

import re
import subprocess
import sys
import tempfile
from pathlib import Path

IR_PASSING_SRC = r'''
struct Handle { raw: Addr<Int> } invariant [{ affirm raw != Addr::null(); }];

@noinline
fn idOptBox(o: Option<Box<Int>>) -> Option<Box<Int>> [{}] [{}] {
    return o;
};

@noinline
fn idOptHandle(o: Option<Handle>) -> Option<Handle> [{}] [{}] {
    return o;
};

@noinline
fn idOptPairIB(o: Option<(Int, Box<Int>)>) -> Option<(Int, Box<Int>)> [{}] [{}] {
    return o;
};

@noinline
fn idOptPairBI(o: Option<(Box<Int>, Int)>) -> Option<(Box<Int>, Int)> [{}] [{}] {
    return o;
};

@noinline
fn unwrapBoxOr(o: Option<Box<Int>>, fallback: Int) -> Int [{}] [{}] {
    return match o {
        Option::None => fallback,
        Option::Some { value } => *value,
    };
};

a = idOptBox(Option::Some { value: Box::new(19) });
b = idOptBox(Option::None);
p1 = idOptPairIB(Option::Some { value: (3, Box::new(17)) });
p2 = idOptPairBI(Option::Some { value: (Box::new(13), 7) });
s1 = match p1 { Option::None => 0, Option::Some { value } => value.0 +| *(value.1) };
s2 = match p2 { Option::None => 0, Option::Some { value } => *(value.0) +| value.1 };
(rawP, rawB) = Addr::alloc(1);
if rawP = Addr::null() { d = Addr::free(rawP, rawB); return -1; };
hSome = idOptHandle(Option::Some { value: Handle { raw: rawP } });
hNone = idOptHandle(Option::None);
hScore = (if hSome is Option::Some { 1 } else { 0 }) +| (if hNone is Option::None { 2 } else { 0 });
d = Addr::free(rawP, rawB);
return unwrapBoxOr(a, 0) +| unwrapBoxOr(b, 5) +| s1 +| s2 +| hScore;
'''

CORE_RUNTIME_SRC = r'''
import std::cell { Cell, RefCell };
import std::atomic::atomic { AtomicInt, Ordering };
import std::thread { Thread };

struct Empty {};
struct Handle { raw: Addr<Int> } invariant [{ affirm raw != Addr::null(); }];
struct MyHandle<T> { raw: Addr<T> } invariant [{ affirm raw != Addr::null(); }];
struct CondFlagHandle { flag: Bool, raw: Addr<Int> } invariant [{ affirm flag => raw != Addr::null(); }];
struct CondTautHandle { raw: Addr<Int> } invariant [{ affirm true => raw != Addr::null(); }];
struct RevOrderHandle { raw: Addr<Int>, tag: Byte } invariant [{ affirm raw != Addr::null(); }];
struct MixedAddrFirst<'a> { n: Int, raw: Addr<Int>, r: &'a Int } invariant [{ affirm raw != Addr::null(); }];
enum MaybeBox<T> { Present { b: Box<T> }, Absent };

@sharedMutable
struct SharedHandle { raw: Addr<Int> } invariant [{ affirm raw != Addr::null(); }];

struct DropTracker<'a> { pub tag: Int, pub counter: &'a AtomicInt };
impl<'a> Drop for DropTracker<'a> {
    fn drop(self: Self) -> Int {
        d = self.counter.fetchAdd(self.tag, Ordering::SeqCst);
        return 0;
    };
};

fn dropOptBoxNone() -> Int ~ {
    let o: Option<Box<DropTracker<'_>>> = Option::None;
    return 0;
};

fn dropOptBoxSome(cnt: &AtomicInt) -> Int ~ {
    let o: Option<Box<DropTracker<'_>>> = Option::Some { value: Box::new(DropTracker { tag: 10, counter: &cnt }) };
    return 0;
};

fn dropOptBoxOverwrite(cnt: &AtomicInt) -> Int ~ {
    let o: Option<Box<DropTracker<'_>>> = Option::Some { value: Box::new(DropTracker { tag: 100, counter: &cnt }) };
    o = Option::None;
    return 0;
};

fn dropOptBoxReplace(cnt: &AtomicInt) -> Int ~ {
    let o: Option<Box<DropTracker<'_>>> = Option::Some { value: Box::new(DropTracker { tag: 1000, counter: &cnt }) };
    o = Option::Some { value: Box::new(DropTracker { tag: 2000, counter: &cnt }) };
    return 0;
};

fn takeFieldRestore(p: &mut Addr<Int>) -> Int writes(p)
    [{ affirm *p != Addr::null(); }]
    [{ affirm *p != Addr::null(); }]
{
    saved = *p;
    *p = Addr::null();
    *p = saved;
    return 0;
};

fn applyCl(f: &Closure<fn(Int) -> Int>, k: Int) -> Int ~ {
    return f(k);
};

fn runCore() -> Int ~ {
    // 1. Sizes & alignments
    let pBox: Addr<Option<Box<Int>>> = Addr::null();
    let pBoxEmpty: Addr<Option<Box<Empty>>> = Addr::null();
    let pHandle: Addr<Option<Handle>> = Addr::null();
    let pGenHandle: Addr<Option<MyHandle<Byte>>> = Addr::null();
    let pMaybeBox: Addr<MaybeBox<Int>> = Addr::null();
    let pPairBox: Addr<Option<(Int, Box<Int>)>> = Addr::null();
    let pRevOrder: Addr<Option<RevOrderHandle>> = Addr::null();
    let pMixed: Addr<Option<MixedAddrFirst<'_>>> = Addr::null();
    let pArrBox: Addr<Array<Option<Box<Int>>, 8>> = Addr::null();

    let pUninitBox: Addr<Option<Uninit<Box<Int>>>> = Addr::null();
    let pOptOptBox: Addr<Option<Option<Box<Int>>>> = Addr::null();
    let pAddr: Addr<Option<Addr<Int>>> = Addr::null();
    let pCondFlag: Addr<Option<CondFlagHandle>> = Addr::null();
    let pCondTaut: Addr<Option<CondTautHandle>> = Addr::null();
    let pShared: Addr<Option<SharedHandle>> = Addr::null();
    let pCell: Addr<Cell<Handle>> = Addr::null();
    let pOptCell: Addr<Option<Cell<Handle>>> = Addr::null();
    let pRefCell: Addr<RefCell<Handle>> = Addr::null();
    let pOptRefCell: Addr<Option<RefCell<Handle>>> = Addr::null();

    if intrinsic::slotSize(pBox) != 8 || intrinsic::slotAlign(pBox) != 8 { return 1; };
    if intrinsic::slotSize(pBoxEmpty) != 8 || intrinsic::slotAlign(pBoxEmpty) != 8 { return 2; };
    if intrinsic::slotSize(pHandle) != 8 || intrinsic::slotAlign(pHandle) != 8 { return 3; };
    if intrinsic::slotSize(pGenHandle) != 8 || intrinsic::slotAlign(pGenHandle) != 8 { return 4; };
    if intrinsic::slotSize(pMaybeBox) != 8 || intrinsic::slotAlign(pMaybeBox) != 8 { return 5; };
    if intrinsic::slotSize(pPairBox) != 16 || intrinsic::slotAlign(pPairBox) != 8 { return 6; };
    if intrinsic::slotSize(pRevOrder) != 16 || intrinsic::slotAlign(pRevOrder) != 8 { return 7; };
    if intrinsic::slotSize(pMixed) != 24 || intrinsic::slotAlign(pMixed) != 8 { return 8; };
    if intrinsic::slotSize(pArrBox) != 64 || intrinsic::slotAlign(pArrBox) != 8 { return 9; };

    if intrinsic::slotSize(pUninitBox) != 16 || intrinsic::slotAlign(pUninitBox) != 8 { return 10; };
    if intrinsic::slotSize(pOptOptBox) != 16 || intrinsic::slotAlign(pOptOptBox) != 8 { return 11; };
    if intrinsic::slotSize(pAddr) != 16 || intrinsic::slotAlign(pAddr) != 8 { return 12; };
    if intrinsic::slotSize(pCondFlag) != 24 || intrinsic::slotAlign(pCondFlag) != 8 { return 13; };
    if intrinsic::slotSize(pCondTaut) != 16 || intrinsic::slotAlign(pCondTaut) != 8 { return 14; };
    if intrinsic::slotSize(pShared) != 16 || intrinsic::slotAlign(pShared) != 8 { return 15; };
    if intrinsic::slotSize(pOptCell) <= intrinsic::slotSize(pCell) { return 16; };
    if intrinsic::slotSize(pOptRefCell) <= intrinsic::slotSize(pRefCell) { return 17; };

    // 2. ZST Box<Empty> inside Option
    let obe0: Option<Box<Empty>> = Option::None;
    obe1 = Option::Some { value: Box::new(Empty {}) };
    if !(obe0 is Option::None) || !(obe1 is Option::Some) { return 18; };

    // 3. Reversed MaybeBox<Int>, Deref (*b), Box::clone, Box::unbox
    mb0 = MaybeBox<Int>::Absent;
    mb1 = MaybeBox<Int>::Present { b: Box::new(77) };
    if !(mb0 is MaybeBox::Absent) { return 19; };
    mbVal = match mb1 {
        MaybeBox::Absent => 0,
        MaybeBox::Present { b } => {
            c = b.clone();
            (*b) +| Box::unbox(c)
        },
    };
    if mbVal != 154 { return 20; };

    // 4. Exclusions runtime behavior: Option<Uninit<Box<Int>>> and Option<Option<Box<Int>>>
    let oub: Option<Uninit<Box<Int>>> = Option::Some { value: Uninit::empty() };
    oubOk = match oub {
        Option::None => 0,
        Option::Some { value: u } => { du = Uninit::discard(u); 1 },
    };
    if oubOk != 1 { return 21; };
    let oo0: Option<Option<Box<Int>>> = Option::None;
    let oo1: Option<Option<Box<Int>>> = Option::Some { value: Option::None };
    oo2 = Option::Some { value: Option::Some { value: Box::new(33) } };
    if !(oo0 is Option::None) { return 22; };
    if match oo1 { Option::None => 1, Option::Some { value } => if value is Option::None { 0 } else { 2 } } != 0 { return 23; };
    if match oo2 { Option::None => 0, Option::Some { value } => match value { Option::None => 0, Option::Some { value: b } => *b } } != 33 { return 24; };

    // 5. Exact-once Drop on Option<Box<DropTracker>> (checked allocator verifies zero leaks/double-frees)
    cnt = AtomicInt::new(0);
    d0 = dropOptBoxNone();
    if cnt.load(Ordering::SeqCst) != 0 { return 25; };
    d1 = dropOptBoxSome(&cnt);
    if cnt.load(Ordering::SeqCst) != 10 { return 26; };
    d2 = dropOptBoxOverwrite(&cnt);
    if cnt.load(Ordering::SeqCst) != 110 { return 27; };
    d3 = dropOptBoxReplace(&cnt);
    if cnt.load(Ordering::SeqCst) != 3110 { return 28; };

    // 6. Array<Option<Box<Int>>, 8> and List<Option<Box<Int>>>
    let arr: Array<Option<Box<Int>>, 8> = Array::filled(8, Option::None);
    a1 = set(&mut arr, 1, Option::Some { value: Box::new(10) });
    a3 = set(&mut arr, 3, Option::Some { value: Box::new(20) });
    a5 = set(&mut arr, 5, Option::Some { value: Box::new(30) });
    a7 = set(&mut arr, 7, Option::Some { value: Box::new(40) });
    sum = 0;
    for i in 0..8 {
        el = &get(arr, i);
        sum = sum +| match el { Option::None => 0, Option::Some { value } => *value };
    };
    if sum != 100 { return 29; };

    let xs: List<Option<Box<Int>>> = [];
    xs.push(Option::None);
    xs.push(Option::Some { value: Box::new(5) });
    xs.push(Option::None);
    xs.push(Option::Some { value: Box::new(15) });
    lsum = 0;
    for i in 0..size(&xs) {
        el = &get(xs, i);
        lsum = lsum +| match el { Option::None => 0, Option::Some { value } => *value };
    };
    if lsum != 20 { return 30; };

    // 7. &mut to Handle.raw with postcondition temporarily writes null and restores non-null
    (rp, rb) = Addr::alloc(1);
    if rp = Addr::null() { d = Addr::free(rp, rb); return 31; };
    let oh: Option<Handle> = Option::Some { value: Handle { raw: rp } };
    if oh is Option::Some {
        dr = takeFieldRestore(&mut ((oh as Option::Some).value.raw));
    };
    if !(oh is Option::Some) { d = Addr::free(rp, rb); return 32; };
    if Addr::toInt((oh as Option::Some).value.raw) != Addr::toInt(rp) { d = Addr::free(rp, rb); return 33; };
    d = Addr::free(rp, rb);

    // 8. staticRef of Option<Handle>::None
    let sNone: &'static Option<Handle> = intrinsic::staticRef(Option<Handle>::None);
    if !(*sNone is Option::None) { return 34; };

    // 9. Closures capturing Option<Box<Int>>
    capSome = Option::Some { value: Box::new(41) };
    let capNone: Option<Box<Int>> = Option::None;
    let cl: Closure<fn(Int) -> Int> = move fn(&self, k: Int) -> Int =>
        (match &capSome { Option::None => 0, Option::Some { value } => *value })
        +| (match &capNone { Option::None => k, Option::Some { value } => *value });
    if applyCl(&cl, 9) != 50 { return 35; };

    // 10. Threads sending and returning Option<Box<Int>>
    let thSome: Option<Box<Int>> = Option::Some { value: Box::new(88) };
    let thNone: Option<Box<Int>> = Option::None;
    t1 = Thread::spawn(move fn() -> Option<Box<Int>> => thSome);
    t2 = Thread::spawn(move fn() -> Option<Box<Int>> => thNone);
    r1 = t1.join();
    r2 = t2.join();
    tScore = (match r1 { Option::None => 0, Option::Some { value } => *value }) +| (match r2 { Option::None => 12, Option::Some { value } => *value });
    if tScore != 100 { return 36; };

    return 0;
};

return runCore();
'''

PRINT_BOX_NICHE_SRC = r'''
enum MaybeBox<T> { Present { b: Box<T> }, Absent };
struct ShowBoxNiche {
    pub o0: Option<Box<Int>>,
    pub o1: Option<Box<Int>>,
    pub m0: MaybeBox<Int>,
    pub m1: MaybeBox<Int>,
};
return ShowBoxNiche {
    o0: Option::None,
    o1: Option::Some { value: Box::new(42) },
    m0: MaybeBox::Absent,
    m1: MaybeBox::Present { b: Box::new(7) },
};
'''

CAST_ACCEPT_SRC = r'''
(p, b) = Addr::alloc(1);
let pI: Addr<Int> = p;
let bI: Block<Int> = b;
let pO: Addr<Option<Box<Int>>> = Addr::cast(pI);
let bO: Block<Option<Box<Int>>> = Block::cast(bI);
affirm whole(bO);
bO = Addr::write(pO, 0, Option::Some { value: Box::new(123) }, bO);
(got, bO) = Addr::take(pO, 0, bO);
v = match got { Option::None => -1, Option::Some { value } => *value };
let pBack: Addr<Int> = Addr::cast(pO);
let bBack: Block<Int> = Block::cast(bO);
affirm whole(bBack);
d = Addr::free(pBack, bBack);
return v +| intrinsic::slotSize(pO) *| 1000;
'''

CAST_REFUSE_16_SRC = r'''
(p, b) = Addr::alloc(1);
let pO: Addr<Option<Box<Int>>> = p;
let bO: Block<Option<Box<Int>>> = b;
let pP: Addr<(Int, Int)> = Addr::cast(pO);
let bP: Block<(Int, Int)> = Block::cast(bO);
d = Addr::free(pP, bP);
return 0;
'''

CAST_REFUSE_UNINIT_TO_INT_SRC = r'''
(p, b) = Addr::alloc(1);
let pO: Addr<Option<Uninit<Box<Int>>>> = p;
let bO: Block<Option<Uninit<Box<Int>>>> = b;
let pI: Addr<Int> = Addr::cast(pO);
let bI: Block<Int> = Block::cast(bO);
d = Addr::free(pI, bI);
return 0;
'''

FORGE_ATTR_SRC = r'''
@$nonNullField("raw")
struct Forged { raw: Addr<Int> };
return 0;
'''

VAL_REFUSE_NULL_CTOR_SRC = r'''
struct Handle { raw: Addr<Int> } invariant [{ affirm raw != Addr::null(); }];
h = Handle { raw: Addr::null() };
return 0;
'''

VAL_REFUSE_FIELD_WRITE_SRC = r'''
struct Handle { raw: Addr<Int> } invariant [{ affirm raw != Addr::null(); }];
(p, b) = Addr::alloc(1);
if p = Addr::null() { d = Addr::free(p, b); return 0; };
h = Handle { raw: p };
h.raw = Addr::null();
d = Addr::free(p, b);
return 0;
'''

VAL_REFUSE_MUT_HANDLE_LEAVE_NULL_SRC = r'''
struct Handle { raw: Addr<Int> } invariant [{ affirm raw != Addr::null(); }];
fn bad(h: &mut Handle) -> Int writes(h) {
    (*h).raw = Addr::null();
    return 0;
};
(p, b) = Addr::alloc(1);
if p = Addr::null() { d = Addr::free(p, b); return 0; };
h = Handle { raw: p };
r = bad(&mut h);
d = Addr::free(p, b);
return r;
'''

VAL_REFUSE_MUT_HANDLE_TEMP_NULL_SRC = r'''
struct Handle { raw: Addr<Int> } invariant [{ affirm raw != Addr::null(); }];
fn tempNull(h: &mut Handle) -> Int writes(h) {
    saved = (*h).raw;
    (*h).raw = Addr::null();
    (*h).raw = saved;
    return 0;
};
(p, b) = Addr::alloc(1);
if p = Addr::null() { d = Addr::free(p, b); return 0; };
h = Handle { raw: p };
r = tempNull(&mut h);
d = Addr::free(p, b);
return r;
'''

VAL_REFUSE_MUT_FIELD_NO_POST_SRC = r'''
struct Handle { raw: Addr<Int> } invariant [{ affirm raw != Addr::null(); }];
fn badField(p: &mut Addr<Int>) -> Int writes(p) {
    *p = Addr::null();
    return 0;
};
(p, b) = Addr::alloc(1);
if p = Addr::null() { d = Addr::free(p, b); return 0; };
h = Handle { raw: p };
r = badField(&mut h.raw);
d = Addr::free(p, b);
return r;
'''

ASSUME_FORGE_SRC = r'''
struct Handle { raw: Addr<Int> } invariant [{ affirm raw != Addr::null(); }];
fn forge() -> Handle {
    p = Addr::null();
    assume p != Addr::null();
    return Handle { raw: p };
};
h = forge();
return 0;
'''

TI_HANDLES_SRC = r'''
pub struct ModHandle { pub raw: Addr<Int> } invariant [{ affirm raw != Addr::null(); }];
pub struct ModGenHandle<T> { pub raw: Addr<T> } invariant [{ affirm raw != Addr::null(); }];
pub struct ModBoundedHandle<T: Clone> { pub raw: Addr<T> } invariant [{ affirm raw != Addr::null(); }];
pub struct ModWhereHandle<T> where T: Clone { pub raw: Addr<T> } invariant [{ affirm raw != Addr::null(); }];
'''

TI_MAIN_SRC = r'''
import mypkg::m::handles { ModHandle, ModGenHandle, ModBoundedHandle, ModWhereHandle };
let p1: Addr<Option<ModHandle>> = Addr::null();
let p2: Addr<Option<ModGenHandle<Byte>>> = Addr::null();
let p3: Addr<Option<ModBoundedHandle<Int>>> = Addr::null();
let p4: Addr<Option<ModWhereHandle<Int>>> = Addr::null();
return (intrinsic::slotSize(p1), intrinsic::slotSize(p2), intrinsic::slotSize(p3), intrinsic::slotSize(p4));
'''

SHADOW_DEFINE_SRC = r'''
struct FakeHandle1 {
    raw: Addr<Int>,
} invariant [{
    define raw = Addr::fromInt(8);
    affirm raw != Addr::null();
}];

struct FakeHandle2 {
    raw: Addr<Int>,
    other: Addr<Int>,
} invariant [{
    define raw = other;
    affirm raw != Addr::null();
}];

let p1: Addr<Option<FakeHandle1>> = Addr::null();
let p2: Addr<Option<FakeHandle2>> = Addr::null();
let o1: Option<FakeHandle1> = Option::None;
let o2: Option<FakeHandle2> = Option::None;
ok = if o1 is Option::None && o2 is Option::None { 1 } else { 0 };
return (intrinsic::slotSize(p1), intrinsic::slotSize(p2), ok);
'''

DUP_AFFIRM_SRC = r'''
struct DupHandle {
    raw: Addr<Int>,
} invariant [{
    affirm raw != Addr::null();
    affirm raw != Addr::null();
    affirm Addr::null() != raw;
}];

let p: Addr<Option<DupHandle>> = Addr::null();
(rawP, rawB) = Addr::alloc(1);
if rawP = Addr::null() { d = Addr::free(rawP, rawB); return (0, 0); };
o = Option::Some { value: DupHandle { raw: rawP } };
ok = if o is Option::Some { 1 } else { 0 };
d = Addr::free(rawP, rawB);
return (intrinsic::slotSize(p), ok);
'''


def run_cmd(cmd):
    return subprocess.run(cmd, capture_output=True, text=True)


def main():
    tersus = sys.argv[1] if len(sys.argv) > 1 else "./tersus"
    with tempfile.TemporaryDirectory(prefix="tersus-step10-") as td:
        root = Path(td)

        # 1. Core runtime checks across -O0, -O2, --freestanding-checked, and --freestanding-checked -O2
        f_core = root / "core_box_niche.tersus"
        f_core.write_text(CORE_RUNTIME_SRC)
        for extra in (["-O0"], ["-O2"], ["--freestanding-checked"], ["--freestanding-checked", "-O2"]):
            r = run_cmd([tersus, *extra, "run", str(f_core)])
            assert r.returncode == 0 and r.stdout.strip() == "0", (extra, r.returncode, r.stdout, r.stderr)

        # 2. Register passing & niche LLVM IR checks ({ ptr }, { i64, ptr }, { ptr, i64 })
        f_ir = root / "ir_passing_box.tersus"
        f_ir.write_text(IR_PASSING_SRC)
        for extra in (["-O0"], ["-O2"], ["--freestanding-checked", "-O2"]):
            r = run_cmd([tersus, *extra, "run", str(f_ir)])
            # 19 + 5 + (3+17) + (13+7) + (1+2) = 67
            assert r.returncode == 0 and r.stdout.strip() == "67", (extra, r.returncode, r.stdout, r.stderr)
        r_ir = run_cmd([tersus, "llvm", str(f_ir)])
        assert r_ir.returncode == 0, (r_ir.returncode, r_ir.stderr)
        ir = r_ir.stdout
        assert re.search(r'define [^{]*\{ ptr \} @"fn\.idOptBox"\(\{ ptr \} %p\.\d+\)', ir), \
            "idOptBox must pass and return Option<Box<Int>> as { ptr }, not i64"
        assert re.search(r'define [^{]*\{ ptr \} @"fn\.idOptHandle"\(\{ ptr \} %p\.\d+\)', ir), \
            "idOptHandle must pass and return Option<Handle> as { ptr }, not i64"
        assert re.search(r'define [^{]*\{ i64, ptr \} @"fn\.idOptPairIB"\(\{ i64, ptr \} %p\.\d+\)', ir), \
            "idOptPairIB must pass and return Option<(Int, Box<Int>)> as { i64, ptr }"
        assert re.search(r'define [^{]*\{ ptr, i64 \} @"fn\.idOptPairBI"\(\{ ptr, i64 \} %p\.\d+\)', ir), \
            "idOptPairBI must pass and return Option<(Box<Int>, Int)> as { ptr, i64 }"
        assert re.search(r'define [^{]*i64 @"fn\.unwrapBoxOr"\(\{ ptr \} %p\.\d+, i64 noundef %p\.\d+\)', ir), \
            "unwrapBoxOr must take Option<Box<Int>> as { ptr }"
        assert "icmp eq ptr " in ir or "icmp ne ptr " in ir, "niche discriminant check must compare ptr against null"
        assert "store ptr null, ptr " in ir, "8-byte niche empty variant must store ptr null"

        # 3. Printing Option<Box<Int>> and MaybeBox<Int>
        f_pr = root / "print_box_niche.tersus"
        f_pr.write_text(PRINT_BOX_NICHE_SRC)
        want_pr = "ShowBoxNiche { o0: std$core$types$Option::None, o1: std$core$types$Option::Some { value: 42 }, m0: MaybeBox::Absent, m1: MaybeBox::Present { b: 7 } }\n"
        for extra in (["-O0"], ["--freestanding-checked", "-O2"]):
            r = run_cmd([tersus, *extra, "run", str(f_pr)])
            assert r.returncode == 0 and r.stdout == want_pr, (extra, r.returncode, r.stdout, r.stderr)

        # 4. Block::cast accept & refuse under --freestanding-checked
        f_acc = root / "cast_accept_box.tersus"
        f_acc.write_text(CAST_ACCEPT_SRC)
        r = run_cmd([tersus, "--freestanding-checked", "-O2", "run", str(f_acc)])
        assert r.returncode == 0 and r.stdout.strip() == "8123", (r.returncode, r.stdout, r.stderr)

        for name, src, needle in (
            ("cast_refuse_16.tersus", CAST_REFUSE_16_SRC, "(8,8) and (16,8)"),
            ("cast_refuse_uninit.tersus", CAST_REFUSE_UNINIT_TO_INT_SRC, "(16,8) and (8,8)"),
        ):
            fp = root / name
            fp.write_text(src)
            r = run_cmd([tersus, "--freestanding-checked", "check", str(fp)])
            assert r.returncode != 0 and needle in (r.stderr + r.stdout), (name, r.returncode, r.stdout, r.stderr)

        # 5. Parser refuses user-written @$nonNullField
        f_forge = root / "forge_attr.tersus"
        f_forge.write_text(FORGE_ATTR_SRC)
        r_forge = run_cmd([tersus, "check", str(f_forge)])
        assert r_forge.returncode != 0 and "Parse error" in (r_forge.stderr + r_forge.stdout), \
            (r_forge.returncode, r_forge.stdout, r_forge.stderr)

        # 6. Validator refuses null construction, direct null write, &mut Handle null writes, &mut field null write
        for name, src in (
            ("val_null_ctor.tersus", VAL_REFUSE_NULL_CTOR_SRC),
            ("val_field_write.tersus", VAL_REFUSE_FIELD_WRITE_SRC),
            ("val_mut_handle_null.tersus", VAL_REFUSE_MUT_HANDLE_LEAVE_NULL_SRC),
            ("val_mut_handle_temp.tersus", VAL_REFUSE_MUT_HANDLE_TEMP_NULL_SRC),
            ("val_mut_field_null.tersus", VAL_REFUSE_MUT_FIELD_NO_POST_SRC),
        ):
            fp = root / name
            fp.write_text(src)
            r = run_cmd([tersus, "check", str(fp)])
            assert r.returncode != 0 and "Validation failed" in (r.stderr + r.stdout), \
                (name, r.returncode, r.stdout, r.stderr)

        # 7. `tersus assumptions` lists `assume` that could forge a null Handle
        f_ass = root / "assume_forge.tersus"
        f_ass.write_text(ASSUME_FORGE_SRC)
        r_ass = run_cmd([tersus, "assumptions", str(f_ass)])
        assert r_ass.returncode == 0 and "assume" in r_ass.stdout, \
            (r_ass.returncode, r_ass.stdout, r_ass.stderr)

        # 8. Cross-package .ti round-trip for non-generic, generic, inline-bounded, and where-bounded structs
        pkg = root / "mypkg"
        (pkg / "m").mkdir(parents=True)
        (pkg / "package.tersus").write_text("")
        (pkg / "m" / "handles.tersus").write_text(TI_HANDLES_SRC)
        f_ti = root / "ti_main.tersus"
        f_ti.write_text(TI_MAIN_SRC)
        r_ti = run_cmd([tersus, "--package-root", f"mypkg={pkg}", "run", str(f_ti)])
        assert r_ti.returncode == 0 and r_ti.stdout.strip() == "(8, 8, 8, 8)", \
            (r_ti.returncode, r_ti.stdout, r_ti.stderr)

        # 9. Shadowing `define raw = ...;` before `affirm raw != Addr::null();` must NOT emit @$nonNullField
        f_sh = root / "shadow_define.tersus"
        f_sh.write_text(SHADOW_DEFINE_SRC)
        r_sh = run_cmd([tersus, "run", str(f_sh)])
        assert r_sh.returncode == 0 and r_sh.stdout.strip() == "(16, 24, 1)", \
            (r_sh.returncode, r_sh.stdout, r_sh.stderr)
        r_sh_mir = run_cmd([tersus, "mir", str(f_sh)])
        assert r_sh_mir.returncode == 0, (r_sh_mir.returncode, r_sh_mir.stderr)
        for line in r_sh_mir.stdout.splitlines():
            if '"FakeHandle1"' in line or '"FakeHandle2"' in line:
                assert '"$nonNullField"' not in line, f"shadowed define must not emit $nonNullField: {line}"

        # 10. Repeated `affirm raw != Addr::null();` emits exactly ONE @$nonNullField("raw") in MIR
        f_dup = root / "dup_affirm.tersus"
        f_dup.write_text(DUP_AFFIRM_SRC)
        r_dup = run_cmd([tersus, "run", str(f_dup)])
        assert r_dup.returncode == 0 and r_dup.stdout.strip() == "(8, 1)", \
            (r_dup.returncode, r_dup.stdout, r_dup.stderr)
        r_dup_mir = run_cmd([tersus, "mir", str(f_dup)])
        assert r_dup_mir.returncode == 0, (r_dup_mir.returncode, r_dup_mir.stderr)
        dup_defs = [ln for ln in r_dup_mir.stdout.splitlines() if ln.startswith("def ") and '"DupHandle"' in ln]
        assert len(dup_defs) >= 1, "expected DupHandle def line in MIR"
        for line in dup_defs:
            assert line.count('"$nonNullField"') == 1, f"expected exactly 1 $nonNullField on DupHandle, got: {line}"

    print("LAYOUT_INVARIANT_BOX_STEP10_OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
