#!/usr/bin/env python3
"""Share @repr(C) memory with real C objects in both directions, and compare every size, alignment and offset."""
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

PEER = r'''
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

struct Inner { uint8_t tag; int32_t count; };
struct Wire {
    uint8_t first; int64_t length; uint16_t kinds[3]; bool ready; double ratio; float half;
    struct Inner one; struct Inner rows[2]; int8_t small; uint64_t big; void *link; int16_t last;
};

int64_t wireSize(void) { return sizeof(struct Wire); }
int64_t wireAlign(void) { return _Alignof(struct Wire); }
int64_t innerSize(void) { return sizeof(struct Inner); }
int64_t innerAlign(void) { return _Alignof(struct Inner); }

/* Each field that is not an array, with the bytes of the value the Tersus program's `probe` gives it. */
static const uint8_t byte1 = 1; static const int64_t word1 = 1; static const uint16_t half1 = 1;
static const int32_t int1 = 1; static const double tenth = 0.1; static const float tenthf = 0.1f;
static const struct { size_t offset, size; const void *value; } fields[] = {
#define FIELD(f, v) { offsetof(struct Wire, f), sizeof(((struct Wire *)0)->f), &v }
    FIELD(first, byte1), FIELD(length, word1), FIELD(kinds[1], half1), FIELD(ready, byte1), FIELD(ratio, tenth),
    FIELD(half, tenthf), FIELD(one.tag, byte1), FIELD(one.count, int1), FIELD(rows[1].tag, byte1),
    FIELD(rows[1].count, int1), FIELD(small, byte1), FIELD(big, word1), FIELD(link, word1), FIELD(last, half1),
};
int64_t fieldCount(void) { return sizeof fields / sizeof *fields; }
/* Zero but for field `i`, written as bytes at its offsetof. */
int64_t putAtOffset(struct Wire *p, int64_t i) {
    memset(p, 0, sizeof *p);
    memcpy((char *)p + fields[i].offset, fields[i].value, fields[i].size);
    return 0;
}
int64_t isAtOffset(const struct Wire *p, int64_t i) {
    return !memcmp((const char *)p + fields[i].offset, fields[i].value, fields[i].size);
}

static struct Wire sample(int k) {
    return (struct Wire){
        .first = 200 + k, .length = -5000000000 - k, .kinds = {60000 + k, 2, 3 + k}, .ready = k == 1,
        .ratio = 0.5 + k, .half = -1.5f - k, .one = {7 + k, -70000 - k}, .rows = {{1, 100 + k}, {2 + k, -200}},
        .small = -100 - k, .big = 18000000000000000000u + k, .link = (void *)(uintptr_t)(4096 + k), .last = -30000 - k,
    };
}
static bool same(const struct Wire *a, const struct Wire *b) {
    return a->first == b->first && a->length == b->length && !memcmp(a->kinds, b->kinds, sizeof a->kinds)
        && a->ready == b->ready && a->ratio == b->ratio && a->half == b->half
        && a->one.tag == b->one.tag && a->one.count == b->one.count
        && a->rows[0].tag == b->rows[0].tag && a->rows[0].count == b->rows[0].count
        && a->rows[1].tag == b->rows[1].tag && a->rows[1].count == b->rows[1].count
        && a->small == b->small && a->big == b->big && a->link == b->link && a->last == b->last;
}

struct Wire *cMake(void) {
    struct Wire *p = malloc(2 * sizeof *p);
    memset(p, 0xaa, 2 * sizeof *p); /* so a field that is not written shows, and padding is not zero */
    return p;
}
/* Samples `from` and `from + 1`, field by field so the padding keeps what it had. */
int64_t cFill(struct Wire *p, int64_t from) {
    for (int k = 0; k < 2; k++) {
        struct Wire v = sample(from + k);
#define SET(f) p[k].f = v.f
        SET(first); SET(length); SET(kinds[0]); SET(kinds[1]); SET(kinds[2]); SET(ready); SET(ratio); SET(half);
        SET(one.tag); SET(one.count); SET(rows[0].tag); SET(rows[0].count); SET(rows[1].tag); SET(rows[1].count);
        SET(small); SET(big); SET(link); SET(last);
    }
    return 0;
}
int64_t cHolds(const struct Wire *p, int64_t from) {
    struct Wire a = sample(from), b = sample(from + 1);
    return same(&p[0], &a) && same(&p[1], &b);
}
int64_t cFree(void *p) { free(p); return 0; }
'''

PROGRAM = r'''
@repr(C) struct Inner { tag: Byte, count: I32 };
impl Eq for Inner { };
@repr(C) struct Wire {
    first: Byte, length: Int, kinds: Array<U16, 3>, ready: Bool, ratio: F64, half: F32,
    one: Inner, rows: Array<Inner, 2>, small: I8, big: U64, link: Addr<Byte>, last: I16
};

extern fn wireSize() -> Int;
extern fn wireAlign() -> Int;
extern fn innerSize() -> Int;
extern fn innerAlign() -> Int;
extern fn fieldCount() -> Int;
extern fn putAtOffset(p: Addr<Wire>, i: Int, ghost b: Block<Wire>) -> Block<Wire>
    [{ affirm base(b) = p; affirm whole(b); affirm cap(b) = 1; affirm count(b) = 0; affirm frac(b) = full(b); }]
    [{ affirm base(return) = p; affirm whole(return); affirm cap(return) = 1; affirm count(return) = 1;
       affirm frac(return) = full(return); affirm filled(return, 0) = true; }];
extern fn isAtOffset(p: Addr<Wire>, i: Int) -> Int;
extern fn cMake() -> Addr<Wire>;
extern fn cHolds(p: Addr<Wire>, from: Int) -> Int;
extern fn cFill(p: Addr<Wire>, from: Int, ghost b: Block<Wire>) -> Block<Wire>
    [{ affirm base(b) = p; affirm whole(b); affirm cap(b) = 2; affirm count(b) = 0; affirm frac(b) = full(b); }]
    [{ affirm base(return) = p; affirm whole(return); affirm cap(return) = 2; affirm count(return) = 2;
       affirm frac(return) = full(return); affirm filled(return, 0) = true; affirm filled(return, 1) = true; }];
extern fn cFree(p: Addr<Wire>, ghost b: Block<Wire>) -> Int [{ affirm count(b) = 0; }] [{ }];

fn zero() -> Wire ~ {
    return Wire {
        first: 0, length: 0, kinds: Array::fromList([0u16, 0u16, 0u16]), ready: false, ratio: 0.0, half: 0.0f32,
        one: Inner { tag: 0, count: 0i32 }, rows: Array::fromList([Inner { tag: 0, count: 0i32 }, Inner { tag: 0, count: 0i32 }]),
        small: 0i8, big: 0u64, link: Addr::fromInt(0), last: 0i16
    };
};
// Zero but for the field `i` of the C program's list
fn probe(i: Int) -> Wire ~ {
    w = zero();
    if i = 0 { w.first = 1; };
    if i = 1 { w.length = 1; };
    if i = 2 { w.kinds = Array::fromList([0u16, 1u16, 0u16]); };
    if i = 3 { w.ready = true; };
    if i = 4 { w.ratio = 0.1; };
    if i = 5 { w.half = 0.1f32; };
    if i = 6 { w.one = Inner { tag: 1, count: 0i32 }; };
    if i = 7 { w.one = Inner { tag: 0, count: 1i32 }; };
    if i = 8 { w.rows = Array::fromList([Inner { tag: 0, count: 0i32 }, Inner { tag: 1, count: 0i32 }]); };
    if i = 9 { w.rows = Array::fromList([Inner { tag: 0, count: 0i32 }, Inner { tag: 0, count: 1i32 }]); };
    if i = 10 { w.small = 1i8; };
    if i = 11 { w.big = 1u64; };
    if i = 12 { w.link = Addr::fromInt(1); };
    if i = 13 { w.last = 1i16; };
    return w;
};
fn ratioOf(k: Int) -> F64 { return if k = 0 { 0.5 } else if k = 1 { 1.5 } else if k = 2 { 2.5 } else { 3.5 }; };
fn halfOf(k: Int) -> F32 { return if k = 0 { -1.5f32 } else if k = 1 { -2.5f32 } else if k = 2 { -3.5f32 } else { -4.5f32 }; };
// The C program's sample `k`
fn sample(k: Int) -> Wire [{ affirm k >= 0; affirm k <= 9; }] [{ }] ~ {
    return Wire {
        first: toByte(200 + k), length: 0 - 5000000000 - k, kinds: Array::fromList([U16::from(60000 + k), 2u16, U16::from(3 + k)]),
        ready: k = 1, ratio: ratioOf(k), half: halfOf(k),
        one: Inner { tag: toByte(7 + k), count: I32::from(0 - 70000 - k) },
        rows: Array::fromList([Inner { tag: 1, count: I32::from(100 + k) }, Inner { tag: toByte(2 + k), count: I32::from(0 - 200) }]),
        small: I8::from(0 - 100 - k), big: 18000000000000000000u64 +% intrinsic::bitCastU64(k),
        link: Addr::fromInt(4096 + k), last: I16::from(0 - 30000 - k)
    };
};
fn sameWire(a: &Wire, b: &Wire) -> Bool ~ {
    return a.first = b.first && a.length = b.length && a.kinds = b.kinds && a.ready = b.ready && a.ratio = b.ratio
        && a.half = b.half && a.one = b.one && a.rows = b.rows && a.small = b.small && a.big = b.big
        && a.link = b.link && a.last = b.last;
};
// Whether the array holds samples `from` and `from + 1`
fn holds(p: Addr<Wire>, from: Int, ghost b: &Block<Wire>) -> Bool
    [{ affirm from >= 0; affirm from <= 8; affirm base(b) = p; affirm cap(b) = 2; affirm frac(b) > 0; affirm filled(b, 0) = true; affirm filled(b, 1) = true; }] [{ }] ~ {
    s0 = sample(from);
    s1 = sample(from + 1);
    w0 = Addr::get(p, 0, b);
    if !sameWire(w0, &s0) { return false; };
    w1 = Addr::get(p, 1, b);
    return sameWire(w1, &s1);
};
fn layoutProblem() -> Int ~ {
    let w: Addr<Wire> = Addr::null();
    let n: Addr<Inner> = Addr::null();
    if intrinsic::slotSize(w) != wireSize() || intrinsic::slotAlign(w) != wireAlign() { return 1; };
    if intrinsic::slotSize(n) != innerSize() || intrinsic::slotAlign(n) != innerAlign() { return 2; };
    if fieldCount() != 14 { return 3; };
    for i in 0..14 {
        (p, b) = Addr::alloc(1);
        affirm whole(b);
        b = Addr::write(p, 0, probe(i), b);
        wrote = isAtOffset(p, i);
        b = Addr::dropValue(p, 0, b);
        affirm whole(b);
        b = putAtOffset(p, i, b);
        wanted = probe(i);
        read = sameWire(Addr::get(p, 0, b), &wanted);
        b = Addr::dropValue(p, 0, b);
        d = Addr::free(p, b);
        if wrote != 1 || !read { return 10 + i; };
    };
    return 0;
};
// C allocates and fills an array that Tersus reads, then Tersus writes it and C reads it
fn madeByC() -> Int ~ {
    p = cMake();
    if p = Addr::null() { return 32; };
    b = Block::assumeRaw(p, 2);
    b = cFill(p, 0, b);
    read = holds(p, 0, &b);
    b = Addr::dropRange(p, 0, 2, b);
    b = Addr::write(p, 0, sample(2), b);
    b = Addr::write(p, 1, sample(3), b);
    wrote = cHolds(p, 2);
    b = Addr::dropRange(p, 0, 2, b);
    d = cFree(p, b);
    if !read { return 30; };
    if wrote != 1 { return 31; };
    return 0;
};
// Tersus allocates and fills an array that C reads, then C writes it and Tersus reads it
fn madeByTersus() -> Int ~ {
    (p, b) = Addr::alloc(2);
    affirm whole(b);
    b = Addr::write(p, 0, sample(0), b);
    affirm whole(b);
    b = Addr::write(p, 1, sample(1), b);
    affirm whole(b);
    read = cHolds(p, 0);
    b = Addr::dropRange(p, 0, 2, b);
    affirm whole(b);
    b = cFill(p, 2, b);
    wrote = holds(p, 2, &b);
    b = Addr::dropRange(p, 0, 2, b);
    d = Addr::free(p, b);
    if read != 1 { return 40; };
    if !wrote { return 41; };
    return 0;
};
r = layoutProblem();
if r != 0 { return r; };
r = madeByC();
if r != 0 { return r; };
return madeByTersus();
'''

# Layout is computed from the linked and monomorphized program, during its erasure (Block::cast) and after it, where
# @repr(C) is an attribute of the DefTable.
PACKAGE = {
    "package.tersus": "",
    "w/w.tersus": """@repr(C) pub struct Inner { pub tag: Byte, pub count: I32 };
@repr(C) pub struct Wire { pub first: Byte, pub inner: Inner, pub names: Addr<List<Int>> };
pub struct Plain { pub first: Byte, pub n: Int };
""",
    "main.tersus": """import app::w { Inner, Wire, Plain };
struct Pair<T> { a: Byte, x: T };
fn lead<T>(p: Pair<T>) -> Byte ~ { return p.a; };
w = Wire { first: 1, inner: Inner { tag: 2, count: 3i32 }, names: Addr::null() };
q = Plain { first: 4, n: 5 };
return toInt(lead(Pair { a: 6, x: w })) + q.n;
""",
}


def check_attribute_reaches_layout(tersus, root):
    for name, text in PACKAGE.items():
        path = root / "app" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
    for in_process in ("1", "0"):
        owned = subprocess.run([tersus, "owned", root / "app/main.tersus"], capture_output=True, text=True, check=True,
                               env={**os.environ, "TERSUS_INPROC_WORKERS": in_process}).stdout
        laid_out = set(re.findall(r'^struct "(\S+)"', owned, re.M))
        marked = set(re.findall(r'^def \d+ struct "(\S+)" .* "repr" ident "C"', owned, re.M))
        assert {"app$w$w$Inner", "app$w$w$Wire", "app$w$w$Plain", "Pair<app$w$w$Wire>"} <= laid_out, laid_out
        assert marked == {"app$w$w$Inner", "app$w$w$Wire"}, (in_process, marked)


# The compiler links a hosted program from its own objects; this adds the C one.
WRAPPER = '''#!/bin/sh
for a in "$@"; do case "$a" in -c|-nostdlib|-S|-E|-\\#\\#\\#|--version|-Wl,--version) exec "$TEST_CLANG" "$@";; esac; done
exec "$TEST_CLANG" "$@" "$TEST_PEER"
'''


def main():
    tersus = Path(sys.argv[1]).resolve()
    clang = shutil.which(os.environ.get("TERSUS_CLANG", "clang"))
    assert clang, "the test needs Clang"
    with tempfile.TemporaryDirectory(prefix="tersus-repr-c-") as temp:
        root = Path(temp)
        check_attribute_reaches_layout(tersus, root)
        (root / "peer.c").write_text(PEER)
        source = root / "program.tersus"
        source.write_text(PROGRAM)
        wrapper = root / "clang"
        wrapper.write_text(WRAPPER)
        wrapper.chmod(0o755)
        for c_opt, t_opt, checked in (("-O0", "-O0", False), ("-O2", "-O2", False), ("-O2", "-O2", True)):
            peer = root / f"peer{c_opt}.o"
            subprocess.run([clang, "-std=c11", "-Wall", "-Werror", c_opt, "-c", root / "peer.c", "-o", peer], check=True)
            env = {**os.environ, "TERSUS_CLANG": str(wrapper), "TEST_CLANG": clang, "TEST_PEER": str(peer)}
            exe = root / f"program{c_opt}{checked}"
            subprocess.run([tersus, *(["--freestanding-checked"] if checked else []), "build", source, "-o", exe, t_opt],
                           env=env, check=True)
            ran = subprocess.run([exe], capture_output=True, text=True)
            # 1 to 3 are sizes and the field count, 10 + i the offset of field i, 30s an array C made and 40s one Tersus made.
            assert (ran.returncode, ran.stdout) == (0, "0\n"), (c_opt, checked, ran.returncode, ran.stdout, ran.stderr)
    print("repr(C) and C objects: OK")


if __name__ == "__main__":
    main()
