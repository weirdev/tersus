#!/usr/bin/env python3
"""D0c: frozen-owner lending, checked two ways.

Part A runs `<compiler> check` / `<compiler> assumptions` on small programs and
asserts the exact baseline outcome of each one. It records what the current
checker accepts and refuses for fractional sharing, the fixed `full` ceiling,
the `transferGhostPermLoans` loan move, `RawCell` and split-block borrows,
`assumeRaw`, and ID-only witnesses.

Part B is an executable model of the proposed rule (freeze, issue, borrow,
returnRight, thaw) with a safety oracle. It is not checked by the compiler.
Every refusal scenario is paired with a mutant of the rule that must turn the
same scenario into an oracle violation, so a refusal that never fires fails.

Usage: sync_loan_model.py <compiler> [--model-only | --probes-only] [--show] [--only=NAME,...]
"""
import itertools
import os
import random
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
FULL = 1 << 30  # E/builtintable cBlockFull: full(b) = 1073741824

# ---------------------------------------------------------------------------
# Part A: compiler probes
# ---------------------------------------------------------------------------

CELL = 'import std::cell { RawCell, CellPerm };\n'

FILLED2 = '''(p, ghost b0) = Addr::alloc(2);
ghost b0 = Addr::write(p, 0, 11, b0);
ghost b0 = Addr::write(p, 1, 31, b0);
(ghost r1, ghost r2) = Block::share(b0, full(b0) / 2);
'''

# Two simultaneous read borrows through two shares, then unshare.
READ_BOTH = '''fn readBoth(p: Addr<Int>, ghost b: Block<Int>) -> (Int, ghost Block<Int>)
    [{ affirm base(b) = p; affirm whole(b); affirm cap(b) = 2; affirm count(b) = 2; affirm filled(b, 0) = true; affirm filled(b, 1) = true; }]
    [{ affirm base(return.1) = p; affirm whole(return.1); affirm cap(return.1) = 2; affirm count(return.1) = 2; affirm filled(return.1, 0) = true; affirm filled(return.1, 1) = true; }]
{
    (ghost r1, ghost r2) = Block::share(b, full(b) / 2);
    x = Addr::getRef(p, 0, r1);
    y = Addr::getRef(p, 1, r2);
    s = *x +| *y;
    return (s, ghost Block::unshare(r2, r1));
};
(p, ghost b) = Addr::alloc(2);
ghost b = Addr::write(p, 0, 11, b);
ghost b = Addr::write(p, 1, 31, b);
(s, ghost b) = readBoth(p, ghost b);
ghost b = Addr::dropRange(p, 0, 2, b);
return s +| Addr::free(p, b);
'''

SPLIT_FILLED4 = '''fn filled4() -> (Addr<Int>, ghost Block<Int>)
    [{ }]
    [{ affirm base(return.1) = return.0; affirm whole(return.1); affirm cap(return.1) = 4; affirm count(return.1) = 4; affirm forall j in 0..4: filled(return.1, j) = true; }]
{
    (p, ghost blk) = Addr::alloc(4);
    i = 0;
    while i < 4 [{
        affirm i >= 0; affirm i <= 4;
        affirm base(blk) = p; affirm whole(blk); affirm cap(blk) = 4; affirm count(blk) = i;
        affirm forall j in 0..i: filled(blk, j) = true;
        affirm forall j in i..4: filled(blk, j) = false;
    }] shrinks 4 - i {
        ghost blk = Addr::write(p, i, (i + 1) * 10, blk);
        i = i + 1;
    };
    return (p, ghost blk);
};
fn probe(p: Addr<Int>, ghost b: Block<Int>) -> (Int, ghost Block<Int>)
    [{ affirm base(b) = p; affirm whole(b); affirm cap(b) = 4; affirm count(b) = 4; affirm forall j in 0..4: filled(b, j) = true; }]
    [{ affirm base(return.1) = p; affirm whole(return.1); affirm cap(return.1) = 4; affirm count(return.1) = 4; affirm forall j in 0..4: filled(return.1, j) = true; }]
{
    (ghost lo, ghost hi) = Block::split(b, 2);
    upper = Addr::offset(p, 2);
'''

SPLIT_MAIN = '''(p, ghost b) = filled4();
(x, ghost b) = probe(p, ghost b);
ghost b = Addr::dropRange(p, 0, 4, b);
return x +| Addr::free(p, b);
'''

REWRITE_FIRST = '''fn rewriteFirst(p: Addr<Int>, ghost lo: Block<Int>) -> ghost Block<Int>
    [{ affirm base(lo) = p; affirm cap(lo) = 2; affirm frac(lo) = full(lo); affirm forall j in 0..2: filled(lo, j) = true; }]
    [{
        affirm base(return) = p; affirm cap(return) = 2; affirm count(return) = count(lo); affirm origin(return) = origin(lo);
        affirm start(return) = start(lo); affirm frac(return) = frac(lo); affirm forall j in 0..2: filled(return, j) = true;
    }]
{
    ghost lo = Addr::dropValue(p, 0, lo);
    return Addr::write(p, 0, 7, lo);
};
'''

# Issue n unit read fractions one at a time; `acc` holds the readers' total.
INDUCTION = '''fn issueReaders(p: Addr<Int>, ghost b: Block<Int>, n: Int) -> ghost Block<Int>
    [{
        affirm base(b) = p; affirm cap(b) = 1; affirm whole(b); affirm count(b) = 1;
        affirm filled(b, 0) = true; affirm n >= 1;BOUND
    }]
    [{ affirm base(return) = p; affirm cap(return) = 1; affirm whole(return); affirm count(return) = 1; affirm filled(return, 0) = true; }]
{
    define o = origin(b);
    define s = start(b);
    (ghost acc, ghost rest) = Block::share(b, 1);
    i = 1;
    while i < n [{
        affirm i >= 1; affirm i <= n;
        affirm base(acc) = p; affirm base(rest) = p; affirm origin(acc) = o; affirm origin(rest) = o;
        affirm start(acc) = s; affirm start(rest) = s; affirm cap(acc) = 1; affirm cap(rest) = 1;
        affirm count(acc) = 1; affirm count(rest) = 1; affirm filled(acc, 0) = true; affirm filled(rest, 0) = true;
        affirm frac(acc) = i; affirm frac(rest) = full(rest) - i;
    }] shrinks n - i {
        (ghost one, ghost rest) = Block::share(rest, 1);
        ghost acc = Block::unshare(acc, one);
        i = i + 1;
    };
    return Block::unshare(acc, rest);
};
(p, ghost b) = Addr::alloc(1);
ghost b = Addr::write(p, 0, 5, b);
ghost b = issueReaders(p, ghost b, 3);
ghost b = Addr::dropValue(p, 0, b);
return Addr::free(p, b);
'''

RETURN_RIGHT_PRE = '''[{ affirm base(*f) = base(r); affirm origin(*f) = origin(r); affirm start(*f) = start(r); affirm cap(*f) = cap(r);
       affirm frac(*f) > 0; affirm frac(r) > 0; affirm frac(*f) + frac(r) <= full(*f); }]
    [{ affirm base(*f) = old(base(*f)); affirm frac(*f) = old(frac(*f)) + frac(r); }]'''

FREE_BOTH = '''fn freeBoth(p: Addr<Int>, ghost a: Block<Int>, ghost b: Block<Int>) -> Int
    [{ affirm base(a) = p; affirm base(b) = p; affirm origin(a) = origin(b); affirm start(a) = start(b); affirm start(a) = 0;
       affirm cap(a) = cap(b); affirm cap(a) = 1; affirm cap(a) = extent(origin(a)); affirm frac(a) > 0; affirm frac(b) > 0;
       affirm frac(a) + frac(b) = full(a); affirm count(a) = 1; affirm filled(a, 0) = true; }]
    [{ }]
{
    ghost m = Block::unshare(a, b);
    ghost fb = Addr::dropValue(p, 0, m);
    return Addr::free(p, fb);
};
(p, ghost b0) = Addr::alloc(1);
ghost b1 = Addr::write(p, 0, 5, b0);
(ghost s1, ghost s2) = Block::share(b1, 1);
'''

# A ghost helper that takes the right and returns (permission, Int).
ROUND_TRIP = '''ghost fn returnRight(f: Block<Int>, r: Block<Int>) -> (Block<Int>, Int)
    [{ affirm base(f) = base(r); affirm origin(f) = origin(r); affirm start(f) = start(r); affirm cap(f) = cap(r);
       affirm frac(f) > 0; affirm frac(r) > 0; affirm frac(f) + frac(r) <= full(f); }]
    [{ affirm base(return.0) = base(f); affirm origin(return.0) = origin(f); affirm start(return.0) = start(f);
       affirm frac(return.0) = frac(f) + frac(r); affirm cap(return.0) = cap(f);
       affirm count(return.0) = count(f); affirm forall j in 0..cap(f): filled(return.0, j) = filled(f, j); }]
{
    return (Block::unshare(f, r), 0);
};
fn roundTrip(p: Addr<Int>, ghost b: Block<Int>) -> (Int, ghost Block<Int>)
    [{ affirm base(b) = p; affirm whole(b); affirm cap(b) = 1; affirm count(b) = 1; affirm filled(b, 0) = true; }]
    [{ affirm base(return.1) = p; affirm whole(return.1); affirm cap(return.1) = 1; affirm count(return.1) = 1; affirm filled(return.1, 0) = true; }]
{
    (ghost s1, ghost s2) = Block::share(b, 1);
    x = Addr::get(p, 0, s1);
    (ghost merged, ghost z) = returnRight(s2, s1);
    ghost merged = Addr::dropValue(p, 0, merged);
    ghost merged = Addr::write(p, 0, 9, merged);
    return (x, ghost merged);
};
(p, ghost b) = Addr::alloc(1);
ghost b = Addr::write(p, 0, 5, b);
(x, ghost b) = roundTrip(p, ghost b);
ghost b = Addr::dropValue(p, 0, b);
return x +| Addr::free(p, b);
'''

CELL_ROUND_TRIP = '''import std::cell { RawCell, CellPerm };
ghost fn returnRight(f: CellPerm<Int>, r: CellPerm<Int>) -> (CellPerm<Int>, Int)
    [{ affirm cellId(f) = cellId(r); affirm frac(f) > 0; affirm frac(r) > 0; affirm frac(f) + frac(r) <= full(f); }]
    [{ affirm cellId(return.0) = cellId(f); affirm frac(return.0) = frac(f) + frac(r); affirm full(return.0) = full(f); affirm at(return.0) === at(f); }]
{
    return (CellPerm::unshare(f, r), 0);
};
(c, ghost p) = RawCell::new(10);
(ghost f, ghost r) = p.share(1);
affirm frac(f) = 1;
affirm frac(r) = full(p) - 1;
affirm cellId(r) = cellId(c);
y = c.get(&r);
(ghost f, ghost z) = returnRight(f, r);
affirm frac(f) = full(f);
(old, ghost f) = c.replace(99, ghost f);
return y + old + c.intoInner(ghost f);
'''

MINT_WHILE_SHARED = '''fn mintWhileShared(p: Addr<Int>, ghost b: Block<Int>) -> (Int, ghost Block<Int>)
    [{ affirm base(b) = p; affirm whole(b); affirm cap(b) = 1; affirm count(b) = 1; affirm filled(b, 0) = true; }]
    [{ affirm base(return.1) = p; affirm whole(return.1); affirm cap(return.1) = 1; affirm count(return.1) = 1; affirm filled(return.1, 0) = true; }]
{
    (ghost r1, ghost r2) = Block::share(b, 1);
    ghost minted = Block::assumeRaw(p, 1);
    ghost minted = Addr::write(p, 0, 9, minted);
    x = Addr::get(p, 0, r1);
    ghost minted = Addr::dropValue(p, 0, minted);
    z = Block::retire(minted);
    return (x +| z, ghost Block::unshare(r1, r2));
};
(p, ghost b) = Addr::alloc(1);
ghost b = Addr::write(p, 0, 5, b);
(x, ghost b) = mintWhileShared(p, ghost b);
ghost b = Addr::dropValue(p, 0, b);
return x +| Addr::free(p, b);
'''

WITNESS_MODULE = '''ghost linear struct ReadRight { k: Int, i: Int };
impl ReadRight {
    ghost fn returnRight(self: Self) -> Int {
        ReadRight { k: a, i: b } = self;
        return 0;
    };
};
ghost fn mintTwice(k: Int, i: Int) -> (ReadRight, ReadRight)
    [{ }]
    [{ affirm return.0.k = return.1.k; affirm return.0.i = return.1.i; }]
{
    return (ReadRight { k: k, i: i }, ReadRight { k: k, i: i });
};
'''


def pkg(main):
    return {'app/package.tersus': '', 'app/w/w.tersus': WITNESS_MODULE, 'app/main.tersus': main}


# (name, group, command, files or source, expected rc, expected output substrings)
# rc 0 = accepted. Substrings are matched against stdout + stderr.
PROBES = [
    # Probe 1: two simultaneous read shares, either return order, and refusal of
    # an exclusive write or borrow while a share-derived borrow is live.
    ('p1_block_two_reads_unshare_r2_r1', 1, 'check', READ_BOTH, 0, ['OK']),
    ('p1_block_two_reads_unshare_r1_r2', 1, 'check', READ_BOTH.replace('unshare(r2, r1)', 'unshare(r1, r2)'), 0, ['OK']),
    ('p1_cell_two_reads_unshare_p2_p1', 1, 'check', CELL + '''(c, ghost p) = RawCell::new(10);
(ghost p1, ghost p2) = p.share(full(p) / 2);
r1 = c.borrow(&p1);
r2 = c.borrow(&p2);
sum = *r1 + *r2;
ghost p = CellPerm::unshare(p2, p1);
return c.intoInner(ghost p) + sum;
''', 0, ['OK']),
    ('p1_cell_two_reads_unshare_p1_p2', 1, 'check', CELL + '''(c, ghost p) = RawCell::new(10);
(ghost p1, ghost p2) = p.share(full(p) / 2);
r1 = c.borrow(&p1);
r2 = c.borrow(&p2);
sum = *r1 + *r2;
ghost p = CellPerm::unshare(p1, p2);
return c.intoInner(ghost p) + sum;
''', 0, ['OK']),
    ('p1_block_write_while_share_borrowed', 1, 'check', FILLED2 + '''x = Addr::getRef(p, 0, r1);
ghost b = Block::unshare(r2, r1);
ghost b = Addr::dropValue(p, 0, b);
ghost b = Addr::write(p, 0, 99, b);
s = *x;
ghost b = Addr::dropRange(p, 0, 2, b);
return s + Addr::free(p, b);
''', 1, ['Move error', 'b is borrowed by x, so it cannot be moved while that borrow is live']),
    ('p1_cell_borrowmut_while_share_borrowed', 1, 'check', CELL + '''(c, ghost p) = RawCell::new(10);
(ghost p1, ghost p2) = p.share(1);
r1 = c.borrow(&p1);
ghost p = CellPerm::unshare(p2, p1);
mr = c.borrowMut(&mut p);
*mr = 99;
s = *r1;
return s + c.intoInner(ghost p);
''', 1, ['Move error', 'p1 is borrowed by r1, so it cannot be moved while that borrow is live',
          'c is borrowed by r1, so it cannot be changed through another reference while that borrow is live']),
    # Probe 2: the fixed fractional ceiling.
    ('p2_full_is_2_pow_30', 2, 'check', CELL + '''(p, ghost b) = Addr::alloc(1);
affirm full(b) = 1073741824;
(c, ghost q) = RawCell::new(1);
affirm full(q) = 1073741824;
return Addr::free(p, b) + c.intoInner(ghost q);
''', 0, ['OK']),
    ('p2_block_frac_1_cannot_split', 2, 'check', '''(p, ghost b) = Addr::alloc(1);
(ghost big, ghost one) = Block::share(b, full(b) - 1);
affirm frac(one) = 1;
(ghost x, ghost y) = Block::share(one, 1);
ghost one = Block::unshare(x, y);
ghost b = Block::unshare(big, one);
return Addr::free(p, b);
''', 1, ['Validation failed: Could not prove: k < frac(b)']),
    ('p2_cell_frac_1_cannot_split', 2, 'check', CELL + '''(c, ghost p) = RawCell::new(1);
(ghost big, ghost one) = p.share(full(p) - 1);
affirm frac(one) = 1;
(ghost x, ghost y) = one.share(1);
ghost one = CellPerm::unshare(x, y);
ghost p = CellPerm::unshare(big, one);
return c.intoInner(ghost p);
''', 1, ['Validation failed: Could not prove: k < frac(self)']),
    ('p2_induction_unbounded_n', 2, 'check', INDUCTION.replace('BOUND', ''), 1,
     ['Validation failed: Could not prove: k < frac(b) (in issueReaders)']),
    ('p2_induction_n_lt_2_pow_30', 2, 'check', INDUCTION.replace('BOUND', ' affirm n < 1073741824;'), 0, ['OK']),
    ('p2_induction_n_le_2_pow_30', 2, 'check', INDUCTION.replace('BOUND', ' affirm n <= 1073741824;'), 1,
     ['Validation failed: Could not prove: k < frac(b) (in issueReaders)']),

    # Probe 3: can a shared borrow outlive moving its ghost permission into a
    # helper that returns Int (the shape of returnRight(&mut f, r))?
    ('p3_ghost_fn_returnright_mut_ref', 3, 'check', '''ghost fn returnRight(f: &mut Block<Int>, r: Block<Int>) -> Int
    ''' + RETURN_RIGHT_PRE + '''
{
    *f = Block::unshare(*f, r);
    return 0;
};
return 0;
''', 1, ['Type error: a ghost function cannot write through a mutable reference']),
    ('p3_runtime_fn_returnright_mut_ref', 3, 'check', '''fn returnRight(ghost f: &mut Block<Int>, ghost r: Block<Int>) -> Int writes(f)
    ''' + RETURN_RIGHT_PRE + '''
{
    *f = Block::unshare(*f, r);
    return 0;
};
return 0;
''', 1, ['Type error: a ghost value cannot be written through a runtime reference']),
    ('p3_runtime_int_helper_consumes_borrowed_share', 3, 'check', FREE_BOTH + '''refVal = Addr::getRef(p, 0, s1);
d = freeBoth(p, ghost s1, ghost s2);
return *refVal + d;
''', 1, ['Move error', 's1 is borrowed by refVal, so it cannot be moved while that borrow is live']),
    ('p3_runtime_int_helper_control', 3, 'check', FREE_BOTH + '''d = freeBoth(p, ghost s1, ghost s2);
return d;
''', 0, ['OK']),
    ('p3_ghost_tuple_helper_moves_borrowed_share', 3, 'check', ROUND_TRIP.replace(
        '    x = Addr::get(p, 0, s1);', '    refVal = Addr::getRef(p, 0, s1);').replace(
        '    return (x, ghost merged);', '    x = *refVal;\n    return (x, ghost merged);'),
     1, ['Move error', 'in roundTrip', 'merged is borrowed by refVal, so it cannot be moved while that borrow is live']),
    ('p3_ghost_tuple_helper_control', 3, 'check', ROUND_TRIP, 0, ['OK']),
    ('p3_cell_ghost_tuple_helper_then_replace', 3, 'check', CELL_ROUND_TRIP.replace('y = c.get(&r);', 'x = c.borrow(&r);').replace(
        'return y + old', 'y = *x;\nreturn y + old'),
     1, ['Move error', 'f is borrowed by x, so it cannot be moved while that borrow is live']),
    ('p3_cell_ghost_tuple_helper_control', 3, 'check', CELL_ROUND_TRIP, 0, ['OK']),
    ('p3_ghost_int_sink_drops_right', 3, 'check', CELL + '''ghost fn sink(r: CellPerm<Int>) -> Int { return 0; };
(c, ghost p) = RawCell::new(10);
(ghost p1, ghost p2) = p.share(1);
z = sink(p1);
return c.intoInner(ghost p2);
''', 1, ['Move error', 'r is a value of a linear type that is not used']),

    # Probe 4: RawCell placement, split ranges and trusted mints.
    ('p4_rawcell_inline_move_while_borrowed', 4, 'check', CELL + '''struct Holder { pub cell: RawCell<Int> };
(c, ghost p) = RawCell::new(20);
r = c.borrow(&p);
h = Holder { cell: c };
v = *r;
Holder { cell: c2 } = h;
return v + c2.intoInner(ghost p);
''', 1, ['Move error', 'c is borrowed by r, so it cannot be moved while that borrow is live']),
    ('p4_rawcell_inline_move_after_borrow', 4, 'check', CELL + '''struct Holder { pub cell: RawCell<Int> };
(c, ghost p) = RawCell::new(20);
r = c.borrow(&p);
v = *r;
h = Holder { cell: c };
Holder { cell: c2 } = h;
return v + c2.intoInner(ghost p);
''', 0, ['OK']),
    ('p4_rawcell_perm_move_while_bound_from_self_perm', 4, 'check', CELL + '''(c, ghost p) = RawCell::new(20);
r = c.borrow(&p);
(old, ghost p) = c.replace(5, ghost p);
v = *r;
return v + old + c.intoInner(ghost p);
''', 1, ['Move error', 'p is borrowed by r, so it cannot be moved while that borrow is live']),
    ('p4_split_lower_right_reads_upper_half', 4, 'check', SPLIT_FILLED4 + '''    x = Addr::get(p, 2, lo);
    return (x, ghost Block::join(lo, hi));
};
''' + SPLIT_MAIN, 1, ['Validation failed: Could not prove: i < cap(b) (in probe)']),
    ('p4_split_disjoint_write_lower_read_upper', 4, 'check', REWRITE_FIRST + SPLIT_FILLED4 + '''    y = Addr::getRef(upper, 0, hi);
    ghost lo = rewriteFirst(p, ghost lo);
    x = *y;
    return (x, ghost Block::join(lo, hi));
};
''' + SPLIT_MAIN, 0, ['OK']),
    ('p4_assume_raw_check_accepts_mint_while_shared', 4, 'check', MINT_WHILE_SHARED, 0, ['OK']),
    ('p4_assume_raw_flagged_by_assumptions', 4, 'assumptions', MINT_WHILE_SHARED, 0, ['Block::assumeRaw']),
    ('p4_share_only_has_no_assumptions', 4, 'assumptions', READ_BOTH, 0, ['No assumptions']),
    # Probe 5: an ID-only ghost linear witness is forgeable in its own module.
    ('p5_id_only_witness_minted_twice_in_module', 5, 'check', pkg('''import app::w::w { ReadRight, mintTwice };
(ghost a, ghost b) = mintTwice(1, 7);
ghost z1 = a.returnRight();
ghost z2 = b.returnRight();
return 0;
'''), 0, ['OK']),
    ('p5_id_only_witness_private_outside_module', 5, 'check', pkg('''import app::w::w { ReadRight };
ghost a = ReadRight { k: 1, i: 7 };
ghost z1 = a.returnRight();
return 0;
'''), 1, ['cannot construct app$w$w$ReadRight because field k is private']),
]


def run_probe(compiler, probe):
    name, _group, command, body, _rc, _subs = probe
    with tempfile.TemporaryDirectory(prefix=f'd0c-{name}-') as tmp:
        files = body if isinstance(body, dict) else {'probe.tersus': body}
        for rel, text in files.items():
            path = Path(tmp) / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        entry = 'app/main.tersus' if isinstance(body, dict) else 'probe.tersus'
        env = dict(os.environ, TERSUS_VAL_WORKERS='1')
        env.setdefault('TERSUS_ROOT', str(ROOT))
        proc = subprocess.run([compiler, command, entry], cwd=tmp, env=env,
                              capture_output=True, text=True, timeout=900)
        return proc.returncode, (proc.stdout + proc.stderr).replace(tmp, '<tmp>')


def run_probes(compiler, show=False, only=None):
    probes = [p for p in PROBES if not only or p[0] in only]
    jobs = max(1, int(os.environ.get('TERSUS_VAL_WORKERS', '4')))
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        results = list(pool.map(lambda p: run_probe(compiler, p), probes))
    failures = []
    for probe, (rc, out) in zip(probes, results):
        name, group, command, _body, want_rc, subs = probe
        ok = (rc == 0) == (want_rc == 0) and all(s in out for s in subs)
        verdict = 'accepted' if rc == 0 else 'refused'
        first = next((line for line in out.splitlines() if line.strip()), '')
        print(f'[probe {group}] {name}: {command} {verdict} ({"as expected" if ok else "UNEXPECTED"}): {first}')
        if show:
            print(out)
        if not ok:
            failures.append(f'{name}: rc={rc} want={"0" if want_rc == 0 else "nonzero"} {subs}\n{out}')
    if failures:
        raise AssertionError('compiler probes changed:\n' + '\n'.join(failures))


# ---------------------------------------------------------------------------
# Part B: executable model of the proposed lending rule
# ---------------------------------------------------------------------------


class Refused(Exception):
    """The proposed checker rejects the operation."""


class Violation(Exception):
    """The safety oracle observed an unsound access."""


# Each mutant weakens exactly one rule; some scenario must expose it.
MUTANTS = {
    'return_while_borrowed',   # transferGhostPermLoans: loan moves to the unit result
    'thaw_nonempty',           # thaw ignores the outstanding set
    'count_outstanding',       # outstanding as a counter, not a set of identities
    'no_generation',           # freeze key omits the fresh generation
    'no_range',                # Block key omits (start, count)
    'cell_unpinned',           # CellPerm borrow not tied to &'v RawCell<T>
    'snapshot_borrow',         # borrow from old(right) or a collection lookup
    'snapshot_restore',        # restore a descriptive Frozen snapshot as the owner
    'nested_shares_parent',    # freezing a ReadRight leaves the right usable
    'forgeable_right',         # ID-only witness constructible in its module
    'bounded_ids',             # proof IDs wrap at a small cap
}


class Token:
    """A linear value; each operation consumes it at most once."""

    def __init__(self, kind, **fields):
        self.kind = kind
        self.alive = True
        self.__dict__.update(fields)

    def take(self, kind=None):
        if kind and self.kind != kind:
            raise Refused(f'expected {kind}, got {self.kind}')
        if not self.alive:
            raise Refused(f'{self.kind} was already consumed')
        self.alive = False
        return self


class Snapshot:
    """A copyable description (old(x) or a mathematical-map lookup). Owns nothing."""

    def __init__(self, token):
        self.kind = 'Snapshot'
        self.of = dict(token.__dict__)
        self.alive = True


class World:
    def __init__(self, mutants=(), id_cap=8):
        unknown = set(mutants) - MUTANTS
        if unknown:
            raise ValueError(unknown)
        self.m = frozenset(mutants)
        self.ids = itertools.count(1)  # unbounded mathematical Int
        self.id_cap = id_cap
        self.allocs = {}
        self.cells = {}
        self.borrows = []
        self.trusted = []  # Block::assumeRaw / assumeShared mints (what `assumptions` reports)

    def fresh(self):
        i = next(self.ids)
        return i % self.id_cap if 'bounded_ids' in self.m else i

    # Resources ---------------------------------------------------------
    def alloc(self, n, value=0):
        origin = self.fresh()
        self.allocs[origin] = {'vals': [value] * n, 'freed': False}
        return Token('Block', origin=origin, region=0, start=0, count=n, T='Int')

    def assume_raw(self, block):
        self.trusted.append(('Block::assumeRaw', block.origin))
        return Token('Block', origin=block.origin, region=block.region, start=block.start, count=block.count, T=block.T)

    def split(self, block, k):
        b = block.take('Block')
        if not 0 < k < b.count:
            raise Refused('split point outside the block')
        lo = Token('Block', origin=b.origin, region=b.region, start=b.start, count=k, T=b.T)
        hi = Token('Block', origin=b.origin, region=b.region, start=b.start + k, count=b.count - k, T=b.T)
        return lo, hi

    def join(self, lo, hi):
        if lo.start + lo.count != hi.start or lo.origin != hi.origin:
            raise Refused('blocks are not adjacent')
        lo.take('Block'), hi.take('Block')
        return Token('Block', origin=lo.origin, region=lo.region, start=lo.start, count=lo.count + hi.count, T=lo.T)

    def new_cell(self, value):
        cid = self.fresh()
        self.cells[cid] = {'value': value, 'location': 0}
        return cid, Token('CellPerm', cellId=cid, T='Int')

    def move_cell(self, cid):
        """Move an inline RawCell<T> to a new address."""
        if 'cell_unpinned' not in self.m and any(b['live'] and b.get('cell') == cid for b in self.borrows):
            raise Refused('RawCell is borrowed through a read right; it cannot move')
        self.cells[cid]['location'] += 1

    # Exclusive access (requires the unfrozen owner) ---------------------
    def _exclusive(self, tok, slots):
        tok_alive = tok.alive
        if not tok_alive:
            raise Refused(f'{tok.kind} is not held (frozen or consumed)')
        for b in self.borrows:
            if b['live'] and b['slots'] & slots:
                raise Violation(f'exclusive access to {sorted(slots)} while a read borrow is live')

    def write(self, block, index, value):
        if block.kind != 'Block':
            raise Refused('Addr::getMut needs a Block<T>, not ' + block.kind)
        if not block.start <= index < block.start + block.count:
            raise Refused('index outside the block range')
        self._exclusive(block, {(block.origin, index)})
        self.allocs[block.origin]['vals'][index] = value

    def free(self, block):
        a = self.allocs[block.origin]
        if block.kind != 'Block' or (block.start, block.count) != (0, len(a['vals'])):
            raise Refused('free needs the whole allocation')
        self._exclusive(block, {(block.origin, j) for j in range(block.count)})
        block.take('Block')
        a['freed'] = True

    def cell_write(self, perm, value):
        if perm.kind != 'CellPerm':
            raise Refused('borrowMut needs a CellPerm<T>, not ' + perm.kind)
        self._exclusive(perm, {('cell', perm.cellId)})
        self.cells[perm.cellId]['value'] = value

    # The proposed rule ---------------------------------------------------
    def key_of(self, p):
        gen = None if 'no_generation' in self.m else self.fresh()
        if p.kind == 'Block':
            rng = None if 'no_range' in self.m else (p.start, p.count)
            return ('Block', p.origin, p.region, rng, p.T, gen)
        if p.kind == 'CellPerm':
            return ('CellPerm', p.cellId, p.T, gen)
        if p.kind == 'ReadRight':
            return ('ReadRight', p.key, p.i, gen)  # nested key k' = (k0, i0)
        raise Refused('cannot freeze ' + p.kind)

    def freeze(self, p):
        if p.kind == 'Block':
            a = self.allocs[p.origin]
            if a['freed']:
                raise Refused('freeze needs a live allocation')
        if p.kind == 'ReadRight' and 'nested_shares_parent' in self.m:
            if not p.alive:
                raise Refused('ReadRight was already consumed')
            held = p  # mutant: the right stays usable outside the Frozen
        else:
            held = p.take()
        return Token('Frozen', key=self.key_of(p), P=held, outstanding=set(), n=0, snapshot=False)

    def issue(self, frozen):
        if not frozen.alive:
            raise Refused('Frozen is not held')
        i = self.fresh()
        frozen.outstanding.add(i)
        frozen.n += 1
        return Token('ReadRight', key=frozen.key, i=i, P=frozen.P)

    @staticmethod
    def snapshot_frozen(frozen):
        """old(frozen): a descriptive copy that owns nothing."""
        return Token('Frozen', key=frozen.key, P=frozen.P, outstanding=set(frozen.outstanding),
                     n=frozen.n, snapshot=True)

    def forge_right(self, frozen, i):
        """Construct a ReadRight from IDs alone (what an ID-only library witness allows)."""
        if 'forgeable_right' not in self.m:
            raise Refused('ReadRight has no constructor; only issue creates one')
        return Token('ReadRight', key=frozen.key, i=i, P=frozen.P)

    def root_of(self, right):
        p = right.P
        while p.kind == 'ReadRight':
            p = p.P
        return p

    def borrow(self, right, view, index=None):
        if isinstance(right, Snapshot):
            if 'snapshot_borrow' not in self.m:
                raise Refused('borrow needs an owned ReadRight, not old(...) or a lookup')
            right = Token('ReadRight', **{k: v for k, v in right.of.items() if k not in ('kind', 'alive')})
        if right.kind != 'ReadRight' or not right.alive:
            raise Refused('borrow needs a live ReadRight')
        root = self.root_of(right)
        b = {'right': right, 'live': True}
        if root.kind == 'Block':
            if view != ('Addr', root.origin):
                raise Refused('view does not match the right')
            lo, hi = (0, len(self.allocs[root.origin]['vals'])) if 'no_range' in self.m else (root.start, root.start + root.count)
            if not lo <= index < hi:
                raise Refused('index outside the frozen (start, count) range')
            b.update(slots={(root.origin, index)}, read=lambda: self._read_slot(root.origin, index))
            b['value'] = self.allocs[root.origin]['vals'][index]
        else:
            if view != ('RawCell', root.cellId):
                raise Refused("CellPerm borrow needs &'v RawCell<T> for the same cell")
            cid = root.cellId
            loc = self.cells[cid]['location']
            b.update(slots={('cell', cid)}, cell=cid, loc=loc, value=self.cells[cid]['value'],
                     read=lambda: self._read_cell(cid, loc))
        self.borrows.append(b)
        return b

    def _read_slot(self, origin, index):
        a = self.allocs[origin]
        if a['freed']:
            raise Violation('read after free')
        return a['vals'][index]

    def _read_cell(self, cid, loc):
        c = self.cells[cid]
        if c['location'] != loc:
            raise Violation('read through a borrow of a moved RawCell')
        return c['value']

    def read(self, b):
        if not b['live']:
            raise Violation('read through an ended borrow')
        v = b['read']()
        if v != b['value']:
            raise Violation('shared borrow observed a write')
        return v

    @staticmethod
    def end(b):
        b['live'] = False

    def return_right(self, frozen, right):
        if not frozen.alive or frozen.snapshot:
            raise Refused('returnRight needs the owned Frozen')
        if right.kind != 'ReadRight' or not right.alive:
            raise Refused('ReadRight was already consumed')
        if right.key != frozen.key:
            raise Refused('ReadRight belongs to a different freeze')
        if 'count_outstanding' in self.m:
            if frozen.n == 0:
                raise Refused('nothing outstanding')
        elif right.i not in frozen.outstanding:
            raise Refused('ReadRight is not outstanding')
        if 'return_while_borrowed' not in self.m and any(b['live'] and b['right'] is right for b in self.borrows):
            raise Refused('a borrow through this ReadRight is still live')
        right.take()
        frozen.outstanding.discard(right.i)
        frozen.n -= 1

    def thaw(self, frozen):
        if not frozen.alive:
            raise Refused('Frozen was already consumed')
        if frozen.snapshot and 'snapshot_restore' not in self.m:
            raise Refused('a snapshot of Frozen owns nothing')
        empty = frozen.n == 0 if 'count_outstanding' in self.m else not frozen.outstanding
        if not empty and 'thaw_nonempty' not in self.m:
            raise Refused('outstanding read rights remain')
        frozen.take()
        p = frozen.P
        p.alive = True  # the original permission comes back
        return p


class LocalInvariant:
    """Exclusive, non-reentrant local opening that owns its state between openings."""

    def __init__(self, state):
        self.state = state
        self.open = False

    def opening(self):
        if self.open:
            raise Refused('local invariant is already open')
        self.open = True
        return self.state

    def close(self, state):
        if not self.open:
            raise Refused('local invariant is not open')
        self.state = state
        self.open = False


# Scenarios -----------------------------------------------------------------
# Under the proposed rule each scenario returns the refusal it hits. If the bad
# step is accepted (as it is under the scenario's mutant), the scenario keeps
# going as an attacker would, and the safety oracle must raise Violation.


class Accepted(Exception):
    """A step that must be refused was accepted."""


def attempt(fn, *args):
    """Return (refusal message, None) or (None, result)."""
    try:
        return None, fn(*args)
    except Refused as exc:
        return str(exc), None


def must_refuse(fn, *args):
    msg, _ = attempt(fn, *args)
    if msg is None:
        raise Accepted(fn.__name__)
    return msg


def exploit_write(w, owner, b, write=None):
    """Use regained exclusive access, then read through the surviving borrow."""
    (write or (lambda: w.write(owner, 0, 9)))()
    w.read(b)
    raise AssertionError('oracle missed an unsound access')


def sc_return_while_borrowed(w):
    blk = w.alloc(1, 5)
    f = w.freeze(blk)
    r = w.issue(f)
    b = w.borrow(r, ('Addr', blk.origin), 0)
    msg, _ = attempt(w.return_right, f, r)
    if msg is None:
        exploit_write(w, w.thaw(f), b)
    must_refuse(w.thaw, f)
    w.read(b)
    return msg


def sc_premature_thaw(w):
    blk = w.alloc(1, 5)
    f = w.freeze(blk)
    r = w.issue(f)
    b = w.borrow(r, ('Addr', blk.origin), 0)
    msg, owner = attempt(w.thaw, f)
    if msg is None:
        exploit_write(w, owner, b)
    w.read(b)
    return msg


def sc_getmut_while_frozen(w):
    blk = w.alloc(1, 5)
    f = w.freeze(blk)
    r = w.issue(f)
    b = w.borrow(r, ('Addr', blk.origin), 0)
    msg = must_refuse(w.write, blk, 0, 9)  # the original Block is held by the Frozen owner
    must_refuse(w.write, f, 0, 9)          # and a Frozen owner is not a Block
    w.read(b)
    return msg


def sc_duplicate_return(w):
    blk = w.alloc(1, 5)
    f = w.freeze(blk)
    r1, r2 = w.issue(f), w.issue(f)
    b2 = w.borrow(r2, ('Addr', blk.origin), 0)
    w.return_right(f, r1)
    msg = must_refuse(w.return_right, f, r1)  # the same linear value twice
    # An ID-equal duplicate (what a counter cannot tell apart from r2).
    dup = Token('ReadRight', key=r1.key, i=r1.i, P=r1.P)
    msg2, _ = attempt(w.return_right, f, dup)
    if msg2 is None:
        exploit_write(w, w.thaw(f), b2)
    w.read(b2)
    return f'{msg}; {msg2}'


def sc_stale_generation(w):
    blk = w.alloc(1, 5)
    f1 = w.freeze(blk)
    r1 = w.issue(f1)
    stale = Token('ReadRight', key=r1.key, i=r1.i, P=r1.P)  # an ID-equal copy kept across thaw
    w.return_right(f1, r1)
    blk = w.thaw(f1)
    f2 = w.freeze(blk)
    r2 = w.issue(f2)
    b2 = w.borrow(r2, ('Addr', blk.origin), 0)
    stale.i = r2.i  # same reader identity; only the freeze generation differs
    msg, _ = attempt(w.return_right, f2, stale)
    if msg is None:
        exploit_write(w, w.thaw(f2), b2)
    w.read(b2)
    return msg


def sc_upper_half_read(w):
    blk = w.alloc(4, 5)
    lo, hi = w.split(blk, 2)
    f = w.freeze(lo)
    r = w.issue(f)
    msg, b = attempt(w.borrow, r, ('Addr', blk.origin), 2)
    if msg is None:
        exploit_write(w, hi, b, lambda: w.write(hi, 2, 9))
    w.write(hi, 2, 9)  # the upper half stays exclusively writable
    return msg


def sc_inline_rawcell_move(w):
    cid, perm = w.new_cell(10)
    f = w.freeze(perm)
    r = w.issue(f)
    b = w.borrow(r, ('RawCell', cid))
    msg, _ = attempt(w.move_cell, cid)
    w.read(b)
    if msg is None:
        raise AssertionError('oracle missed a read through a moved RawCell')
    return msg


def sc_snapshot_borrow(w):
    blk = w.alloc(1, 5)
    f = w.freeze(blk)
    r = w.issue(f)
    registry = {7: Snapshot(r)}  # mathematical map: reader -> description of its right
    msg = None
    for desc in (Snapshot(r), registry[7]):  # old(right), then a collection lookup
        msg, b = attempt(w.borrow, desc, ('Addr', blk.origin), 0)
        if msg is None:
            w.return_right(f, r)  # the real right goes home; the snapshot loan stays
            exploit_write(w, w.thaw(f), b)
    return msg


def sc_restore_old_snapshot(w):
    blk = w.alloc(1, 5)
    inv = LocalInvariant({'frozen': w.freeze(blk)})
    st = inv.opening()
    before = w.snapshot_frozen(st['frozen'])  # old(state.frozen), outstanding = ∅
    r = w.issue(st['frozen'])
    inv.close(st)
    b = w.borrow(r, ('Addr', blk.origin), 0)
    st = inv.opening()
    msg, owner = attempt(w.thaw, before)
    if msg is None:
        exploit_write(w, owner, b)
    must_refuse(w.return_right, before, r)
    inv.close(st)
    w.read(b)
    return msg


def sc_forged_witness(w):
    blk = w.alloc(1, 5)
    f = w.freeze(blk)
    r = w.issue(f)
    b = w.borrow(r, ('Addr', blk.origin), 0)
    msg, fake = attempt(w.forge_right, f, r.i)
    if msg is None:
        w.return_right(f, fake)  # same IDs, a different linear value
        exploit_write(w, w.thaw(f), b)
    w.read(b)
    return msg


def sc_nested_parent_return(w):
    """The parent right cannot go home while a nested subloan lends."""
    blk = w.alloc(1, 5)
    f = w.freeze(blk)
    r = w.issue(f)
    nested = w.freeze(r)
    g = w.issue(nested)
    b = w.borrow(g, ('Addr', blk.origin), 0)
    msg, _ = attempt(w.return_right, f, r)
    if msg is None:
        exploit_write(w, w.thaw(f), b)
    must_refuse(w.thaw, nested)
    w.read(b)
    return msg


def sc_trusted_mint(w):
    """Freezing excludes mutation only when no trusted mint exists for the origin."""
    blk = w.alloc(1, 5)
    minted = w.assume_raw(blk)
    f = w.freeze(blk)
    r = w.issue(f)
    b = w.borrow(r, ('Addr', blk.origin), 0)
    try:
        exploit_write(w, minted, b)
    except Violation:
        assert w.trusted == [('Block::assumeRaw', blk.origin)], w.trusted
        return 'unsound only with Block::assumeRaw, which assumptions reports'
    raise AssertionError('trusted mint did not conflict')


REFUSALS = [
    (sc_return_while_borrowed, 'a borrow through this ReadRight is still live', 'return_while_borrowed'),
    (sc_premature_thaw, 'outstanding read rights remain', 'thaw_nonempty'),
    (sc_getmut_while_frozen, 'Block is not held (frozen or consumed)', None),
    (sc_duplicate_return, 'ReadRight was already consumed; ReadRight is not outstanding', 'count_outstanding'),
    (sc_stale_generation, 'ReadRight belongs to a different freeze', 'no_generation'),
    (sc_upper_half_read, 'index outside the frozen (start, count) range', 'no_range'),
    (sc_inline_rawcell_move, 'RawCell is borrowed through a read right; it cannot move', 'cell_unpinned'),
    (sc_snapshot_borrow, 'borrow needs an owned ReadRight, not old(...) or a lookup', 'snapshot_borrow'),
    (sc_restore_old_snapshot, 'a snapshot of Frozen owns nothing', 'snapshot_restore'),
    (sc_forged_witness, 'ReadRight has no constructor; only issue creates one', 'forgeable_right'),
    (sc_nested_parent_return, 'ReadRight was already consumed', 'nested_shares_parent'),
]


def check_refusals(verbose=False):
    killed = {}
    for scenario, want, mutant in REFUSALS:
        got = scenario(World())
        assert got == want, f'{scenario.__name__}: {got!r} != {want!r}'
        if mutant is None:
            continue
        try:
            scenario(World([mutant]))
        except Violation as exc:
            killed[mutant] = str(exc)
        else:
            raise AssertionError(f'mutant {mutant} survived {scenario.__name__}: the refusal is vacuous')
    killed['bounded_ids'] = check_bounded_ids_break()
    assert set(killed) == MUTANTS, MUTANTS - set(killed)
    assert sc_trusted_mint(World()).startswith('unsound only with Block::assumeRaw')
    if verbose:
        for mutant, why in sorted(killed.items()):
            print(f'[model] mutant {mutant}: {why}')
    return len(REFUSALS), len(killed)


def check_nested_guard():
    """A reader-local invariant issues a guard subloan that outlives the opening and moves."""
    w = World()
    blk = w.alloc(2, 5)
    f = w.freeze(blk)
    inv = LocalInvariant({'right': w.issue(f)})
    st = inv.opening()
    st['nested'] = w.freeze(st.pop('right'))
    g = w.issue(st['nested'])
    inv.close(st)                              # local invariant closed; guard still valid
    guard = {'right': g}
    moved_guard = dict(guard)                  # guard moved to another owner
    guard.clear()
    b = w.borrow(moved_guard['right'], ('Addr', blk.origin), 1)
    assert w.read(b) == 5
    must_refuse(w.thaw, f)                     # parent cannot thaw: its right is lent onward
    st = inv.opening()
    must_refuse(w.return_right, st['nested'], moved_guard['right'])
    w.end(b)
    w.return_right(st['nested'], moved_guard.pop('right'))
    st['right'] = w.thaw(st.pop('nested'))
    inv.close(st)
    st = inv.opening()
    w.return_right(f, st.pop('right'))
    inv.close(st)
    blk = w.thaw(f)
    w.write(blk, 1, 6)
    w.free(blk)


def population(w, n, rng, cell=False):
    """Issue n rights, lend through some, return in a random order; check conservation each step."""
    if cell:
        cid, p = w.new_cell(3)
        view, index = ('RawCell', cid), None
    else:
        p = w.alloc(4, 3)
        view, index = ('Addr', p.origin), None
    f = w.freeze(p)
    rights = [w.issue(f) for _ in range(n)]
    assert len({r.i for r in rights}) == n, 'identities must be distinct'
    loans = {}
    for r in rights:
        if rng.random() < 0.6:
            loans[r.i] = w.borrow(r, view, index if cell else rng.randrange(4))
    pending = list(rights)
    rng.shuffle(pending)
    while pending:
        assert f.outstanding == {r.i for r in pending}, 'conservation'
        r = pending[-1]
        b = loans.get(r.i)
        if b and b['live']:
            w.read(b)
            must_refuse(w.return_right, f, r)
            must_refuse(w.thaw, f)
            w.end(b)
        w.return_right(f, pending.pop())
        if pending:
            must_refuse(w.thaw, f)
    assert not f.outstanding
    owner = w.thaw(f)
    if cell:
        w.cell_write(owner, 4)
    else:
        w.write(owner, 0, 4)
        w.free(owner)


def check_populations():
    rng = random.Random(0xD0C)
    runs = 0
    for n in range(0, 51):
        for _ in range(4):
            population(World(), n, rng, cell=bool(runs % 2))
            runs += 1
    return runs


def interleavings(chains):
    """Every merge of the per-reader event chains, preserving each chain's order."""
    if not any(chains):
        yield []
        return
    for j, chain in enumerate(chains):
        if chain:
            rest = chains[:j] + [chain[1:]] + chains[j + 1:]
            for tail in interleavings(rest):
                yield [chain[0]] + tail


def check_exhaustive(n=3):
    """All orders of issue/borrow/end/return for n readers, with bad steps tried at every point."""
    chains = [[(e, j) for e in ('issue', 'borrow', 'end', 'return')] for j in range(n)]
    count = 0
    for perm in interleavings(chains):
        w = World()
        blk = w.alloc(1, 1)
        f = w.freeze(blk)
        rights, loans = {}, {}
        for e, j in perm:
            if f.outstanding:
                must_refuse(w.thaw, f)
            for k, r in rights.items():
                if r.alive and k in loans and loans[k]['live']:
                    must_refuse(w.return_right, f, r)
            must_refuse(w.write, blk, 0, 2)
            if e == 'issue':
                rights[j] = w.issue(f)
            elif e == 'borrow':
                loans[j] = w.borrow(rights[j], ('Addr', blk.origin), 0)
            elif e == 'end':
                w.read(loans[j])
                w.end(loans[j])
            else:
                w.return_right(f, rights[j])
            assert f.outstanding == {r.i for r in rights.values() if r.alive}
        w.write(w.thaw(f), 0, 2)
        count += 1
    return count


def check_inductive_step(trials=400):
    """From arbitrary invariant states (any size, IDs far past 2^30) every step preserves conservation."""
    rng = random.Random(30)
    for _ in range(trials):
        w = World()
        w.ids = itertools.count(rng.choice([1, 2 ** 31, 2 ** 63 - 5, 10 ** 30]))
        blk = w.alloc(1, 1)
        f = w.freeze(blk)
        rights = [w.issue(f) for _ in range(rng.randrange(0, 200))]
        loans = {r.i: w.borrow(r, ('Addr', blk.origin), 0) for r in rights if rng.random() < 0.5}
        for _ in range(rng.randrange(1, 60)):
            live = [r for r in rights if r.alive]
            op = rng.choice(['issue', 'return', 'end', 'thaw'])
            if op == 'issue':
                rights.append(w.issue(f))
            elif op == 'return' and live:
                r = rng.choice(live)
                lent = r.i in loans and loans[r.i]['live']
                msg, _ = attempt(w.return_right, f, r)
                assert (msg is not None) == lent, msg
            elif op == 'end' and loans:
                w.end(rng.choice(list(loans.values())))
            elif op == 'thaw' and live:
                must_refuse(w.thaw, f)
            assert f.outstanding == {r.i for r in rights if r.alive}, 'conservation'
    return trials


def bounded_population(w):
    """Nine rights; the last one lends; the other eight go home."""
    blk = w.alloc(1, 1)
    f = w.freeze(blk)
    rights = [w.issue(f) for _ in range(9)]
    b = w.borrow(rights[-1], ('Addr', blk.origin), 0)
    for r in rights[:-1]:
        w.return_right(f, r)
    return f, b, rights


def check_bounded_ids_break():
    """A small ID cap makes identities collide past the cap; unbounded IDs do not."""
    w = World()
    f, b, rights = bounded_population(w)
    assert len({r.i for r in rights}) == 9
    assert must_refuse(w.thaw, f) == 'outstanding read rights remain'
    w = World(['bounded_ids'], id_cap=8)
    f, b, rights = bounded_population(w)
    assert len({r.i for r in rights}) < 9, 'IDs must collide past the cap'
    try:
        exploit_write(w, w.thaw(f), b)
    except Violation as exc:
        return str(exc)
    raise AssertionError('bounded-ID mutant survived')


def max_fractional_readers(full):
    """Most simultaneous readers Block::share / CellPerm::share allow (k > 0, k < frac), owner keeping a part."""
    best, frontier = 0, {(full,)}
    while frontier:
        nxt = set()
        for parts in frontier:
            best = max(best, len(parts) - 1)
            owner = parts[0]
            for k in range(1, owner):
                nxt.add(tuple([owner - k] + sorted(parts[1:] + (k,))))
        frontier = nxt
    return best


def run_model(verbose=False):
    for full in range(1, 9):
        assert max_fractional_readers(full) == full - 1
    refusals, mutants = check_refusals(verbose)
    check_nested_guard()
    runs = check_populations()
    orders = check_exhaustive(3)
    trials = check_inductive_step()
    print(f'[model] direct fractional splitting admits at most full - 1 = {FULL - 1} readers '
          f'(brute force for full <= 8); lending with mathematical IDs has no such bound')
    print(f'[model] {refusals} refusal scenarios hold; all {mutants} mutants reach an oracle violation; '
          f'nested guard subloan survives close and move; N=0..50 populations ({runs} runs, random return '
          f'order); {orders} exhaustive orders for 3 readers; {trials} inductive-step trials')


def main():
    args = sys.argv[1:]
    if not args or args[0].startswith('--'):
        raise SystemExit(__doc__)
    compiler = str(Path(args[0]).resolve())
    flags = {a for a in args[1:] if not a.startswith('--only=')}
    only = {n for a in args[1:] if a.startswith('--only=') for n in a[7:].split(',')}
    if '--probes-only' not in flags:
        run_model(verbose='--show' in flags)
    if '--model-only' not in flags:
        run_probes(compiler, show='--show' in flags, only=only)
    print('SYNC_LOAN_MODEL_OK')


if __name__ == '__main__':
    main()
