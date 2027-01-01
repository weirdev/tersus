#!/usr/bin/env python3
"""Opt-in E0 overlay for conditional Drop candidates in MirMoves.

Compiles real programs with an unconditional `impl<X: ?Drop> Drop`, captures their finish-lowered MIR, then marks
the families as conditional (`dropif 1 0`), removes their nominal Drop mark and replays the result through an
overlay of the emitter: `verdicts` prints each named local's conditional Drop verdict, `gate` runs finishLowered and
checkSpawns, and `corrupt` first makes an accepted candidate row invalid in memory.
"""
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import tempfile

DECLS = '''linear struct Ticket { id: Int };
struct Shell<T: ?Drop> { marker: Addr<T>, n: Int };
impl<X: ?Drop> Drop for Shell<X> {
    fn drop(self: Self) -> Int { writeByte(65); return 0; };
};
enum Opt<T: ?Drop> { None, Some { at: Addr<T> } };
impl<X: ?Drop> Drop for Opt<X> {
    fn drop(self: Self) -> Int { writeByte(66); return 0; };
};
struct Pair<A: ?Drop, B: ?Drop> { a: Addr<A>, b: Addr<B> };
impl<X: ?Drop, Y: ?Drop> Drop for Pair<X, Y> {
    fn drop(self: Self) -> Int { writeByte(67); return 0; };
};
struct Outer<T: ?Drop> { s: Shell<T>, k: Int };
struct W { t: Int };
struct Node { s: Shell<Node> };
trait Src { type Item; };
'''
FAMILIES = ('Shell', 'Opt', 'Pair')

VERDICTS = DECLS + '''fn lose<U: ?Drop>(s: Shell<U>) -> Shell<U> { return s; };
fn lose2<U>(s: Shell<U>) -> Int { return 0; };
fn proj<S: Src>(x: Shell<S::Item>) -> Shell<S::Item> { return x; };
fn narrow(o: Opt<Ticket>) -> Opt<Ticket> {
    if o is Opt::Some { sm = o as Opt::Some; return Opt<Ticket>::Some { at: sm.at }; };
    return o;
};
fn locals() -> Int {
    si = Shell<Int> { marker: Addr::null(), n: 0 };
    st = Shell<Ticket> { marker: Addr::null(), n: 0 };
    oi = Opt<Int>::None;
    ot = Opt<Ticket>::None;
    pit = Pair<Int, Ticket> { a: Addr::null(), b: Addr::null() };
    pti = Pair<Ticket, Int> { a: Addr::null(), b: Addr::null() };
    sst = Shell<Shell<Ticket>> { marker: Addr::null(), n: 0 };
    ssi = Shell<Shell<Int>> { marker: Addr::null(), n: 0 };
    stup = Shell<(Int, Ticket)> { marker: Addr::null(), n: 0 };
    sii = Shell<(Int, Int)> { marker: Addr::null(), n: 0 };
    sw = Shell<W> { marker: Addr::null(), n: 0 };
    sl = Shell<List<Int>> { marker: Addr::null(), n: 0 };
    sn = Shell<Node> { marker: Addr::null(), n: 0 };
    ou = Outer<Ticket> { s: Shell<Ticket> { marker: Addr::null(), n: 0 }, k: 0 };
    return 0;
};
return 0;
'''
# (function, local) -> verdict; a local not listed must be Unconditional.
EXPECTED = {
    ('lose', 's'): 'absent',
    ('lose2', 's'): 'selected',
    ('proj', 'x'): 'absent',
    ('narrow', 'o'): 'absent',
    ('narrow', 'sm'): 'absent',
    ('locals', 'si'): 'selected',
    ('locals', 'st'): 'absent',
    ('locals', 'oi'): 'selected',
    ('locals', 'ot'): 'absent',
    ('locals', 'pit'): 'selected',
    ('locals', 'pti'): 'absent',
    ('locals', 'sst'): 'absent',
    ('locals', 'ssi'): 'selected',
    ('locals', 'stup'): 'absent',
    ('locals', 'sii'): 'selected',
    ('locals', 'sw'): 'selected',
    ('locals', 'sl'): 'selected',
    ('locals', 'sn'): 'recursive',
}

IMPORTS = '''import mir::analysis::fninfo { FnInfo, parseFnInfo };
import mir::full::read { readFullMetadata };
import mir::full::tokens { intToken };
import mir::full::full { FullRecord };
import mir::instances::complete { completeInstances };
import mir::moves::base { buildMoveProgram };
import mir::moves::moves { MoveCheckResult, linearTypesInFunction, trailerNameSet };
import mir::moves::types { DropVerdict, typeDropVerdict };
'''
# Importing emit.tersus as a library is not allowed: replace only its CLI entry.
ENTRY = '''fn corrupted(p: FullProgram) -> FullProgram ~ {
    own = [];
    for r in &p.ownership {
        ts = clone(r.tokens);
        if size(&ts) > 9 { ts.push(intToken(99)); };
        own.push(FullRecord { name: clone(r.name), defId: r.defId, tokens: ts });
    };
    p.ownership = own;
    return p;
};
fn verdictWord(v: DropVerdict) -> String ~ {
    match v {
        DropVerdict::Unconditional => { return String::fromStr("unconditional"); },
        DropVerdict::Selected => { return String::fromStr("selected"); },
        DropVerdict::Absent => { return String::fromStr("absent"); },
        DropVerdict::Malformed => { return String::fromStr("malformed"); },
        DropVerdict::Recursive => { return String::fromStr("recursive"); },
    };
};
fn printVerdicts(p0: FullProgram) -> Int ~ {
    p = completeInstances(p0);
    mp = buildMoveProgram(&p);
    linSet = trailerNameSet(&p.trailer, 1);
    drops = trailerNameSet(&p.trailer, 2);
    let fns: List<FnInfo> = [];
    for f in &p.functions { fns.push(parseFnInfo(f)); };
    fns.push(parseFnInfo(&p.entry));
    for fi in &fns {
        ls = linearTypesInFunction(&mp, &linSet, &fi.name);
        for lid in &fi.localIds {
            li = fi.locals.lookupIndex(&lid);
            if li >= 0 {
                loc = fi.locals.valueRefAt(li);
                v = typeDropVerdict(&mp, &ls, &drops, &(*loc).ty);
                if (*loc).hasName && !(v is DropVerdict::Unconditional) {
                    w = verdictWord(v);
                    line = clone(fi.name).concatStr("|").concat(&(*loc).name).concatStr("|").concat(&w).concatStr("\\n");
                    line.print();
                };
            };
        };
    };
    return 0;
};
fn overlayMain() -> Int ~ {
    let Option::Some { value: rows } = readEmitterInput().out else { return 11; };
    let Option::Some { value: p0 } = readFullMetadata(&rows, 2, true).out else { "unreadable\\n".print(); return 0; };
    mode = String::arg(0, 100);
    if mode.eqStr("verdicts") { return printVerdicts(clone(p0)); };
    p = if mode.eqStr("corrupt") { corrupted(clone(p0)) } else { clone(p0) };
    let results: List<MoveCheckResult> = [];
    if !mode.eqStr("spawns") { results.push(finishLowered(clone(p), false)); };
    if !mode.eqStr("moves") { results.push(checkSpawns(clone(p))); };
    for res in &results {
        if res.ok { "ok\\n".print(); } else { res.error.print(); "\\n".print(); };
    };
    return 0;
};
return overlayMain();
'''


def build_dispatch(compiler, root, mir_src, tmp, tag):
    mir = tmp / tag / 'mir'
    shutil.copytree(mir_src, mir)
    entry = mir / 'emit/emit.tersus'
    before, marker, _ = entry.read_text().partition('\nif argCount() < 0 {')
    if not marker:
        raise RuntimeError('emitter CLI entry not found')
    entry.write_text(IMPORTS + before + '\n' + ENTRY)
    binary = tmp / f'dispatch-{tag}'
    subprocess.run([compiler, '-O1', '--package-root', f'data={root}/lib/data', '--package-root', f'mir={mir}',
                    '--freestanding-checked', 'build', str(entry), '-o', str(binary)], check=True, cwd=root)
    return binary


def producer_mir(compiler, root, source, tmp, tag, expect_ok=True):
    src = tmp / f'{tag}.tersus'
    src.write_text(source)
    dump = tmp / f'dump-{tag}'
    dump.mkdir()
    env = dict(os.environ, TERSUS_DUMP_PASS_DIR=str(dump))
    run = subprocess.run([compiler, '--freestanding-checked', 'run', str(src)], env=env, capture_output=True, cwd=root)
    if expect_ok and run.returncode != 0:
        raise RuntimeError(f'{tag}: the unconditional control failed: {run.stderr[-600:]!r}')
    texts = [p.read_text() for p in dump.glob('*_em_finish-lowered.req')]
    texts = [t for t in texts if '\nfunction "<' in t and '\ngeneric "Shell" ' in t]
    if len(texts) != 1:
        raise RuntimeError(f'{tag}: expected one producer request, found {len(texts)}')
    return run.stdout, texts[0]


def conditional(text, absent=(), edits=()):
    """Mark FAMILIES conditional; `absent` instance rows lose their Drop facts; `edits` replace one line each."""
    out = []
    for line in text.splitlines():
        names = re.findall(r'"[^"]*"', line)
        if line.startswith('owned "') and names[0] in tuple(f'"{f}"' for f in FAMILIES) and names[2] != '""':
            line += ' dropif 1 0'
        elif line.startswith('owned "') and names[0].strip('"') in absent:
            parts = re.findall(r'"[^"]*"|\S+', line)
            if len(parts) != 9:
                raise RuntimeError(f'unexpected instance row {line!r}')
            parts[3] = parts[4] = '""'
            line = ' '.join(parts)
        elif line.startswith('drops '):
            tag, count, values = line.split(' ', 2)
            kept = [v for v in values.split(' ') if v not in tuple(f'"{f}"' for f in FAMILIES)]
            owners = [f for f in FAMILIES if re.search(rf'\nowned "{f}" "" "[^"]', text)]
            if not owners or len(kept) != int(count) - len(owners):
                raise RuntimeError('missing nominal Drop marks in the control')
            line = f'{tag} {len(kept)} ' + ' '.join(kept) if kept else f'{tag} 0'
        out.append(line)
    # The hooks lowered from `impl<T> Drop` carry no ?Drop relaxation.
    text = '\n'.join(out) + '\n'
    if 'attrs 1 "$nondrop" str "X" def' not in text:
        raise RuntimeError('hook relaxation not found')
    text = text.replace('attrs 1 "$nondrop" str "X" def', 'attrs 0 def')
    text = text.replace('attrs 2 "$nondrop" str "X" "$nondrop" str "Y" def', 'attrs 1 "$nondrop" str "Y" def')
    for prefix, old, new in edits:
        lines = text.split('\n')
        hits = [i for i, l in enumerate(lines) if l.startswith(prefix) and old in l]
        if len(hits) != 1:
            raise RuntimeError(f'edit target {prefix!r} {old!r} found {len(hits)} times')
        lines[hits[0]] = lines[hits[0]].replace(old, new, 1)
        text = '\n'.join(lines)
    return text


def local_line(text, fn, local):
    """The `local` line prefix of a named local in a function."""
    lines = text.split('\n')
    start = next(i for i, l in enumerate(lines) if re.match(rf'(function|main) "{re.escape(fn)}" ', l))
    for l in lines[start:]:
        if l == 'end':
            break
        m = re.match(rf'local (\d+) \w+ some "{re.escape(local)}" ', l)
        if m:
            return m.group(0)
    raise RuntimeError(f'no local {local} in {fn}')


def dispatch(binary, text, mode):
    return subprocess.run([str(binary), mode], input=text.encode(), capture_output=True, check=True).stdout.decode()


def parse_verdicts(out):
    got = {}
    # The last line is the overlay's exit value.
    for line in out.splitlines():
        if '|' not in line:
            continue
        fn, local, v = line.split('|')
        got[(fn, local)] = v
    return got


def check_verdicts(binary, tmp_text, failures):
    text = conditional(tmp_text)
    got = parse_verdicts(dispatch(binary, text, 'verdicts'))
    for key, want in EXPECTED.items():
        if got.get(key) != want:
            failures.append(f'verdict {key}: got {got.get(key)}, expected {want}')
    for key, v in got.items():
        if key not in EXPECTED and key[0] in {k[0] for k in EXPECTED} and not key[1].startswith('$'):
            failures.append(f'verdict {key}: unexpected {v}')
    # Each edit makes one local's evidence undecidable.
    malformed = {
        'unknown argument': ('locals', 'st', 'named "Shell" 1 type named "Ticket" 0', 'named "Shell" 1 type named "Unknown" 0'),
        'unknown nested argument': ('locals', 'sii', 'tuple 2 int int', 'tuple 2 named "Unknown" 0 int'),
        'extra argument': ('locals', 'si', 'named "Shell" 1 type int', 'named "Shell" 2 type int type int'),
    }
    for label, (fn, local, old, new) in malformed.items():
        g = parse_verdicts(dispatch(binary, conditional(tmp_text, edits=[(local_line(text, fn, local), old, new)]), 'verdicts'))
        if g.get((fn, local)) != 'malformed':
            failures.append(f'{label}: {fn}.{local} got {g.get((fn, local))}, expected malformed')
    g = parse_verdicts(dispatch(binary, conditional(tmp_text, edits=[('struct "W" 1 ', '"t" int', '"t" named "Unknown" 0')]), 'verdicts'))
    if g.get(('locals', 'sw')) != 'malformed':
        failures.append(f'unknown reachable field: locals.sw got {g.get(("locals", "sw"))}, expected malformed')


MOVE_DECLS = DECLS.replace('struct Node { s: Shell<Node> };\n', '') + """struct Tk<T: ?Drop> { t: Ticket, m: Addr<T> };
impl Ticket {
    fn redeem(self: Self) -> Int { Ticket { id: v } = self; return v; };
};
"""
MOVE_FAMILIES = FAMILIES + ('Bin', 'Tk', 'Z')

POSITIVE = MOVE_DECLS + """impl<T: ?Drop> Shell<T> {
    fn finish(self: Self) -> Int { Shell { marker: m, n: k } = self; return k; };
};
fn keep<U: ?Drop>(s: Shell<U>) -> Shell<U> { return s; };
fn lose2<U>(s: Shell<U>) -> Int { return 0; };
fn relaxed<U: ?Drop>(s: Shell<U>) -> Int { Shell { marker: m, n: k } = s; return k; };
fn unwrapOuter<U: ?Drop>(w: Outer<U>) -> Int { Outer { s: s, k: k } = w; return s.finish() +| k; };
fn look<U: ?Drop>(s: &Shell<U>) -> Int { return (*s).n; };
fn xfer(s: Shell<Ticket>) -> Int { return relaxed(s); };
a = Shell<Int> { marker: Addr::null(), n: 0 };
b = keep(Shell<Ticket> { marker: Addr::null(), n: 37 });
seen = look(&b);
w = Outer<Ticket> { s: Shell<Ticket> { marker: Addr::null(), n: 1 }, k: 1 };
d = Outer<Int> { s: Shell<Int> { marker: Addr::null(), n: 0 }, k: 0 };
e = Opt<Int>::None;
pi = Pair<Int, Int> { a: Addr::null(), b: Addr::null() };
return b.finish() +| lose2(a) +| unwrapOuter(w) +| seen -| 37 +| xfer(Shell<Ticket> { marker: Addr::null(), n: 0 }) +| 42;
"""

# Each entry is one refused function; the value says whether the base (unconditional) checker accepts it.
NEGATIVES = {
    'dropMarker': (True, 'fn dropMarker() -> Int { b = Shell<Ticket> { marker: Addr::null(), n: 1 }; return 0; };'),
    'dropEmpty': (True, 'fn dropEmpty() -> Int { o = Opt<Ticket>::None; return 0; };'),
    'lose': (True, 'fn lose<U: ?Drop>(s: Shell<U>) -> Int { return 0; };'),
    'readOnly': (True, 'fn readOnly() -> Int { b = Shell<Ticket> { marker: Addr::null(), n: 2 }; return b.n; };'),
    'dropNested': (True, 'fn dropNested() -> Int { w = Outer<Ticket> { s: Shell<Ticket> { marker: Addr::null(), n: 1 }, k: 1 }; return w.k; };'),
    'dropTuple': (True, 'fn dropTuple() -> Int { t = (Shell<Ticket> { marker: Addr::null(), n: 1 }, 1); return 0; };'),
    'overwrite': (True, """fn overwrite() -> Int {
    b = Shell<Ticket> { marker: Addr::null(), n: 1 };
    b = Shell<Ticket> { marker: Addr::null(), n: 2 };
    Shell { marker: m, n: k } = b;
    return k;
};"""),
    'testOnly': (True, 'fn testOnly() -> Int { o = Opt<Ticket>::None; if o is Opt::None { return 0; }; return 1; };'),
    'matchOutside': (True, 'fn matchOutside(o: Opt<Ticket>) -> Int { match o { Opt::None => { return 0; }, Opt::Some { at: a } => { return 1; } }; };'),
    '<Shell>::peekDone': (True, 'impl<T: ?Drop> Shell<T> { fn peekDone(self: Self) -> Int { return self.n; }; };'),
    '<Opt>::settle': (True, 'impl<T: ?Drop> Opt<T> { fn settle(self: Self) -> Int { match self { Opt::None => { return 0; }, Opt::Some { at: a } => { return 1; } }; }; };'),
}
NEGATIVE = MOVE_DECLS + '\n'.join(v for _, v in NEGATIVES.values()) + '\nreturn 0;\n'

# A payload of the relaxed type. The base refuses the unconditional hook itself (it leaves self.v), so these are
# regression guards rather than base replays: an absent instance keeps its payload's obligation.
PAYLOAD = MOVE_DECLS + """struct Bin<T: ?Drop> { v: T, n: Int };
impl<X: ?Drop> Drop for Bin<X> {
    fn drop(self: Self) -> Int { writeByte(68); return 0; };
};
impl<T: ?Drop> Bin<T> {
    fn open(self: Self) -> T { Bin { v: v, n: k } = self; return v; };
};
"""
PAYLOAD_POSITIVE = PAYLOAD + """f = Bin<Int> { v: 5, n: 0 };
bt = Bin<Ticket> { v: Ticket { id: 2 }, n: 0 };
t = bt.open();
return t.redeem();
"""
PAYLOAD_NEGATIVES = {
    'dropPayload': 'fn dropPayload() -> Int { x = Bin<Ticket> { v: Ticket { id: 1 }, n: 0 }; return 0; };',
    '<Bin>::peek': 'impl<T: ?Drop> Bin<T> { fn peek(self: Self) -> Int { return self.n; }; };',
}
PAYLOAD_NEGATIVE = PAYLOAD + '\n'.join(PAYLOAD_NEGATIVES.values()) + '\nreturn 0;\n'

# A hook is lent its own value, so it cannot discharge an independent linear field: the base refuses it, and a
# selected verdict must not hide the field (regression guard).
HOOK_LEAK = MOVE_DECLS + """impl<X: ?Drop> Drop for Tk<X> {
    fn drop(self: Self) -> Int { return 0; };
};
return 0;
"""

# Zero-field destructuring reaches MIR only as an erased dissolve with no field read: unsupported, so refused.
ZERO = MOVE_DECLS + """struct Z<T: ?Drop> { };
impl<X: ?Drop> Drop for Z<X> { fn drop(self: Self) -> Int { writeByte(90); return 0; }; };
fn zeroField(z: Z<Ticket>) -> Int { Z { } = z; return 0; };
return zeroField(Z<Ticket> { });
"""

# The front end already refuses an absent instance across an await, so the replay holds a selected one and the MIR
# state declaration is then given an absent argument: the move checker's await rule must refuse it on its own.
ASYNC = """import std::future::future { ready };
import std::async::block { blockOn };
""" + DECLS + """async fn holds() -> Int {
    s = Shell<Int> { marker: Addr::null(), n: 1 };
    x = await ready(2);
    Shell { marker: m, n: k } = s;
    return x +| k;
};
return blockOn(holds());
"""


def absent_state(text):
    lines = text.split('\n')
    hits = [i for i, l in enumerate(lines) if l.startswith('enum "holds$State"') and 'named "Shell" 1 type int' in l]
    if len(hits) != 1:
        raise RuntimeError(f'holds$State declaration found {len(hits)} times')
    lines[hits[0]] = lines[hits[0]].replace('named "Shell" 1 type int', 'named "Shell" 1 type named "Ticket" 0')
    return '\n'.join(lines)


def refused_functions(got):
    return set(re.findall(r'^Move error: in (.+?), line ', got, re.M))


def check_moves(compiler, root, binary, control, tmp, failures):
    global FAMILIES
    FAMILIES = MOVE_FAMILIES
    absent = ('Shell<Ticket>', 'Opt<Ticket>', 'Bin<Ticket>', 'Pair<Ticket, Int>')
    out, pos = producer_mir(compiler, root, POSITIVE, tmp, 'positive')
    # Unconditional control: the hooks run once each for lose2's a, d.s, e and pi.
    if sorted(c for c in out.decode() if c.isalpha()) != sorted('AABC'):
        failures.append(f'control: unconditional positive printed {out!r}')
    _, neg = producer_mir(compiler, root, NEGATIVE, tmp, 'negative')
    _, ppos = producer_mir(compiler, root, PAYLOAD_POSITIVE, tmp, 'payload-positive', expect_ok=False)
    _, pneg = producer_mir(compiler, root, PAYLOAD_NEGATIVE, tmp, 'payload-negative', expect_ok=False)
    _, leak = producer_mir(compiler, root, HOOK_LEAK, tmp, 'hook-leak', expect_ok=False)
    _, asy = producer_mir(compiler, root, ASYNC, tmp, 'async')
    _, zero = producer_mir(compiler, root, ZERO, tmp, 'zero')

    def run(label, text, mode, ok=None, contains=(), refused=None, exe=binary):
        got = dispatch(exe, text, mode)
        print(f'--- {label}: {got.splitlines()[0] if got else got!r}')
        if ok is not None and got.startswith('ok\n') != ok:
            failures.append(f'{label}: expected {"ok" if ok else "refusal"}, got {got!r}')
        for c in contains:
            if c not in got:
                failures.append(f'{label}: missing {c!r} in {got!r}')
        if refused is not None and refused_functions(got) != refused:
            failures.append(f'{label}: refused {sorted(refused_functions(got))}, expected {sorted(refused)}')
        return got

    run('unconditional positive', pos, 'moves', ok=True)
    run('unconditional negative', neg, 'moves', ok=True)
    run('conditional positive', conditional(pos, absent=absent), 'moves', ok=True)
    run('conditional negative', conditional(neg, absent=absent), 'moves', ok=False, refused=set(NEGATIVES))
    # The family's hook on an instance row grants nothing: the verdict comes from the type arguments.
    run('hook on absent rows', conditional(neg), 'moves', ok=False, refused=set(NEGATIVES))
    run('conditional payload positive', conditional(ppos, absent=absent), 'moves', ok=True)
    run('conditional payload negative', conditional(pneg, absent=absent), 'moves', ok=False, refused=set(PAYLOAD_NEGATIVES))
    got = run('hook keeps its fields', conditional(leak, absent=absent), 'moves', ok=False)
    if '<Tk as std$core$ownership$Drop>::drop' not in refused_functions(got):
        failures.append(f'hook keeps its fields: the hook was not refused: {got!r}')
    # The replay's copy of the callee holds a droppable instance: the caller's absent value has no such witness.
    xfer = edit_local(conditional(pos, absent=absent), 'relaxed[Ticket]', 's', 'named "Shell" 1 type named "Ticket" 0', 'named "Shell" 1 type int')
    run('transfer to a droppable parameter', xfer, 'moves', ok=False, contains=('has no Drop for its type arguments and cannot be given to a parameter that may drop it',))
    run('zero-field destructuring control', zero, 'moves', ok=True)
    run('zero-field destructuring', conditional(zero, absent=absent + ('Z<Ticket>',)), 'moves', ok=False, refused={'zeroField'})
    run('await control', conditional(asy, absent=absent), 'spawns', ok=True)
    run('await holds an absent value', absent_state(conditional(asy, absent=absent)), 'spawns', ok=False, contains=('cannot be held across await',))
    run('malformed metadata', conditional(pos, absent=absent), 'corrupt', ok=False, contains=('the conditional Drop metadata is malformed',))
    run('undecidable evidence', edit_local(conditional(pos, absent=absent), 'xfer', 's', 'named "Shell" 1 type named "Ticket" 0', 'named "Shell" 1 type named "Unknown" 0'),
        'moves', ok=False, contains=('the conditional Drop evidence cannot be decided from type arguments in xfer',))
    _, rec = producer_mir(compiler, root, DECLS + 'return 0;\n', tmp, 'recursive')
    run('recursive declaration control', rec, 'moves', ok=True)
    run('recursive evidence in a declared field', conditional(rec), 'moves', ok=False,
        contains=('the conditional Drop evidence cannot be decided from type arguments in a field of Node',))
    if control is not None:
        run('control lib on conditional negative', conditional(neg, absent=absent), 'moves', ok=False, contains=('conditional Drop candidates are not move checked yet',), exe=control)


def edit_local(text, fn, local, old, new):
    """Replace `old` in the declaration of a named local of exactly one function."""
    lines = text.split('\n')
    start = next(i for i, l in enumerate(lines) if re.match(rf'(function|main) "{re.escape(fn)}" ', l))
    for i in range(start, len(lines)):
        if lines[i] == 'end':
            break
        if re.match(rf'local \d+ \w+ some "{re.escape(local)}" ', lines[i]):
            if old not in lines[i]:
                raise RuntimeError(f'{fn}.{local}: {old!r} not in {lines[i]!r}')
            lines[i] = lines[i].replace(old, new, 1)
            return '\n'.join(lines)
    raise RuntimeError(f'no local {local} in {fn}')


def local_fn_meta(text, fn):
    lines = text.split('\n')
    i = next(i for i, l in enumerate(lines) if l.startswith(f'function "{fn}" '))
    if not lines[i + 1].startswith('fnmeta '):
        raise RuntimeError(f'no fnmeta for {fn}')
    return lines[i + 1][:40]


def main():
    compiler = str(Path(sys.argv[1] if len(sys.argv) > 1 else './tersus').resolve())
    # Optional: another lib/mir to replay the move cases through (for example the verdict-only parent).
    control_lib = Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else None
    root = Path.cwd()
    failures = []
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        binary = build_dispatch(compiler, root, root / 'lib/mir', tmp, 'head')
        _, vtext = producer_mir(compiler, root, VERDICTS, tmp, 'verdicts')
        check_verdicts(binary, vtext, failures)
        gate = dispatch(binary, conditional(vtext), 'corrupt').splitlines()[:-1]
        if gate != ['the conditional Drop metadata is malformed'] * 2:
            failures.append(f'corrupt gate: {gate}')
        if dispatch(binary, vtext, 'gate').splitlines()[:-1] != ['ok', 'ok']:
            failures.append('unconditional control is not accepted')
        control = build_dispatch(compiler, root, control_lib, tmp, 'control') if control_lib else None
        check_moves(compiler, root, binary, control, tmp, failures)
    if failures:
        for f in failures:
            print('FAIL:', f)
        sys.exit(1)
    print(f'PASS: {len(EXPECTED)} verdicts, 4 undecidable shapes, {len(NEGATIVES) + len(PAYLOAD_NEGATIVES) + 2} refused move shapes, transfer, await, recursion and metadata checks')


if __name__ == '__main__':
    main()
