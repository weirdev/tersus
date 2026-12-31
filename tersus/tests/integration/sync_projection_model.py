#!/usr/bin/env python3
"""D0d design gate: owning projected views (`Guard::map`).

Part A runs the base compiler (`check`, `assumptions`, `llvm`) on small probes
and pins what it does today. Part B is an executable model of the proposed
rule: a static checker for `map`, `tryMap`, `deref`, moves and releases, and a
machine with real allocations and loans. Every accepted model program must run
without a fault; every required rejection must also fault when run unchecked,
so no rule is vacuous. Part B is a specification, not compiler behaviour.
"""
import copy
import itertools
import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field, replace
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def expect(cond, msg):
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------------------
# Part A: live baseline probes
# ---------------------------------------------------------------------------

PEEK = """trait Peek<'a> {
    fn peek(self: &Self, x: &'a Int) -> &'a Int;
};

"""
MAIN = """
fn main() -> Int {
    return 0;
};
"""
CELL_PAIR = """import std::cell { RefCell, Ref };

struct Pair { a: Int, b: Int };

"""
MAPPED = "struct Mapped<'h> { root: Ref<'h, Pair>, view: &'h Int };\n\n"

SOURCES = {
    # Probe 1: the elaborator has QuantBound nodes (hrtb_elaborate_pr1 builds
    # them directly), but the surface syntax in its comment does not parse.
    'hrtb_bound': PEEK + """fn useIt<F: for 'a: Peek<'a>>(f: &F, x: &Int) -> Int {
    r = f.peek(x);
    return *r;
};
""" + MAIN,
    'hrtb_where': PEEK + """fn useIt<F>(f: &F, x: &Int) -> Int where F: for 'a: Peek<'a> {
    r = f.peek(x);
    return *r;
};
""" + MAIN,
    'hrtb_fn_bound': """fn apply<F: for<'a> Fn(self, &'a Int) -> &'a Int>(f: F, x: &Int) -> Int {
    r = f(x);
    return *r;
};
""" + MAIN,
    # Probe 2: packing a call-local borrow of the guard next to the moved guard.
    'pack_control': CELL_PAIR + MAPPED + """fn pack<'h>(g: Ref<'h, Pair>, outer: &'h Pair) -> Mapped<'h> {
    return Mapped { root: g, view: &(*outer).a };
};
""" + MAIN,
    'pack_return': CELL_PAIR + MAPPED + """fn mapRef<'h>(g: Ref<'h, Pair>) -> Mapped<'h> {
    r = &(*g).a;
    v = r as &'h Int;
    return Mapped { root: g, view: v };
};
""" + MAIN,
    'pack_typed': CELL_PAIR + MAPPED + """fn mapRef<'h>(g: Ref<'h, Pair>) -> Mapped<'h> {
    v = &(*g).a;
    return Mapped { root: g, view: v };
};
""" + MAIN,
    'pack_local': CELL_PAIR + """struct Mapped<'h> { root: Ref<'h, Pair>, view: &Int };

fn mapLocal<'h>(g: Ref<'h, Pair>) -> Int {
    v = &(*g).a;
    m = Mapped { root: g, view: v };
    return *m.view;
};
""" + MAIN,
    # Probe 3: an address round trip with no trusted entry.
    'refaddr': """fn main() -> Int {
    x = 5;
    a = intrinsic::refAddr(&x);
    let p: Addr<Int> = Addr::fromInt(a);
    return 0;
};
""",
    'refaddr_assume': """fn main() -> Int {
    x = 5;
    a = intrinsic::refAddr(&x);
    assume a > 0;
    let p: Addr<Int> = Addr::fromInt(a);
    return 0;
};
""",
    # Probe 4: `Ref::deref(&'g Ref<'h, T>) -> &'g T`.
    'ref_deref_ok': CELL_PAIR + """fn readFirst(c: &RefCell<Pair>) -> Int {
    g = c.borrow();
    r = g.deref();
    v = (*r).a;
    d = g.release();
    return v;
};

fn main() -> Int {
    c = RefCell::new(Pair { a: 1, b: 2 });
    return readFirst(&c);
};
""",
    'ref_use_after_release': CELL_PAIR + """fn useAfterRelease(c: &RefCell<Pair>) -> Int {
    g = c.borrow();
    r = g.deref();
    d = g.release();
    return (*r).a;
};
""" + MAIN,
    'ref_deref_escape': CELL_PAIR + """fn leak<'h>(c: &'h RefCell<Pair>) -> &'h Pair {
    g = c.borrow();
    return g.deref();
};
""" + MAIN,
    # Probe 5 (supports the erasure model): lowered layout of a guard-shaped
    # struct holding a root and a borrowed view.
    'erase_box': """struct Pair { a: Int, b: Int };

struct Mapped<'h> { root: Box<Pair>, view: &'h Int };

fn readView<'h>(m: &Mapped<'h>) -> Int {
    return *(*m).view;
};

o = Pair { a: 3, b: 4 };
m = Mapped { root: Box::new(Pair { a: 1, b: 2 }), view: &o.a };
return readView(&m);
""",
    'erase_ref': CELL_PAIR + """struct MappedR<'h> { root: Ref<'h, Pair>, view: &'h Int };

fn readViewR<'h>(m: &MappedR<'h>) -> Int {
    return *(*m).view;
};

c = RefCell::new(Pair { a: 1, b: 2 });
o = Pair { a: 3, b: 4 };
g = c.borrow();
m = MappedR { root: g, view: &o.a };
return readViewR(&m);
""",
}

PARSE_FOR = "Parse error in file <probe>: line {}: 'for' is a reserved keyword and cannot be used as a name\n"
MOVED_TOO = ('g.a is borrowed in this expression, and g, which holds it, is moved by it too: '
             'write clone(g) where it is moved')

# (name, subcommand, source, exit status, stdout, stderr); None means "analysed below".
PROBES = [
    ('hrtb_bound', 'check', 'hrtb_bound', 1, '', PARSE_FOR.format('5:13')),
    ('hrtb_where', 'check', 'hrtb_where', 1, '', PARSE_FOR.format('5:45')),
    ('hrtb_fn_bound', 'check', 'hrtb_fn_bound', 1, '', PARSE_FOR.format('1:13')),
    ('pack_control', 'check', 'pack_control', 0, 'OK\n', ''),
    ('pack_return', 'check', 'pack_return', 1, '',
     f'Lowering failed: Move error: in mapRef, line 10:5: {MOVED_TOO}\n'
     "Move error: in mapRef, line 10:5: the value returned holds a reference to g.a, "
     "which is mapRef's own and ends with the call\n"),
    ('pack_typed', 'check', 'pack_typed', 1, '',
     "Type error: field view of Mapped<'h>: expected &'h Int, got &Int\n"),
    ('pack_local', 'check', 'pack_local', 1, '', f'Lowering failed: Move error: in mapLocal, line 9:5: {MOVED_TOO}\n'),
    ('refaddr_check', 'check', 'refaddr', 0, 'OK\n', ''),
    ('refaddr_assumptions', 'assumptions', 'refaddr', 0, 'No assumptions\n', ''),
    ('refaddr_assume_control', 'assumptions', 'refaddr_assume', 0, 'line 4:5: assume\n', ''),
    ('ref_deref_ok', 'check', 'ref_deref_ok', 0, 'OK\n', ''),
    ('ref_use_after_release', 'check', 'ref_use_after_release', 1, '',
     'Lowering failed: Move error: in useAfterRelease, line 8:5: g is borrowed by r, so it cannot be moved '
     'while that borrow is live: the borrow ends at the last use of r\n'),
    ('ref_deref_escape', 'check', 'ref_deref_escape', 1, '',
     "Type error: returned value: expected &'h Pair, got &Pair\n"),
    ('erase_box', 'llvm', 'erase_box', 0, None, ''),
    ('erase_ref', 'llvm', 'erase_ref', 0, None, ''),
]


def run_probe(compiler, tmp, probe):
    name, sub, source, status, out, err = probe
    path = tmp / f'{source}.tersus'
    run = subprocess.run([compiler, sub, str(path)], cwd=ROOT, capture_output=True, text=True, timeout=900)
    stdout, stderr = (s.replace(str(path), '<probe>') for s in (run.stdout, run.stderr))
    expect(run.returncode == status, (name, run.returncode, stdout[-2000:], stderr[-2000:]))
    expect(stderr == err, (name, 'stderr', stderr))
    if out is not None:
        expect(stdout == out, (name, 'stdout', stdout))
    return name, stdout, stderr


def function_body(ir, name):
    m = re.search(r'^(define [^\n]*@"?' + re.escape(name) + r'"?\([^\n]*)\{\n(.*?)^\}', ir, re.M | re.S)
    expect(m is not None, ('missing function', name))
    return m[1], m[2]


def lowered_guard(ir, reader, drop):
    """Size, view offset and drop calls of the lowered guard-shaped struct."""
    header, body = function_body(ir, reader)
    size = re.search(r'\(ptr [^,]*dereferenceable\((\d+)\) align 8 %l\.1\)', header)
    expect(size is not None, (reader, header))
    size = int(size[1])
    view = re.search(r'getelementptr i8, ptr %pk0, i64 (\d+)\n\s*%v\d+ = load ptr, ptr %p\d+\n'
                     r'\s*%v\d+ = load i64, ptr %v\d+', body)
    expect(view is not None, (reader, body))
    _, drop_body = function_body(ir, drop)
    drops = re.findall(r'call void @"(drop\.[^"]+)"', drop_body)
    expect('Block' not in body and 'Block' not in drop_body, (reader, 'Block in lowered guard'))
    return {'size': size, 'view_offset': int(view[1]), 'drops': drops}


def part_a(compiler):
    with tempfile.TemporaryDirectory(prefix='sync-projection-') as tmp:
        tmp = Path(tmp)
        for name, text in SOURCES.items():
            (tmp / f'{name}.tersus').write_text(text)
        with ThreadPoolExecutor(max_workers=4) as pool:
            results = {name: (out, err) for name, out, err in pool.map(lambda p: run_probe(compiler, tmp, p), PROBES)}
    box = lowered_guard(results['erase_box'][0], 'fn.readView', 'drop.Mapped')
    ref = lowered_guard(results['erase_ref'][0], 'fn.readViewR', 'drop.MappedR')
    expect(box == {'size': 16, 'view_offset': 8, 'drops': ['drop.std$core$types$Box<Pair>']}, box)
    expect(ref == {'size': 16, 'view_offset': 8, 'drops': ['drop.std$cell$cell$Ref<Pair>']}, ref)
    for name, *_ in PROBES:
        out, err = results[name]
        shown = (err or out).strip().replace('\n', ' | ') if name not in ('erase_box', 'erase_ref') else ''
        print(f'baseline {name}: {shown or "lowered layout checked"}')
    return {'box': box, 'borrowed': ref}


# ---------------------------------------------------------------------------
# Part B: model types, terms and lifetimes
# ---------------------------------------------------------------------------

class Reject(Exception):
    def __init__(self, rule, detail=''):
        super().__init__(f'{rule}: {detail}')
        self.rule = rule


class Fault(Exception):
    def __init__(self, kind, detail=''):
        super().__init__(f'{kind}: {detail}')
        self.kind = kind


@dataclass(frozen=True)
class Atom:
    name: str


@dataclass(frozen=True)
class Struct:
    name: str
    fields: tuple
    views: tuple = ()     # (`fn m(self: &Self) -> &X from self`, field whose Box backs X)
    revokers: tuple = ()  # (&self method or shared-invariant event, field it replaces)

    def field(self, name):
        return dict(self.fields)[name]


@dataclass(frozen=True)
class BoxT:
    inner: object


@dataclass(frozen=True)
class ListT:
    elem: object


@dataclass(frozen=True)
class RefT:
    lt: str
    inner: object


@dataclass(frozen=True)
class Param:
    pass


@dataclass(frozen=True)
class Field:
    base: object
    name: str


@dataclass(frozen=True)
class Deref:
    base: object


@dataclass(frozen=True)
class Elem:
    base: object
    index: int


@dataclass(frozen=True)
class SelfView:
    base: object
    method: str


@dataclass(frozen=True)
class Temp:
    ty: object
    value: object


@dataclass(frozen=True)
class Capture:
    name: str


@dataclass(frozen=True)
class Owned:
    name: str


@dataclass(frozen=True)
class GuardSelf:
    pass


@dataclass(frozen=True)
class FromIntAddr:
    base: object


@dataclass(frozen=True)
class Some_:
    inner: object


@dataclass(frozen=True)
class None_:
    pass


@dataclass
class Projector:
    body: object
    captures: dict = field(default_factory=dict)  # closure name -> local whose reference it captured
    owned: dict = field(default_factory=dict)     # closure name -> (BoxT, value) moved into the closure
    calls: int = 0


A, CALL, LOAN, H, STATIC, GBORROW = "'a", "'call", "'loan", "'h", "'static", "'g"
STABLE = ('box', 'borrowed')
WEAKENED = set()  # rules switched off by the mutation self-check only


class Lifetimes:
    def __init__(self, facts=()):
        self.facts = set(facts)

    def add(self, longer, shorter):
        self.facts.add((longer, shorter))

    def outlives(self, a, b):
        if a == b or a == STATIC:
            return True
        seen, todo = {a}, [a]
        while todo:
            x = todo.pop()
            for longer, shorter in self.facts:
                if longer == x and shorter not in seen:
                    if shorter == b:
                        return True
                    seen.add(shorter)
                    todo.append(shorter)
        return False

    def meet(self, a, b):
        m = f'min({a}, {b})'
        self.add(a, m)
        self.add(b, m)
        return m


def lifetimes_in(ty):
    if isinstance(ty, RefT):
        return {ty.lt} | lifetimes_in(ty.inner)
    if isinstance(ty, (BoxT,)):
        return lifetimes_in(ty.inner)
    if isinstance(ty, ListT):
        return lifetimes_in(ty.elem)
    if isinstance(ty, Struct):
        return set().union(*(lifetimes_in(t) for _, t in ty.fields)) if ty.fields else set()
    return set()


def check_outlives_bound(ty, region, what):
    lts = Lifetimes()
    for lt in lifetimes_in(ty):
        if not lts.outlives(lt, region):
            raise Reject('outlives-bound', f'{what}: {region} fails because {lt} does not outlive {region}')


@dataclass
class CallCx:
    root_ty: object  # the guard's original root type, for GuardSelf
    kind: str
    T: object
    param_lt: str
    captures: dict   # name -> (type, lifetime)
    owned: dict      # name -> BoxT
    rules: bool = True


def type_ref(term, cx):
    """Type `term` as a reference `&'lt X`; return (X, 'lt, origin)."""
    def need(ty, cls):
        if not isinstance(ty, cls):
            raise Reject('ill-typed', f'{term} on {ty}')
        return ty

    if isinstance(term, Param):
        return cx.T, cx.param_lt, 'param'
    if isinstance(term, (Field, SelfView)):
        ty, lt, origin = type_ref(term.base, cx)
        st = need(ty, Struct)
        if isinstance(term, Field):
            name = term.name
            if name not in dict(st.fields):
                raise Reject('ill-typed', f'{st.name} has no field {name}')
        else:
            if term.method not in dict(st.views):
                raise Reject('ill-typed', f'{st.name} has no view {term.method}')
            name = dict(st.views)[term.method]
        revokers = [op for op, f in st.revokers if f == name]
        if revokers and cx.rules and 'revocable' not in WEAKENED:
            how = f'`{term.method}(&self) -> &X from self`' if isinstance(term, SelfView) else f'field {name}'
            raise Reject('revocable-backing', f'{st.name} {how}: {revokers[0]} can replace {name} through &self')
        fty = st.field(name)
        if isinstance(term, SelfView):
            return need(fty, BoxT).inner, lt, origin
        return fty, lt, origin
    if isinstance(term, Deref):
        ty, lt, origin = type_ref(term.base, cx)
        if isinstance(ty, BoxT):
            return ty.inner, lt, origin  # a shared borrow of a Box keeps its heap block alive
        if isinstance(ty, RefT):
            return ty.inner, ty.lt, origin
        raise Reject('ill-typed', f'deref of {ty}')
    if isinstance(term, Elem):
        ty, lt, origin = type_ref(term.base, cx)
        return need(ty, ListT).elem, lt, origin  # the child buffer is frozen while the list is borrowed
    if isinstance(term, Temp):
        return term.ty, CALL, 'local-temporary'
    if isinstance(term, Capture):
        ty, lt = cx.captures[term.name]
        return ty, lt, 'static-capture' if lt == STATIC else 'short-capture'
    if isinstance(term, Owned):
        return cx.owned[term.name].inner, CALL, 'consumed-capture'
    if isinstance(term, GuardSelf):
        ty = {'box': BoxT(cx.root_ty), 'borrowed': RefT(H, cx.root_ty), 'inline': cx.root_ty}[cx.kind]
        return ty, "'guard_move", 'moving-guard'
    if isinstance(term, FromIntAddr):
        ty, lt, origin = type_ref(term.base, cx)
        if cx.rules:
            raise Reject('no-provenance', 'Addr::fromInt(intrinsic::refAddr(..)) carries no loan; a view needs a borrow')
        return ty, lt, origin
    raise Reject('ill-typed', str(term))


def call_lifetimes(captures):
    lts = Lifetimes([(A, CALL), ("'guard_move", CALL), (H, LOAN)])
    for _, lt in captures.values():
        lts.add(lt, CALL)
    return lts


def check_projector(kind, root_ty, T, U, proj, locals_, try_, packed=True):
    """`for<'a> Fn(self, &'a T) -> &'a U` checked with 'a rigid, then 'a := 'loan.

    With packed=False, 'a is the map body's own reborrow of the consumed guard,
    which is what the compiler can express today (probe pack_return)."""
    captures = {n: locals_[v] for n, v in proj.captures.items()}
    owned = {n: t for n, (t, _) in proj.owned.items()}
    param_lt = A if packed else "'reborrow"
    cx = CallCx(root_ty, kind, T, param_lt, captures, owned)
    lts = call_lifetimes(captures)
    lts.add("'reborrow", CALL)
    body = proj.body
    if try_:
        if isinstance(body, None_):
            return None
        body = getattr(body, 'inner', None) if isinstance(body, Some_) else None
        if body is None:
            raise Reject('ill-typed', 'tryMap projector must return Option<&U>')
    elif isinstance(body, (Some_, None_)):
        raise Reject('ill-typed', 'map projector must return &U')
    ty, lt, origin = type_ref(body, cx)
    if ty != U:
        raise Reject('ill-typed', f'projector returns &{ty}, declared U = {U}')
    if packed:
        if not lts.outlives(lt, A) and 'hrtb' not in WEAKENED:
            raise Reject(f'hrtb:{origin}', f'result lives for {lt}, which does not outlive every caller-chosen {A}')
        return LOAN  # sound because the result outlives any 'a; the guard packs 'loan existentially
    if not lts.outlives(lt, H):
        raise Reject('short-into-long', f'view lives for {lt} but Guard<{H}, U> stores it for {H}')
    return lt


# ---------------------------------------------------------------------------
# Part B: static program checker
# ---------------------------------------------------------------------------

@dataclass
class GS:
    kind: str
    root_ty: object
    ty: object
    loan: int
    optional: bool = False
    alive: bool = True


@dataclass
class RS:
    guard: str
    ty: object
    lt: str
    valid: bool = True
    rule: str = ''


class StaticChecker:
    def __init__(self):
        self.roots, self.locals, self.guards, self.refs = {}, {}, {}, {}
        self.ended = set()
        self.loans = itertools.count(1)
        self.lts = Lifetimes([(H, LOAN)])

    def run(self, prog):
        for op in prog:
            getattr(self, 'op_' + op[0])(*op[1:])
        return self

    def live(self, g):
        if g not in self.guards or not self.guards[g].alive:
            raise Reject('use-after-move', f'guard {g} was moved or released')
        return self.guards[g]

    def kill(self, g, rule):
        self.guards[g].alive = False
        if 'invalidate' in WEAKENED:
            return
        for rs in self.refs.values():
            if rs.guard == g and rs.valid:
                rs.valid, rs.rule = False, rule

    def op_root(self, var, kind, ty, value):
        check_outlives_bound(ty, H, f'T = {getattr(ty, "name", ty)}')
        self.roots[var] = (kind, ty)

    def op_local(self, var, ty, value, lt):
        self.locals[var] = (ty, lt)

    def op_end(self, var):
        # A capture's lifetime was already checked against 'a at map; only a second end is wrong.
        if var in self.ended:
            raise Reject('use-after-move', f'local {var} already ended')
        self.ended.add(var)

    def op_acquire(self, g, root):
        kind, ty = self.roots[root]
        self.guards[g] = GS(kind, ty, ty, next(self.loans))

    def op_map(self, g2, g, proj, U, try_=False):
        gs = self.live(g)
        if gs.optional:
            raise Reject('ill-typed', 'map of an Option<Guard>')
        if gs.kind not in STABLE and 'stable' not in WEAKENED:
            raise Reject('unstable-root', f'{gs.kind} root moves with the guard; only Box or a borrowed root is stable')
        for var in proj.captures.values():
            if var in self.ended:
                raise Reject('use-after-move', f'captured local {var} already ended')
        check_projector(gs.kind, gs.root_ty, gs.ty, U, proj, self.locals, try_)
        check_outlives_bound(U, H, f'U = {getattr(U, "name", U)}')
        self.kill(g, 'outlives-guard-borrow')
        self.guards[g2] = GS(gs.kind, gs.root_ty, U, gs.loan, optional=try_)

    def op_try_map(self, g2, g, proj, U):
        self.op_map(g2, g, proj, U, try_=True)

    def op_deref(self, r, g):
        gs = self.live(g)
        if gs.optional:
            raise Reject('ill-typed', 'deref of an Option<Guard>')
        # deref(&'g Guard<'h, U>) -> &min('g, 'loan) U, even for a 'static view.
        self.refs[r] = RS(g, gs.ty, self.lts.meet(GBORROW, LOAN))

    def op_read(self, r, expect_value=None):
        rs = self.refs[r]
        if not rs.valid:
            raise Reject(rs.rule, f'{r} is used after its guard borrow ended')

    def op_move(self, g2, g):
        gs = self.live(g)
        self.kill(g, 'outlives-guard-borrow')
        self.guards[g2] = replace(gs, alive=True)

    def op_release(self, g):
        self.live(g)
        self.kill(g, 'use-after-release')

    def op_event(self, root, path, value):
        pass  # &self methods and invariant events are allowed while read loans are live

    def op_return(self, r, expect_value=None):
        self.op_read(r)
        if not self.lts.outlives(self.refs[r].lt, H):
            raise Reject('outlives-guard-borrow', f'{self.refs[r].lt} ends inside this function')

    def op_try_write(self, root, expect_ok):
        pass


# ---------------------------------------------------------------------------
# Part B: machine with allocations, moves and loans
# ---------------------------------------------------------------------------

@dataclass
class BoxPtr:
    alloc: int


@dataclass
class ListV:
    alloc: int


@dataclass
class RefV:
    addr: tuple


@dataclass
class Owner:
    kind: str
    ty: object
    count: int = 0
    releases: int = 0
    store: object = None


@dataclass
class Loan:
    owner: Owner
    live: bool = True


@dataclass
class GV:
    kind: str
    root_ty: object
    ty: object
    slot: int
    loan: Loan
    view: tuple


class Machine:
    def __init__(self):
        self.allocs, self.next = {}, 1
        self.owners, self.locals, self.guards, self.refs = {}, {}, {}, {}
        self.writes, self.reads, self.addresses = [], [], {}
        self.local_types = {}

    def run(self, prog):
        for op in prog:
            getattr(self, 'op_' + op[0])(*op[1:])
        return self

    def alloc(self, kind, value):
        aid, self.next = self.next, self.next + 1
        self.allocs[aid] = {'kind': kind, 'value': value, 'live': True}
        return aid

    def free(self, aid):
        a = self.allocs[aid]
        if not a['live']:
            raise Fault('double-free', f'{a["kind"]} {aid}')
        a['live'] = False

    def load(self, addr):
        aid, path = addr
        a = self.allocs[aid]
        if not a['live']:
            raise Fault('dangling', f'{a["kind"]} allocation {aid} was freed')
        v = a['value']
        for step in path:
            v = v[step]
        return v

    def store(self, addr, value):
        aid, path = addr
        a = self.allocs[aid]
        if not a['live']:
            raise Fault('dangling', f'{a["kind"]} allocation {aid} was freed')
        if not path:
            a['value'] = value
            return
        v = a['value']
        for step in path[:-1]:
            v = v[step]
        v[path[-1]] = value

    def build(self, ty, value):
        if isinstance(ty, Struct):
            return {f: self.build(t, value[f]) for f, t in ty.fields}
        if isinstance(ty, BoxT):
            return BoxPtr(self.alloc('heap', self.build(ty.inner, value)))
        if isinstance(ty, ListT):
            return ListV(self.alloc('buffer', [self.build(ty.elem, x) for x in value]))
        return value

    def materialize(self, v):
        if isinstance(v, BoxPtr):
            return self.materialize(self.load((v.alloc, ())))
        if isinstance(v, ListV):
            return [self.materialize(x) for x in self.load((v.alloc, ()))]
        if isinstance(v, RefV):
            return self.materialize(self.load(v.addr))
        if isinstance(v, dict):
            return {k: self.materialize(x) for k, x in v.items()}
        return v

    def guard(self, g):
        if g not in self.guards:
            raise Fault('use-after-move', g)
        return self.guards[g]

    def op_root(self, var, kind, ty, value):
        owner = Owner(kind, ty)
        if kind == 'box':
            owner.store = self.build(BoxT(ty), value)
        elif kind == 'borrowed':
            owner.store = self.alloc('owner', self.build(ty, value))
        else:
            owner.store = self.build(ty, value)
        self.owners[var] = owner

    def op_local(self, var, ty, value, lt):
        self.locals[var] = (self.alloc('local', self.build(ty, value)), ())
        self.local_types[var] = ty

    def op_end(self, var):
        self.free(self.locals[var][0])

    def op_acquire(self, g, root):
        owner = self.owners[root]
        owner.count += 1
        rootval = {'box': owner.store, 'borrowed': RefV((owner.store, ())), 'inline': owner.store}[owner.kind]
        slot = self.alloc('guard', {'root': rootval})
        view = {'box': (getattr(rootval, 'alloc', None), ()), 'borrowed': (owner.store, ()),
                'inline': (slot, ('root',))}[owner.kind]
        self.guards[g] = GV(owner.kind, owner.ty, owner.ty, slot, Loan(owner), view)

    def eval(self, term, gv, proj, frame):
        if isinstance(term, Param):
            return gv.view, gv.ty
        if isinstance(term, (Field, SelfView)):
            addr, ty = self.eval(term.base, gv, proj, frame)
            name = term.name if isinstance(term, Field) else dict(ty.views)[term.method]
            addr = (addr[0], addr[1] + (name,))
            if isinstance(term, SelfView):
                return (self.load(addr).alloc, ()), ty.field(name).inner
            return addr, ty.field(name)
        if isinstance(term, Deref):
            addr, ty = self.eval(term.base, gv, proj, frame)
            v = self.load(addr)
            return ((v.alloc, ()), ty.inner) if isinstance(v, BoxPtr) else (v.addr, ty.inner)
        if isinstance(term, Elem):
            addr, ty = self.eval(term.base, gv, proj, frame)
            return (self.load(addr).alloc, (term.index,)), ty.elem
        if isinstance(term, Temp):
            aid = self.alloc('temporary', self.build(term.ty, term.value))
            frame.append(aid)
            return (aid, ()), term.ty
        if isinstance(term, Capture):
            var = proj.captures[term.name]
            return self.locals[var], self.local_types[var]
        if isinstance(term, Owned):
            return (frame.owned[term.name], ()), proj.owned[term.name][0].inner
        if isinstance(term, GuardSelf):
            ty = {'box': BoxT(gv.root_ty), 'borrowed': RefT(H, gv.root_ty), 'inline': gv.root_ty}[gv.kind]
            return (gv.slot, ('root',)), ty
        if isinstance(term, FromIntAddr):
            return self.eval(term.base, gv, proj, frame)
        if isinstance(term, Some_):
            return self.eval(term.inner, gv, proj, frame)
        if isinstance(term, None_):
            return None, None
        raise AssertionError(term)

    def release(self, gv):
        gv.loan.live = False
        gv.loan.owner.count -= 1
        gv.loan.owner.releases += 1
        self.free(gv.slot)

    def move_slot(self, gv):
        slot = self.alloc('guard', copy.copy(self.load((gv.slot, ()))))  # a Box moves as its pointer word
        self.free(gv.slot)
        return slot

    def op_map(self, g2, g, proj, U, try_=False):
        gv = self.guard(g)
        del self.guards[g]
        frame_owned = {n: self.alloc('closure', self.build(t.inner, v)) for n, (t, v) in proj.owned.items()}

        class Frame(list):
            owned = frame_owned
        frame = Frame()
        proj.calls += 1
        view, _ = self.eval(proj.body, gv, proj, frame)
        for aid in frame:
            self.free(aid)  # the callback's temporaries end with the call
        for aid in frame_owned.values():
            self.free(aid)  # the single call consumes the closure and its captures
        slot = self.move_slot(gv)
        new = GV(gv.kind, gv.root_ty, U, slot, gv.loan, view)
        if try_ and view is None:
            self.release(new)  # tryMap(None) drops the guard: exactly one release
            return
        self.guards[g2] = new

    def op_try_map(self, g2, g, proj, U):
        self.op_map(g2, g, proj, U, try_=True)

    def op_deref(self, r, g):
        gv = self.guard(g)
        if not gv.loan.live:
            raise Fault('loan-released', g)
        self.refs[r] = (gv.view, gv.loan)
        self.addresses.setdefault(r, gv.view)

    def op_read(self, r, expect_value=None):
        addr, loan = self.refs[r]
        if not loan.live:
            raise Fault('loan-released', f'{r} read after its loan was returned')
        value = self.materialize(self.load(addr))
        self.reads.append(value)
        if expect_value is not None and value != expect_value:
            raise Fault('stale-read', f'{r} = {value!r}, expected {expect_value!r}')

    def op_move(self, g2, g):
        gv = self.guard(g)
        del self.guards[g]
        self.guards[g2] = replace(gv, slot=self.move_slot(gv))

    def op_release(self, g):
        gv = self.guard(g)
        del self.guards[g]
        self.release(gv)

    def op_event(self, root, path, value):
        owner = self.owners[root]
        base = (owner.store.alloc, ()) if owner.kind == 'box' else (owner.store, ())
        addr = (base[0], base[1] + tuple(path))
        ty = owner.ty
        for step in path:
            ty = ty.field(step)
        old = self.load(addr)
        self.store(addr, self.build(ty, value))
        self.free(old.alloc)

    def op_return(self, r, expect_value=None):
        for g in list(self.guards):
            self.op_release(g)  # function exit drops the local guard
        self.op_read(r, expect_value)

    def op_try_write(self, root, expect_ok):
        ok = self.owners[root].count == 0
        self.writes.append(ok)
        if ok != expect_ok:
            raise Fault('observation', f'try_write({root}) = {ok}')


def static_verdict(prog):
    try:
        StaticChecker().run(prog)
        return None
    except Reject as exc:
        return exc


def dynamic_outcome(prog):
    m = Machine()
    try:
        m.run(prog)
        return m, None
    except Fault as exc:
        return m, exc


# ---------------------------------------------------------------------------
# Part B: scenarios
# ---------------------------------------------------------------------------

INT, STR = Atom('Int'), Atom('String')
INNER = Struct('Inner', (('val', INT),))
CELL = Struct('Cell<Box<Inner>>', (('slot', BoxT(INNER)),), views=(('get', 'slot'),), revokers=(('Cell::replace', 'slot'),))
PROTO = Struct('Protocol<Box<Inner>>', (('state', BoxT(INNER)),), views=(('current', 'state'),),
               revokers=(('shared-invariant event advance', 'state'),))
FROZEN = Struct('Frozen<Box<Inner>>', (('data', BoxT(INNER)),), views=(('get', 'data'),))
REC = Struct('Record', (('id', INT), ('names', ListT(STR)), ('data', BoxT(INNER)),
                        ('cache', CELL), ('proto', PROTO), ('frozen', FROZEN)))
REC_VALUE = {'id': 7, 'names': ['alpha', 'beta', 'gamma'], 'data': {'val': 42},
             'cache': {'slot': {'val': 1}}, 'proto': {'state': {'val': 2}}, 'frozen': {'data': {'val': 3}}}


def base(kind='box'):
    return [('root', 'rc', kind, REC, REC_VALUE), ('acquire', 'g0', 'rc')]


def mapped(proj, U, kind='box', tail=(), pre=()):
    return [*pre, *base(kind), ('map', 'g1', 'g0', proj, U), ('deref', 'r', 'g1'), *tail]


def positive_cases():
    cases = {}
    for kind in STABLE:
        cases[f'field projection ({kind} root)'] = (
            mapped(Projector(Field(Param(), 'id')), INT, kind, [('read', 'r', 7), ('release', 'g1')]), None)
    cases['child buffer Record -> List<String> -> element'] = (
        mapped(Projector(Elem(Field(Param(), 'names'), 1)), STR, tail=[('read', 'r', 'beta'), ('release', 'g1')]), None)
    chain = [*base(), ('map', 'g1', 'g0', Projector(Field(Param(), 'data')), BoxT(INNER)),
             ('map', 'g2', 'g1', Projector(Deref(Param())), INNER),
             ('map', 'g3', 'g2', Projector(Field(Param(), 'val')), INT),
             ('deref', 'r', 'g3'), ('read', 'r', 42), ('try_write', 'rc', False), ('release', 'g3'),
             ('try_write', 'rc', True)]
    cases['chained mapping'] = (chain, None)
    moved = [*base(), ('map', 'g1', 'g0', Projector(Field(Deref(Field(Param(), 'data')), 'val')), INT),
             ('deref', 'before', 'g1'), ('read', 'before', 42),
             ('move', 'g2', 'g1'), ('move', 'g3', 'g2'), ('deref', 'r', 'g3'), ('read', 'r', 42), ('release', 'g3')]
    cases['moving the mapped guard before deref'] = (moved, None)
    static = [('local', 'banner', STR, 'tersus', STATIC), *base(),
              ('map', 'g1', 'g0', Projector(Capture('b'), captures={'b': 'banner'}), STR),
              ('deref', 'r', 'g1'), ('read', 'r', 'tersus'), ('try_write', 'rc', False),
              ('release', 'g1'), ('try_write', 'rc', True)]
    cases["&'static projection keeps the release obligation"] = (static, None)
    cases['&self view whose backing no &self method revokes'] = (
        mapped(Projector(SelfView(Field(Param(), 'frozen'), 'get')), INNER, tail=[('read', 'r', {'val': 3})]), None)
    cases['&Cell itself (not its contents) is stable'] = (
        mapped(Projector(Field(Param(), 'cache')), CELL,
               tail=[('event', 'rc', ('cache', 'slot'), {'val': 9}), ('read', 'r', {'slot': {'val': 9}})]), None)
    cases['tryMap(None) releases exactly one local borrow'] = (
        [*base(), ('try_write', 'rc', False), ('try_map', 'g1', 'g0', Projector(None_()), INT),
         ('try_write', 'rc', True)], None)
    cases['tryMap(Some) keeps the loan'] = (
        [*base(), ('try_map', 'g1', 'g0', Projector(Some_(Field(Param(), 'id'))), INT), ('try_write', 'rc', False)], None)
    return cases


def negative_cases():
    short = [('local', 's', STR, 'short', "'s")]
    return {
        'projecting into a local temporary': (
            mapped(Projector(Temp(INT, 5)), INT, tail=[('read', 'r')]), 'hrtb:local-temporary', 'dangling'),
        'projecting into the moving guard struct itself': (
            mapped(Projector(GuardSelf()), BoxT(REC), tail=[('read', 'r')]), 'hrtb:moving-guard', 'dangling'),
        'short-lived capture escaped via Option<&U>': (
            [*short, *base(), ('try_map', 'g1', 'g0', Projector(Some_(Capture('c')), captures={'c': 's'}), STR),
             ('end', 's'), ('deref', 'r', 'g1'), ('read', 'r')], 'hrtb:short-capture', 'dangling'),
        "reference into the projector's consumed capture (Box<U>)": (
            mapped(Projector(Owned('own'), owned={'own': (BoxT(STR), 'owned')}), STR, tail=[('read', 'r')]),
            'hrtb:consumed-capture', 'dangling'),
        '&self -> &X from self revoked by another &self method': (
            mapped(Projector(SelfView(Field(Param(), 'cache'), 'get')), INNER,
                   tail=[('event', 'rc', ('cache', 'slot'), {'val': 9}), ('read', 'r')]), 'revocable-backing', 'dangling'),
        '&self -> &X from self revoked by a shared-invariant event': (
            mapped(Projector(SelfView(Field(Param(), 'proto'), 'current')), INNER, 'borrowed',
                   tail=[('event', 'rc', ('proto', 'state'), {'val': 8}), ('read', 'r')]), 'revocable-backing', 'dangling'),
        'use after guard release while the handle remains alive': (
            mapped(Projector(Field(Param(), 'id')), INT, 'borrowed',
                   tail=[('release', 'g1'), ('try_write', 'rc', True), ('read', 'r')]), 'use-after-release', 'loan-released'),
        "deref outliving &'g guard": (
            mapped(Projector(Field(Param(), 'id')), INT, tail=[('return', 'r', 7)]), 'outlives-guard-borrow', 'loan-released'),
        'moving an inline non-stable root': (
            mapped(Projector(Field(Param(), 'id')), INT, 'inline', tail=[('move', 'g2', 'g1'), ('deref', 'r2', 'g2'),
                                                                        ('read', 'r2')]), 'unstable-root', 'dangling'),
    }


def extra_negative_cases():
    short_t = Struct('Noted', (('note', RefT("'s", STR)),))
    return {
        "T: 'h bound": ([('root', 'rc', 'box', short_t, {'note': None})], 'outlives-bound'),
        'view rebuilt from refAddr/Addr::fromInt': (mapped(Projector(FromIntAddr(Param())), REC), 'no-provenance'),
        'map of a released guard': ([*base(), ('release', 'g0'), ('map', 'g1', 'g0', Projector(Param()), REC)],
                                    'use-after-move'),
    }


# ---------------------------------------------------------------------------
# Part B: erasure
# ---------------------------------------------------------------------------

BLOCK_PRODUCERS = {
    'Addr::alloc': lambda q: q['fresh'],
    'Block::split': lambda q: q['same_elem'] and q['whole_slots'],
    'Block::cast': lambda q: q['whole_allocation'],
    'Block::assumeRaw': lambda q: True,
}
TRUSTED = {'Block::assumeRaw'}


def erase_guard(root_kind, view_repr='borrow'):
    """Physical layout of Guard<'h, U> after ghost erasure (M/erase, M/ownership)."""
    fields = []
    if root_kind == 'box':
        fields.append(('root', 'ptr', True))        # Box<T>: one pointer word; drop releases the root
    elif root_kind == 'borrowed':
        fields.append(('root.owner', 'ptr', True))  # Ref<'h, T>: owner pointer; ghost CellPerm erased
    else:
        raise Reject('unstable-root', root_kind)
    # 'loan is a lifetime and the loan token is ghost: neither has a runtime word.
    if view_repr == 'borrow':
        fields.append(('view', 'ptr', False))       # &'loan U lowers to an opaque pointer, no drop glue
    else:
        # A projected sub-place of a borrowed T: not fresh, not slots of T, not a whole allocation.
        q = {'fresh': False, 'same_elem': False, 'whole_slots': False, 'whole_allocation': False}
        producers = {p for p, ok in BLOCK_PRODUCERS.items() if ok(q)}
        if producers <= TRUSTED:
            raise Reject('fabricated-block', f'only {sorted(producers)} could produce Block<U> for a projected view')
        fields.append(('view.addr', 'ptr', False))
    layout = [(name, ty, 8 * i) for i, (name, ty, _) in enumerate(fields)]
    return {'layout': layout, 'size': 8 * len(fields), 'view_offset': dict((n, o) for n, _, o in layout)['view'],
            'drops': [name for name, _, d in fields if d]}


# ---------------------------------------------------------------------------
# Part B: driver
# ---------------------------------------------------------------------------

def check_box_stability():
    m = Machine()
    box = m.build(BoxT(INNER), {'val': 1})
    slot = m.alloc('stack', {'b': box, 'inline': {'val': 2}})
    heap_before, inline_before = (box.alloc, ()), (slot, ('inline',))
    moved = m.alloc('stack', copy.copy(m.load((slot, ()))))
    m.free(slot)
    expect(m.load((moved, ('b',))).alloc == box.alloc, 'moving a Box must keep its heap address')
    expect(m.materialize(m.load(heap_before)) == {'val': 1}, 'heap view survives the move')
    try:
        m.load(inline_before)
        raise AssertionError('an inline value must not keep its address across a move')
    except Fault as exc:
        expect(exc.kind == 'dangling', exc)


def check_case(name, prog, rule, fault):
    verdict = static_verdict(prog)
    machine, outcome = dynamic_outcome(prog)
    if rule is None:
        expect(verdict is None, (name, 'rejected', verdict))
        expect(outcome is None, (name, 'faulted', outcome))
    else:
        expect(verdict is not None and verdict.rule == rule, (name, 'expected', rule, verdict))
        if fault is not None:
            expect(outcome is not None and outcome.kind == fault, (name, 'unchecked run', fault, outcome))
    return machine, verdict, outcome


def enumerate_terms():
    atoms = [Param(), Temp(INT, 5), Capture('short'), Capture('forever'), Owned('own'), GuardSelf(),
             FromIntAddr(Param())]
    steps = [lambda t, f=f: Field(t, f) for f, _ in REC.fields] + [
        lambda t: Field(t, 'slot'), lambda t: Field(t, 'state'), lambda t: Field(t, 'data'), lambda t: Field(t, 'val'),
        Deref, lambda t: Elem(t, 0), lambda t: SelfView(t, 'get'), lambda t: SelfView(t, 'current')]
    level, out = list(atoms), list(atoms)
    for _ in range(3):
        level = list(dict.fromkeys(s(t) for t in level for s in steps))
        out.extend(level)
    return list(dict.fromkeys(out))


def shape(term, kind):
    cx = CallCx(REC, kind, REC, A, {'c': (STR, "'s"), 'f': (STR, STATIC)}, {'own': BoxT(STR)}, rules=False)
    term = {Capture('short'): Capture('c'), Capture('forever'): Capture('f')}.get(term, term)
    try:
        return type_ref(rebind(term), cx)[0]
    except Reject:
        return None


def rebind(term):
    if isinstance(term, Capture):
        return Capture({'short': 'c', 'forever': 'f'}.get(term.name, term.name))
    if isinstance(term, (Field, Deref, Elem, SelfView, FromIntAddr)):
        return replace(term, base=rebind(term.base))
    return term


def bounded_soundness():
    tokens = ['read', 'move', 'release', 'event_cache', 'event_proto', 'end_short', 'rederef']
    seqs = [s for n in range(4) for s in itertools.product(tokens, repeat=n)]
    accepted = rejected = faulted_rejected = 0
    for kind in ('box', 'borrowed', 'inline'):
        for term in enumerate_terms():
            U = shape(term, kind)
            if U is None:
                continue
            for seq in seqs:
                prog = [('local', 's', STR, 'short', "'s"), ('local', 'z', STR, 'forever', STATIC), *base(kind),
                        ('map', 'g1', 'g0', Projector(rebind(term), captures={'c': 's', 'f': 'z'},
                                                      owned={'own': (BoxT(STR), 'owned')}), U),
                        ('deref', 'r', 'g1')]
                g, n = 'g1', 1
                for tok in seq:
                    if tok == 'read':
                        prog.append(('read', 'r'))
                    elif tok == 'move':
                        n += 1
                        prog.append(('move', f'g{n}', g))
                        g = f'g{n}'
                    elif tok == 'release':
                        prog.append(('release', g))
                    elif tok.startswith('event'):
                        if kind == 'inline':
                            continue
                        path = ('cache', 'slot') if tok == 'event_cache' else ('proto', 'state')
                        prog.append(('event', 'rc', path, {'val': 9}))
                    elif tok == 'end_short':
                        prog.append(('end', 's'))
                    else:
                        prog.extend([('deref', 'r', g), ('read', 'r')])
                verdict = static_verdict(prog)
                expect(verdict is None or verdict.rule != 'ill-typed', (term, seq, verdict))
                _, outcome = dynamic_outcome(prog)
                if verdict is None:
                    accepted += 1
                    expect(outcome is None, ('UNSOUND: accepted program faults', kind, term, seq, outcome))
                else:
                    rejected += 1
                    faulted_rejected += outcome is not None
    return accepted, rejected, faulted_rejected


def part_b(lowered):
    for name, (prog, rule) in positive_cases().items():
        check_case(name, prog, rule, None)
        print(f'model accept: {name}')
    cases = positive_cases()
    m, _ = dynamic_outcome(cases['chained mapping'][0])
    expect([p.calls for op in cases['chained mapping'][0] if op[0] == 'map' for p in [op[3]]] == [1, 1, 1],
           'each projector runs exactly once')
    expect(m.owners['rc'].releases == 1, 'chained guards release the root loan once')
    prog = cases['moving the mapped guard before deref'][0]
    m, _ = dynamic_outcome(prog)
    expect(m.addresses['before'] == m.addresses['r'], 'moving the guard keeps the projected address')
    expect(m.owners['rc'].releases == 1, 'moved guard releases once')
    prog = cases["&'static projection keeps the release obligation"][0]
    m, _ = dynamic_outcome(prog)
    expect(m.writes == [False, True] and m.owners['rc'].releases == 1, m.writes)
    lts = StaticChecker().run(prog[:5]).refs['r'].lt
    expect(lts == f'min({GBORROW}, {LOAN})', ("deref of a 'static view is still min('g, 'loan)", lts))
    prog = cases['tryMap(None) releases exactly one local borrow'][0]
    m, _ = dynamic_outcome(prog)
    proj = prog[3][3]
    expect(proj.calls == 1 and m.owners['rc'].releases == 1 and m.owners['rc'].count == 0, 'tryMap(None)')
    expect('g1' not in m.guards, 'tryMap(None) yields no guard')

    for name, (prog, rule, fault) in negative_cases().items():
        _, verdict, outcome = check_case(name, prog, rule, fault)
        print(f'model reject: {name}: {verdict.rule}; unchecked run faults: {outcome.kind}')
    for name, (prog, rule) in extra_negative_cases().items():
        verdict = static_verdict(prog)
        expect(verdict is not None and verdict.rule == rule, (name, rule, verdict))
        print(f'model reject: {name}: {verdict.rule}')
    # U: 'h is implied whenever the projector type-checks (U comes from T or a 'static capture),
    # so it is exercised directly.
    try:
        check_outlives_bound(RefT("'s", INT), H, "U = &'s Int")
        raise AssertionError("U: 'h must reject a short lifetime")
    except Reject as exc:
        expect(exc.rule == 'outlives-bound', exc)
    print("model reject: U: 'h bound: outlives-bound")

    # Without existential packing, 'a is the map body's reborrow: the same gap the compiler reports.
    try:
        check_projector('box', REC, REC, INT, Projector(Field(Param(), 'id')), {}, False, packed=False)
        raise AssertionError('unpacked instantiation must fail')
    except Reject as exc:
        expect(exc.rule == 'short-into-long', exc)
    print('model reject: unpacked instantiation of \'a (compiler probe pack_return): short-into-long')

    check_box_stability()
    print('model: moving Box<T> keeps the heap address; moving inline T does not')

    for kind in STABLE:
        model = erase_guard(kind)
        got = lowered[kind]
        expect(model['size'] == got['size'] and model['view_offset'] == got['view_offset'], (kind, model, got))
        expect(len(model['drops']) == len(got['drops']) == 1, (kind, model, got))
        print(f'model erasure ({kind} root): {model["layout"]} matches lowered size {got["size"]}, '
              f'view at {got["view_offset"]}, drop glue {got["drops"]}')
    try:
        erase_guard('box', 'addr+block')
        raise AssertionError('a Block<U> for a projected view must not be fabricated')
    except Reject as exc:
        expect(exc.rule == 'fabricated-block', exc)
    print('model reject: view as (Addr<U>, ghost Block<U>): fabricated-block')

    accepted, rejected, faulted = bounded_soundness()
    expect(accepted > 0 and rejected > 0, (accepted, rejected))
    print(f'model bounded soundness: {accepted} accepted programs ran without fault; '
          f'{rejected} rejected ({faulted} of them fault when run unchecked)')
    # Each rule is needed: switching it off lets the enumeration reach an accepted program that faults.
    for rule in ('hrtb', 'stable', 'invalidate', 'revocable'):
        WEAKENED.add(rule)
        try:
            bounded_soundness()
            raise RuntimeError(f'weakening {rule} went undetected')
        except AssertionError as exc:
            expect('UNSOUND' in str(exc), exc)
            print(f'model mutation: without {rule}: {exc.args[0][1]} root, {exc.args[0][2]}, '
                  f'ops {list(exc.args[0][3])} -> {exc.args[0][4].kind}')
        finally:
            WEAKENED.discard(rule)


def resolve_compiler(arg):
    if os.sep in arg:
        return str(Path(arg).resolve())
    return shutil.which(arg) or str(Path(arg).resolve())


def main():
    if len(sys.argv) != 2:
        print('usage: sync_projection_model.py <compiler>', file=sys.stderr)
        return 2
    lowered = part_a(resolve_compiler(sys.argv[1]))
    part_b(lowered)
    print('sync_projection_model: OK')
    return 0


if __name__ == '__main__':
    sys.exit(main())
