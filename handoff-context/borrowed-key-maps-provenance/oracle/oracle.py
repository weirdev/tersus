"""Small T1 domain. Paths are tuples of field tokens; places are dot-delimited strings."""
from collections import deque
from typing import Literal, NamedTuple

LIMIT = 8
S, X, U, E = 1, 2, 4, 8  # shared, exclusive, unresolved, deliberately excluded
EMPTY = frozenset()


class Bounds(NamedTuple):
    deps: frozenset = EMPTY
    locks: frozenset = EMPTY

    def __or__(self, b):
        return Bounds(self.deps | b.deps, self.locks | b.locks)

    def outside(self, owner):
        return Bounds(*(frozenset(t for t in xs if root(t) != owner) for xs in self))


def root(t):
    return t.split('.')[0]


def bounds(deps=(), locks=()):
    return Bounds(frozenset(deps) | frozenset(locks), frozenset(locks))


class Key(NamedTuple):
    bucket: tuple       # exact legacy bucket: () pool, ('i',) named i, ...
    supplier: tuple     # surviving source leaf; bucket is a prefix
    target: str
    opaque: bool        # supplying leaf encloses even unrepresented children


class Cell(NamedTuple):
    bits: int
    carried: Bounds = Bounds()
    enclosing: tuple = ()  # contributing outer root -> bounds, not typed candidates

    def __or__(self, c):
        return Cell(self.bits | c.bits, self.carried | c.carried,
                    folded(self.enclosing + c.enclosing))

    def under(self, context):
        if not context or self.bits == E:
            return self
        return self._replace(enclosing=folded(self.enclosing + context))

    def include(self, b, owner):
        for source, outer in self.enclosing:
            if source != owner:
                b |= outer
        return b


class Emission(NamedTuple):
    # Producer-local only. Canonical state stores ordinary (key, cell) pairs.
    key: Key
    cell: Cell


def raw(t, mode=None, bucket=(), *, supplier=None, opaque=False, extra=Bounds()):
    """One actual producer occurrence, BEFORE pooling. No occurrence => don't call."""
    supplier = bucket if supplier is None else supplier
    assert supplier[:len(bucket)] == bucket and len(supplier) <= LIMIT
    assert mode in (None, S, X, E) and (mode != E or extra == Bounds())
    # The lock has its own place. A later reborrow can change t without moving it.
    if mode == X:
        extra |= bounds(locks=[t])
    return Emission(Key(bucket, supplier, t, opaque), Cell(U if mode is None else mode, extra))


def resolve(t, c):
    """None = nothing retained. The boolean is an outstanding fallback obligation."""
    if not c.bits & (S | X | U):
        return None
    return c.carried | bounds([t]), bool(c.bits & U)


def discharge(t, decision):
    known, hole = decision
    return known | bounds(locks=[t]) if hole else known


class Alt(NamedTuple):
    binding: str        # definition site, not the local
    source: str
    mutable: bool
    target: str
    footprint: str
    chain: tuple = ()   # outermost to immediate parent


class Access(NamedTuple):
    alts: frozenset = EMPTY
    unknown: bool = True

    def __or__(self, a):
        return Access(self.alts | a.alts, self.unknown or a.unknown)


def contains(outer, inner):
    return (inner + '.').startswith(outer + '.')


def valid(a):
    sites = a.chain + (a.binding,)
    return (len(a.chain) <= LIMIT and all(sites) and len(set(sites)) == len(sites)
            and a.source == sites[0] and contains(a.footprint, a.target)
            and a.target.count('.') <= LIMIT and all(a.target.split('.')))


def authorized(child, parent):
    if child.unknown or parent.unknown or not child.alts or not parent.alts:
        return False
    if not all(valid(a) for a in child.alts | parent.alts):
        return False
    for c in child.alts:
        found = False
        for p in parent.alts:
            if not contains(p.footprint, c.footprint):
                if contains(c.footprint, p.footprint):
                    return False  # overlapping but broader than this parent
                continue
            found = True
            if (not contains(p.target, c.target) or c.source != p.source or
                    (c.mutable and not p.mutable) or
                    c.chain[:len(p.chain) + 1] != p.chain + (p.binding,)):
                return False
        if not found:
            return False
    return True


def folded(pairs):
    out = {}
    for k, v in pairs:
        out[k] = out[k] | v if k in out else v
    return tuple(sorted(out.items()))


class Route(NamedTuple):
    probe: str  # typed filter, not evidence of a dependency
    walk: str   # last supported current-owner place, a prefix of probe
    motion: Literal['fixed', 'filter', 'direct'] = 'fixed'

    def frozen(self):
        return Route(self.probe, self.walk)

    def projected(self, suffix):
        if self.motion == 'fixed':
            return self
        if self.probe.count('.') + len(suffix) > LIMIT:
            return self.frozen()
        probe = '.'.join((self.probe, *suffix))
        # An opaque referent can match the suffix without proving a narrower walk.
        return Route(probe, probe if self.motion == 'direct' else self.walk, self.motion)


class Guard(NamedTuple):
    seeds: tuple = ()   # Route -> zero-bit Cell; never follow backing dependencies

    def __or__(self, other):
        return Guard(folded(self.seeds + other.seeds))

    def under(self, context):
        return Guard(tuple((route, c.under(context)) for route, c in self.seeds))

    def frozen(self):
        # A suffix after a load describes the loaded referent, not this owner.
        return Guard(folded((route.frozen(), c) for route, c in self.seeds))

    def projected(self, suffix):
        if not suffix:
            return self
        return Guard(folded((route.projected(suffix), c) for route, c in self.seeds))


def opaque_edge(t, c, motion='fixed'):
    d = resolve(t, c)
    if d is None:
        return Guard()
    return Guard(((Route(t, t, motion), Cell(0, discharge(t, d), c.enclosing)),))


class State(NamedTuple):
    edges: tuple = ()   # Key -> Cell
    leaves: tuple = ()  # path -> Access; missing on a reachable arm spoils must-identity
    guards: tuple = ()  # enclosing prefix -> Guard, NEVER edge evidence
    fields: frozenset = EMPTY  # declared paths distinguish empty from unavailable

    def access(self, path=()):
        a = dict(self.leaves).get(path, Access())
        if any(path[:len(p)] == p for p, _ in self.guards):
            return Access(a.alts, True)
        return a


def canonical(edges=(), leaves=(), guards=(), fields=()):
    """Normalize independent facts. Never infer a relationship from their proximity."""
    return State(folded(edges), folded(leaves), folded(guards), frozenset(fields))


def state(edges=(), leaves=(), guards=(), fields=()):
    """One producer: bind its fresh emissions and explicitly supplied hidden children once."""
    fresh, bound = [], []
    for row in edges:
        (fresh if isinstance(row, Emission) else bound).append(row)
    outer = {}
    for k, c in fresh:
        if k.opaque and k.bucket == k.supplier:
            d = resolve(k.target, c)
            if d is not None:
                outer.setdefault(k.supplier, []).append((root(k.target), discharge(k.target, d)))
    if outer:
        def context(path):
            return folded(term for i in range(len(path)) for term in outer.get(path[:i], ()))
        fresh = [(k, c.under(context(k.supplier))) for k, c in fresh]
        guards = [(p, g.under(context(p))) for p, g in guards]
    return canonical(bound + fresh, leaves, guards, fields)


def join(a, b):
    x, y = dict(a.leaves), dict(b.leaves)
    access = ((p, x.get(p, Access()) | y.get(p, Access())) for p in x.keys() | y.keys())
    return canonical(a.edges + b.edges, access, a.guards + b.guards, a.fields | b.fields)


def ref(site, t, mutable=False, extra=Bounds()):
    a = Alt(site, site, mutable, t, t)
    return canonical([raw(t, X if mutable else S, extra=extra)],
                 [((), Access(frozenset([a]), False))])


def expire(s, site):
    def invalidate(a):
        if any(site in (x.binding, x.source, *x.chain) for x in a.alts):
            return Access(a.alts, True)
        return a
    return s._replace(leaves=tuple((p, invalidate(a)) for p, a in s.leaves))


def carrier(s):
    # Erasing an unselected field layout does not turn its pool into a referent.
    return bool(s.fields) or any(k.supplier for k, _ in s.edges)


def widen(s, *, suffix=(), lost=False):
    """Forget lineage, not a supported filter. Lost correspondence freezes both places."""
    seeds = [seed for path, g in s.guards for seed in (g.frozen() if path else g).seeds]
    opaque_motion = 'fixed' if carrier(s) else 'filter'
    for k, c in s.edges:
        motion = opaque_motion if k.opaque else 'direct'
        seeds.extend(opaque_edge(k.target, c, 'fixed' if k.supplier else motion).seeds)
    guard = Guard(folded(seeds))
    guard = guard.frozen() if lost else guard.projected(suffix)
    return canonical(leaves=[((), Access())], guards=[((), guard)])


def project(s, site, suffix, mutable=False, *, stored=False):
    """Direct reference reborrow, not carrier selection. Input targets are root edges."""
    a = s.access()
    if (stored or carrier(s) or any(k.target.count('.') + len(suffix) > LIMIT or
                                    (mutable and c.bits & S) for k, c in s.edges) or
            any(not valid(p) or p.target.count('.') + len(suffix) > LIMIT or
                (mutable and not p.mutable) for p in a.alts)):
        return widen(s, lost=True)
    if any(len(p.chain) >= LIMIT or site in (*p.chain, p.binding) for p in a.alts):
        return widen(s, suffix=suffix)
    def sub(t):
        return '.'.join((t, *suffix))
    alts = frozenset(Alt(site, p.source, mutable, sub(p.target), sub(p.target),
                         p.chain + (p.binding,)) for p in a.alts)
    rows = []
    for k, c in s.edges:
        # Project each legacy alternative, including a hole with no access record.
        keep = c.bits & (U | E)
        carried = c.carried
        if c.bits & (S | X):
            carried |= bounds([k.target])
            keep |= X if mutable else S
        rows.append((k._replace(target=sub(k.target)), Cell(keep, carried, c.enclosing)))
    guards = [(p, g.projected(suffix)) for p, g in s.guards]
    return canonical(rows, [((), Access(alts, a.unknown or not alts))], guards)


def pack(fields):
    """Construct disjoint fields, not a CFG join. Only the old pool feeds the new pool."""
    rows, leaves, guards, declared = [], [], [], set()
    for field, s in fields.items():
        f = (field,)
        declared.add(f)
        declared.update(f + p for p in s.fields if len(p) < LIMIT)
        for k, c in s.edges:
            child = k._replace(bucket=f + k.bucket, supplier=f + k.supplier)
            if len(child.supplier) > LIMIT:
                # Truncate only this supplier. A deep i must not obscure its sibling p.
                guard = opaque_edge(k.target, c)
                if guard.seeds:
                    guards.append((child.supplier[:LIMIT], guard))
                continue
            rows.append((child, c))
            if not k.bucket:
                rows.append((child._replace(bucket=()), c))
        for p, a in s.leaves:
            if len(p) < LIMIT:
                leaves.append((f + p, a))
            else:
                guards.append(((f + p)[:LIMIT], Guard()))
        guards.extend(((f + p)[:LIMIT], g.frozen() if len(p) >= LIMIT else g) for p, g in s.guards)
    return canonical(rows, leaves, guards, declared)


def select(s, field, forward=()):
    """forward = next fields explicitly populated from this selected bucket by the read."""
    f = (field,)
    rows = []
    guards = [(p[1:], g if p else g.frozen()) for p, g in s.guards if not p or p[:1] == f]
    for k, c in s.edges:
        if not k.supplier and k.opaque:
            g = opaque_edge(k.target, c)
            if g.seeds:
                guards.append(((), g))
        if k.bucket[:1] != f:
            continue  # discard outer pool and siblings, even at the same target
        child = k._replace(bucket=k.bucket[1:], supplier=k.supplier[1:])
        rows.append((child, c))
        if not child.bucket:
            for dest in forward:
                # A populated destination alone cannot give a root a named origin.
                if child.supplier[:1] == (dest,):
                    rows.append((child._replace(bucket=(dest,)), c))
    leaves = [(p[1:], a) for p, a in s.leaves if p[:1] == f]
    return canonical(rows, leaves, guards, (p[1:] for p in s.fields if len(p) > 1 and p[:1] == f))


def contents(current, t):
    """Root-indexed current owners. Missing projections are not known empties."""
    owner, *path = t.split('.')
    if owner not in current:
        return None  # terminal in the supplied closed graph
    s = current[owner]
    for field in path:
        sub = select(s, field)
        if (field,) not in s.fields and sub == State():
            raise LookupError(f'unavailable projection {t}')
        s = sub
    return s


class Result(NamedTuple):
    retained: frozenset  # newly retained targets; not an access set
    holes: frozenset     # target-level fallback actually used
    excluded: frozenset
    bounds: Bounds


class Input(NamedTuple):
    slot: str
    actual: str
    value: State        # mode and own place captured at the producer, before stores


def contributions(s, hidden, owner):
    for _, g in s.guards:
        for route, c in g.seeds:
            yield route.probe, route.walk, c.include(c.carried, owner), 0, True
    for k, c in s.edges:
        d = resolve(k.target, c)
        b = None if d is None else c.include(discharge(k.target, d), owner)
        yield k.target, k.target, b, c.bits, hidden


def receive(inputs, *, owner=None, prior=Bounds(), current=None, keep=lambda slot, t: True,
            skip=(), required=()):
    """Weak store. current maps owner roots to pre-call contents, required names known owners."""
    current = {} if current is None else current
    if set(required) - current.keys() or any(not o or '.' in o or not isinstance(s, State)
                                             for o, s in current.items()):
        raise ValueError('incomplete or non-root current owner map')
    retained, holes, excluded = set(), set(), set()
    total = prior
    for arg in inputs:
        pending = deque([(None, arg.value, Bounds(), False)])
        seen = {}
        while pending:
            place, s, inherited, hidden = pending.popleft()
            if place is not None:
                # A guard visit must not suppress a separate visible contribution.
                key = (place, hidden)
                grown = inherited | seen.get(key, Bounds())
                if seen.get(key) == grown:
                    continue
                seen[key] = inherited = grown
            for probe, walk, b, bits, opaque in contributions(s, hidden, owner):
                blocked = arg.slot in skip or root(walk) == owner
                if not opaque and (blocked or bits & E):
                    excluded.add(probe)
                if blocked or b is None:
                    continue
                via = inherited | b
                if keep(arg.slot, probe):
                    total |= via.outside(owner)
                    if not opaque:
                        retained.add(probe)
                        if bits & U:
                            holes.add(probe)
                child = contents(current, walk)
                if child is not None:
                    pending.append((walk, child, via, opaque))
    return Result(frozenset(retained), frozenset(holes), frozenset(excluded), total)


def observe(s, **kw):
    return receive([Input('0', 'value', s)], **kw)
