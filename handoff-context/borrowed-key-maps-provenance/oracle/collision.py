"""Closed hidden-route factor. Every arm probes 19.n.x before the next y."""
import laws
import oracle as m


# Independent lock tag, initial dependency/walk, opaque, load, probe after y,
# reachable owner targets after y. 12 and 16 deliberately use the same route.
N, X, Y = '19.n', '19.n.x', '19.n.x.y'
ARMS = [('11', N, True, False, Y, '234'), ('12', X, True, False, Y, '23'),
        ('13', X, False, False, Y, '2'), ('14', N, True, True, X, '234'),
        ('15', X, False, True, X, '23'), ('16', X, True, False, Y, '23')]


def seed(tag, start, opaque, stored, *_):
    s = m.widen(m.state([m.raw(start, m.S, opaque=opaque, extra=m.bounds(locks=[tag]))]))
    if start == N:
        s = m.project(s, 'x', ('x',))
    if stored:
        s = m.project(s, 'load', ('r',), stored=True)
    return s


def run(log):
    x = m.pack({'y': m.ref('a', '2'), 'z': m.ref('b', '3')})
    current = {'19': m.pack({'n': m.pack({'x': x, 'r': m.ref('c', '4')})})}
    samples = {}
    for subset in laws.powerset(ARMS, 1):
        seeds = [seed(*arm) for arm in subset]
        s = m.canonical(leaves=[((), m.Access())], guards=[g for arm in seeds for g in arm.guards])
        meaning = frozenset(tag for tag, *_ in subset)
        assert samples.setdefault(s, meaning) == meaning
        p = m.project(s, 'y', ('y',))
        assert m.widen(p) == p and not p.edges and p.access() == m.Access()
        for t in (X, Y, '2', '3', '4'):
            deps, locks = set(), set()
            for tag, start, _, _, probe, reached in subset:
                if t == probe or t in reached:
                    locks.add(tag)
                    deps.update([start, tag])
                    if t in reached:
                        deps.add(t)
            got = m.observe(p, current=current, keep=lambda _, v: v == t)
            assert got == (set(), set(), set(), (deps, locks)), (subset, t, got)
    log('collision: 63 nonempty subsets x 5 independent filter and walk checks')
    laws.laws('collision', samples, log)
    return dict(arms=ARMS, guards=[seed(*arm).guards for arm in ARMS])
