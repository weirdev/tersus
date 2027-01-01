"""Paired transfer controls; literal expectations are also portable test data."""
from itertools import permutations, product

import laws
import oracle as m
import witness


def effect(retained='', holes='', excluded='', deps='', locks=''):
    return (set(retained.split()), set(holes.split()), set(excluded.split()),
            (set(deps.split()), set(locks.split())))


def source(t, mode, deps='', locks=''):
    b = m.bounds(deps.split(), locks.split())
    if mode in ('&', '&mut'):
        return m.ref('loan:' + t, t, mode == '&mut', b)
    return m.state([m.raw(t, laws.MODES[mode], extra=b)])


def stores(log):
    out = []
    def case(name, args, want, current=None, typed=None, owner='10', prior=('27', ''), skip=()):
        # Each tuple supplies an occurrence, not a bag of places to match later.
        given = [m.Input(str(i), local, source(*row)) for i, (local, *row) in enumerate(args)]
        live = {t: m.state(edge for row in rows for edge in source(*row).edges)
                for t, rows in (current or {}).items()}
        for order in permutations(given):
            got = m.receive(order, owner=owner, prior=m.bounds(*(s.split() for s in prior)),
                            current=live, keep=lambda slot, t: typed is None or t in typed,
                            skip=skip)
            assert got == want, (name, got, want)
        out.append(dict(case=name, owner=owner, prior=prior, inputs=args, current=current or {},
                        keep=typed, skip=skip, expected=want))

    duo = {'31': [('19.n', 's', '', '19'), ('1', 's')]}
    for local, mode in [('31', 's'), ('32', '&'), ('39', '&mut')]:
        for route in ('typed', 'boundary'):
            args = [('26', '10', '&mut'), (local, '31', mode, '1' if local == '39' else '')]
            typed = ['19.n', '1'] if route == 'typed' else None
            want = effect('19.n 1' if typed else '31 19.n 1', '', '10', '27 31 19.n 19 1',
                          '19 31' if local == '39' else '19')
            case('putDuo-' + local + '-' + route, args, want, duo, typed)
    alias = [('37', '36', '&mut'), ('35', '18', '&mut', '', '1')]
    for now, mode in [('1', 'x'), ('2', 'x'), ('2', '?')]:
        mixed = mode == '?'
        args = alias + ([('5', '38', '&')] if mixed else [])
        locks = '1 18 27' + (' 2' if now == '2' else '')
        case('putLock-' + now + mode, args,
             effect('18 ' + now + (' 38' if mixed else ''), '2' if mixed else '', '36',
                    locks + (' 38' if mixed else ''), locks), {'18': [(now, mode)]},
             owner='36', prior=('', '27'))
    case('same-X', [('5', '1', 's', '19'), ('3', '1', 'x', '38')],
         effect('1', '', '', '1 19 27 38', '1'))
    case('same-hole', [('5', '1', 's', '19'), ('6', '1', '?'), ('7', '38', 's')],
         effect('1 38', '1', '', '1 19 27 38', '1'))
    case('different-hole', [('5', '1', 's', '19'), ('6', '2', '?')],
         effect('1 2', '2', '', '1 2 19 27', '2'))
    case('filtered-hole', [('5', '1', 's'), ('6', '2', '?', '', '23')],
         effect('1', '', '', '1 27'), typed=['1'])
    case('same-actual-two-slots', [('5', '1', 's'), ('5', '1', '?')],
         effect('1', '', '1', '1 27'), skip=('1',))
    case('self-via', [('26', '42.w', '?'), ('41', '38', 'x'), ('5', '1', 's', '', '42 19')],
         effect('1', '', '42.w 38', '1 19 27', '19'), owner='42', skip=('1',))
    case('prior-equal-lock', [('5', '1', 's'), ('6', '2', '-')],
         effect('1', '', '2', '1 27', '1'), prior=('27', '1'))
    case('cycle', [('35', '18', '&mut')], effect('1', '', '', '1 18 19 27 31', '18 19'),
         {'18': [('31', 's'), ('1', 's')], '31': [('18', 's', '', '19')]}, ['1'])
    both = [('26', '10', '&mut', '27'), ('44', '43', '&mut', '2'), ('5', '1', '&')]
    case('both-10', both, effect('43 1', '', '10', '1 2 27 43', '43'))
    case('both-43', both, effect('10 1', '', '43', '1 2 27 10', '10'), owner='43', prior=('2', ''))
    case('backing-is-not-evidence', [('5', '1', 's', '2'), ('6', '2', '?')],
         effect('1 2', '2', '', '1 2 27', '2'))
    log(f'store: {len(out)} literal vectors, all argument orders, including typed vs broad, stale owner, exclusions and cycle')
    return out


def projected_grid(log):
    """Closed graph: 18.i -> 2 -> 38; optional return 2 -> 18.i with lock 19."""
    p = m.project(m.ref('35', '18', True, m.bounds(locks=['1'])), 'q', ('i',))
    overflow = p
    for _ in range(m.LIMIT + 1):
        overflow = m.pack({'z': overflow})
    opaque = m.state([m.raw('18.i', m.S, opaque=True, extra=m.bounds(locks=['1', '18']))])
    hidden = [m.widen(p), m.select(opaque, 'r'), m.project(p, 's', ('r',), stored=True), overflow]
    visible = [p, m.join(hidden[0], p)]
    try:
        m.observe(p, current={}, required={'18'})
    except ValueError:
        pass
    else:
        raise AssertionError('omitted required owner was treated as empty')
    def edge(t, mode):
        return [] if mode == '.' else [m.raw(t, laws.MODES[mode])]
    rows = []
    for first, second, cycle in product('sx?-.', 'sx?-.', [False, True]):
        back = [m.raw('18.i', m.S, extra=m.bounds(locks=['19']))] if cycle else []
        graph = {'18': m.pack({'i': m.state(edge('2', first)), 'j': m.ref('bad', '9', True)}),
                 '2': m.state(edge('38', second) + back)}
        # Independent two-edge truth table. An unreachable second edge cannot contribute.
        want = effect('18.i', '', '', '1 18 18.i 27', '1 18 27')
        for t, mode in [('2', first), ('38', second)]:
            if mode == '-':
                want[2].add(t)
            if mode in '-.':
                break
            want[0].add(t)
            want[3][0].add(t)
            if mode in 'x?':
                want[3][1].add(t)
            if mode == '?':
                want[1].add(t)
            if t == '2' and cycle:
                for xs in want[3]:
                    xs.add('19')
        for cases, expected in [(visible, want), (hidden, (set(), set(), set(), want[3]))]:
            for s in cases:
                got = m.observe(s, current=graph, required={'18', '2'}, owner='36', prior=m.bounds(locks=['27']))
                assert got == expected, (first, second, cycle, got, expected)
        rows.append((first, second, cycle, want))
    log(f'projection grid: {len(rows)} owner graphs x 6 transfers, visible vs hidden and required-owner rejection')
    return rows


def carriers(log):
    self_edge = m.state([m.raw('42.w', m.E)])
    assert m.join(self_edge, self_edge) == self_edge
    assert m.observe(self_edge) == effect(excluded='42.w') != m.observe(m.State())
    hole_edge = m.join(self_edge, m.state([m.raw('42.w')]))
    assert m.resolve('42.w', hole_edge.edges[0][1]) == (m.bounds(['42.w']), True)
    assert m.observe(hole_edge).bounds.locks == {'42.w'}
    assert m.observe(hole_edge, owner='42') == effect(excluded='42.w')
    # Actual nested packing before/after joining; the only change is where A gets 2.
    def outer(s):
        return m.pack({'i': m.pack({'r': s})})
    refs = {k: m.ref(k, t) for k, t in zip('ABC', ['1', '2', '38'])}
    hole = m.raw('2')
    for pooled in (False, True):
        arms = dict(refs)
        if not pooled:
            arms['A'] = m.state(arms['A'].edges + (hole,), arms['A'].leaves)
        boxes = {k: outer(s) for k, s in arms.items()}
        if pooled:
            boxes['A'] = m.state(boxes['A'].edges + (hole,), boxes['A'].leaves)
        before = dict(witness.trees(arms, m.join))
        for tree, box in witness.trees(boxes, m.join):
            extracted = m.select(m.select(box, 'i', ['r']), 'r')
            assert extracted == before[tree]
            if not pooled:
                assert outer(before[tree]) == box
            assert m.observe(box).holes == {'2'}
            gap = '' if pooled else '2'
            assert m.observe(extracted, owner='10', prior=m.bounds(['27'])) == effect(
                '1 2 38', gap, '', '1 2 27 38', gap)
    # Opaque root of a packed child must neither fill i nor taint the outside sibling.
    opaque = witness.encoded(laws.A + laws.B + laws.C)
    box = m.pack({'w': opaque, 'b': refs['B']})
    assert m.select(box, 'b') == refs['B']
    assert m.select(box, 'w', ['i']) == opaque
    root_only = witness.encoded(laws.B)
    assert m.select(m.pack({'w': root_only}), 'w', ['i']) == root_only
    ir = m.select(m.select(opaque, 'i', ['r']), 'r')
    assert m.observe(ir) == effect(deps='1 2', locks='2') and ir.access().unknown
    # A missing split row is not an absent legacy occurrence; equal sibling b stays clean.
    a = m.state([m.raw('1')])
    pair = m.join(m.pack({'a': a, 'b': refs['A']}), m.pack({'a': refs['A'], 'b': refs['A']}))
    assert m.observe(pair).holes == {'1'} and m.select(pair, 'a').access().unknown
    assert m.select(pair, 'b') == refs['A']
    p = m.project(m.ref('20', '19', True), '5', ('n',))
    for sibling in [refs['A'], m.join(refs['A'], refs['C'])]:
        duo = m.pack({'a': p, 'b': sibling})
        through = m.widen(m.select(duo, 'a'))
        assert through.access().unknown and m.observe(through) == effect(deps='19 19.n', locks='19')
    opaque_load = m.project(m.ref('24', '23', True, m.bounds(locks=['19'])), '14', ('r', 'n'), True, stored=True)
    assert opaque_load.access().unknown and m.observe(opaque_load) == effect(deps='19 23', locks='19 23')
    depth = m.state([hole, m.raw('1', m.S)])
    for _ in range(m.LIMIT + 1):
        depth = m.pack({'i': depth})
    # Overflow now obscures only this prefix, not unrelated enclosing siblings.
    assert not depth.edges and not depth.leaves and depth.access().unknown
    assert m.widen(depth) == m.widen(m.widen(depth))
    assert m.observe(depth) == m.observe(m.widen(depth)) == effect(deps='1 2', locks='2')
    for _ in range(m.LIMIT + 1):
        depth = m.select(depth, 'i')
    assert m.observe(depth) == effect(deps='1 2', locks='2')
    log('carriers: nested pack x 24 trees, opaque descendant, equal sibling, through-only, stored load and depth limit')


def access(log):
    p = m.join(m.ref('a', '1', True, m.bounds(['11'])), m.ref('b', '2', True, m.bounds(['12'])))
    q = m.project(p, 'q', ('n',), True)
    r = m.project(q, 'r', ('f',))
    assert m.observe(q) == effect('1.n 2.n', '', '', '1 2 1.n 2.n 11 12', '1 2')
    assert {(a.target, a.source, a.chain) for a in q.access().alts} == {('1.n', 'a', ('a',)), ('2.n', 'b', ('b',))}
    assert m.authorized(q.access(), p.access()) and m.authorized(r.access(), q.access())
    assert m.authorized(r.access(), p.access())
    assert not m.authorized(q.access(), m.join(p, m.ref('fresh', '1', True)).access())
    assert not m.authorized(q.access(), m.ref('a', '1', True).access())  # no match for 2
    assert not m.authorized(q.access(), m.ref('a', '1').access() | m.ref('b', '2', True).access())
    assert not m.authorized(q.access(), m.join(p, m.State()).access())
    stale = m.expire(r, 'a')
    assert not m.authorized(stale.access(), p.access()) and m.observe(stale) == m.observe(r)
    assert m.project(q, 'q', ()).access().unknown
    assert m.project(m.ref('a', '1'), 'q', (), True).access().unknown
    i = m.ref('34', '33', True)
    indexed = m.project(i, '14', ('0', 'n'), True)
    assert m.authorized(indexed.access(), i.access()) and m.observe(indexed).retained == {'33.0.n'}
    for j in range(m.LIMIT):
        i = m.project(i, str(j), ())
    assert not i.access().unknown and m.project(i, 'limit', ()).access().unknown
    # Hole must follow the actual target projection, not become a lock on the whole owner.
    left, right = m.ref('L', '19'), m.ref('R', '45')
    for missing in ('none', 'extra', 'split'):
        l = m.state(left.edges + (m.raw('45'),), left.leaves) if missing == 'extra' else left
        h = m.state([m.raw('45')]) if missing == 'split' else right
        parent = m.join(l, h)
        c = m.project(parent, '13', ('n',))
        gap = '' if missing == 'none' else '45.n'
        assert m.observe(c) == effect('19.n 45.n', gap, '', '19 19.n 45.n' + (' 45' if missing != 'split' else ''), gap)
        assert m.authorized(c.access(), parent.access()) == (missing != 'split')
    # Concrete chain vectors: each string is a complete lineage, not a set.
    vectors = [
        (['aq:1.n:x', 'bq:2.n:x'], ['a:1:x', 'b:2:x'], True),
        (['aq:1.n:x', 'bq:2.n:x'], ['a:1:x'], False),
        (['aq:1.n:x'], ['a:1:s'], False),
        (['aq:1.n:s'], ['a:1:x', '?'], False),
        (['?', 'aq:1.n:s'], ['a:1:x'], False),
        (['aq:1.n:s'], ['a:1:x', 'b:1.b:x'], True),
        (['aq:1.n:s'], ['a:1:x', 'b:1.n:x'], False),
        (['zapc:7:s'], ['zap:7:x'], True),
        (['zapc:7:s', 'zbpc:7:s'], ['zap:7:x', 'zbp:7:x'], False),
        (['zapc:7:s'], ['zbp:7:x'], False),
        (['zapc:7:s'], ['z:7:x'], True),
        (['aa:1:x'], ['a:1:x'], False),
        (['abcdefghij:1:x'], ['a:1:x'], False),
        (['abcdefghi:1:x'], ['a:1:x'], True),
        (['ab:1:x'], ['a:1.i:x'], False),
        (['ab:1.i:x'], ['a:1:x', 'zz:9:s'], False),
    ]
    def parse(items):
        alts = set()
        for item in items:
            if item != '?':
                line, t, mode = item.split(':')
                alts.add(m.Alt(line[-1], line[0], mode == 'x', t, t, tuple(line[:-1])))
        return m.Access(frozenset(alts), '?' in items)
    for children, parents, expected in vectors:
        assert m.authorized(parse(children), parse(parents)) == expected
    log(f'access: {len(vectors)} lineage vectors, JoinChild, backing, stale site, index, re-entry, chain limit and projected holes')
    return vectors


def mutants(log):
    # Concrete wrong transformations, not tests that simply expect a failure flag.
    a, b, c = [witness.encoded(x) for x in (laws.A, laws.B, laws.C)]
    wrong = m.join(a, b)
    roots = {k.target for k, v in b.edges if not k.supplier and k.opaque and v.bits & m.S}
    wrong = m.state([(k, v) for k, v in wrong.edges if not (k.bucket and k.target in roots and v.bits == m.U)], wrong.leaves)
    assert witness.gaps(m.join(wrong, c)) == [((), (), '2', True)] != witness.gaps(m.join(m.join(a, b), c))
    mix = m.state([m.raw('1', m.S), m.raw('2', m.S), m.raw('2')])
    ignored = m.state((k, v._replace(bits=v.bits & ~m.U)) for k, v in mix.edges)
    blanket = m.state([m.raw(k.target, m.X) for k, _ in mix.edges])
    assert m.observe(mix).bounds.locks == {'2'}
    assert m.observe(ignored).bounds.locks == set()
    assert m.observe(blanket).bounds.locks == {'1', '2'}
    parent = m.join(m.ref('a', '1', True), m.ref('b', '1', True))
    child = m.project(parent, 'c', ('n',), True)
    pooled = {p.binding for p in parent.access().alts} <= {i for a in child.access().alts for i in a.chain}
    assert pooled and not m.authorized(child.access(), parent.access())
    field = laws.encode([laws.Event('F', '?'), laws.Event('r', 's')])
    assert m.observe(laws.views(field)[2]).bounds.locks == set() != m.observe(laws.views(field)[3]).bounds.locks
    log('mutants killed: root vouches for i (lost named); ignore hole (no lock); promote all (locks 1,2); pool parents (granted); omit forward (no lock)')
