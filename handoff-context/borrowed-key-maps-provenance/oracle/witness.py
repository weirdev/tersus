"""Dec 28 progress:83. Old-rule projection is deliberately limited to target 2 at 11."""
from itertools import permutations
from typing import NamedTuple

import laws
import oracle as m


class Old(NamedTuple):
    buckets: frozenset   # legacy occurrences of 2: root '' and/or i
    positive: frozenset  # split leaves accounting for 2
    masks: frozenset     # (leaf, above); all arms have a root, all except B have i


def old_input(events):
    return Old(frozenset('i' if e.kind == 'I' else '' for e in events if e.t == '2'),
               frozenset('i' if e.kind == 'I' else '' for e in events
                         if e.t == '2' and e.mode == 's'), frozenset())


def old_join(x, y):
    # 1160975a4d56 full patch lines 239-333. An output leaf that cannot
    # account for 2 gets NO hole. Both root and i satisfy suppliesField here.
    positive = x.positive | y.positive
    masks = set(x.masks | y.masks)
    for leaf in positive:
        for prior in (x, y):
            for bucket in prior.buckets:
                if bucket and not leaf:
                    continue
                above = len(leaf) - len(bucket)
                masked = any((src, len(src) - len(bucket)) in prior.masks
                             for src in prior.positive if not bucket or src)
                # The defect: for i, skip root masks but still count root positives.
                if masked or not prior.positive:
                    masks.add((leaf, above))
    return Old(x.buckets | y.buckets, positive, frozenset(masks))


def trees(arms, merge):
    for a, b, c in permutations(arms):
        x, y, z = arms[a], arms[b], arms[c]
        yield f'({a}+{b})+{c}', merge(merge(x, y), z)
        yield f'{a}+({b}+{c})', merge(x, merge(y, z))


def gaps(s):
    return [tuple(k) for k, c in s.edges if c.bits & m.U]


def canonical(s):
    return [(*k, ''.join(ch for ch, bit in zip('sx?-', (m.S, m.X, m.U, m.E)) if c.bits & bit),
             sorted(c.carried.deps), sorted(c.carried.locks)) for k, c in s.edges]


def encoded(events):
    s = laws.encode(events)
    return m.state(s.edges, [(k.supplier, m.Access()) for k, _ in s.edges if k.opaque])


def run(log):
    abc = dict(A=laws.A, B=laws.B, C=laws.C)
    old = {tree: sorted(n for leaf, n in s.masks if leaf == 'i')
           for tree, s in trees({k: old_input(v) for k, v in abc.items()}, old_join)}
    assert old['(A+B)+C'] == [1] and old['A+(B+C)'] == [0, 1]
    assert sum(ds == [1] for ds in old.values()) == 4
    log(f'old projection (target 2 on i, above): (A+B)+C {old["(A+B)+C"]}; '
        f'A+(B+C) {old["A+(B+C)"]}; 4/12 lose named')
    cases = {
        'Dec28': abc,
        'opaque-pool-only': dict(A=laws.A[:-1], B=laws.C, C=(laws.Event('R', 's', '38'), laws.Event('I', 's', '38'))),
        'opaque-named-only': dict(A=laws.A[:2] + laws.A[3:], B=laws.C, C=(laws.Event('R', 's', '38'), laws.Event('I', 's', '38'))),
        'nested-forward': dict(A=(laws.Event('r', 's', '1'), laws.Event('F', '?')),
                               B=(laws.Event('r', 's'),), C=(laws.Event('r', 's', '38'),)),
        'discard-outer': dict(A=(laws.Event('r', 's', '1'), laws.Event('P', '?')),
                              B=(laws.Event('r', 's'),), C=(laws.Event('r', 's', '38'),)),
        'equal-siblings': dict(A=(laws.Event('F', '?'), laws.Event('b', 's')),
                              B=(laws.Event('F', 's'), laws.Event('b', 's')), C=(laws.Event('G', 's'),)),
        'excluded-collision': dict(A=(laws.Event('r', '?'),), B=(laws.Event('r', 's'),), C=(laws.Event('r', '-'),)),
        'two-suppliers': dict(A=(laws.Event('F', '?'),), B=(laws.Event('G', '?'),), C=(laws.Event('I', 's'),)),
    }
    vectors = []
    for name, arms in cases.items():
        events = sum(arms.values(), ())
        expected = [laws.expect(events, i) for i in range(len(laws.VIEWS))]
        wanted = set()
        for e in events:
            bucket, supplier, opaque, _ = laws.ITINERARY[e.kind]
            if e.mode == '?':
                wanted.add((tuple(bucket), tuple(supplier), e.t, opaque))
        states = {k: encoded(v) for k, v in arms.items()}
        outcomes = []
        for tree, s in trees(states, m.join):
            assert s == encoded(events) == m.join(s, s), (name, tree)
            assert gaps(s) == sorted(wanted)
            views = laws.views(s)
            effects = [m.observe(v) for v in views]
            assert effects == expected and all(v.access().unknown and not v.access().alts for v in views)
            outcomes.append(dict(case=name, arms=arms, facts=canonical(s), gaps=gaps(s), effects=effects))
        assert len(outcomes) == 12 and all(v == outcomes[0] for v in outcomes)
        vectors.append(outcomes[0])
    log(f'new: {len(cases)} triples x 12 trees x 6 views; Dec28 12/12 full gap keys {vectors[0]["gaps"]}, no access')
    return dict(trees=list(old), old_i_above_for_2=old,
                views=laws.VIEWS, itinerary={k: v[:3] for k, v in laws.ITINERARY.items()}, joins=vectors)
