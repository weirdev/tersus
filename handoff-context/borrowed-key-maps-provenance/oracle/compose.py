"""Paired C2/C3 composition tests. Expectations come from original occurrences."""
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
if __name__ == '__main__' and '--base' in sys.argv:
    sys.path.insert(0, str(HERE.parent / 'correction-2'))
import oracle as m

MODES = {'s': m.S, 'x': m.X, '?': None, '-': m.E}
# Each tuple is ONE production (opaque root, mode, i target, mode).
ARMS = [('19', 'x', '19.n', 's'), ('7', 's', '7', 's'), ('31', '?', '7', 's'),
        ('38', 'x', '7', '-'), ('41', 's', '7', '?'), ('12', 's', '19.n', 'x'),
        ('2', 's', '', '.'), ('2', 's', '2', 's')]


def produce(arm):
    root, r, target, mode = arm
    edges = [m.raw(root, MODES[r], opaque=True)]
    if mode != '.':
        edges.append(m.raw(target, MODES[mode], ('i',), opaque=True))
    return m.state(edges)


def expected(pair, depth, selected, keep):
    # The root can answer for itself. Only the SAME producer's non-excluded
    # child carries its ancestor. Saturation hides rows, not their restrictions.
    deps, locks, retained, holes, excluded = (set() for _ in range(5))
    for root, r, t, mode in pair:
        for value, bit, visible, child in [(root, r, not selected and depth <= 8, False),
                                           (t, mode, depth < 8, True)]:
            if bit == '-' and visible:
                excluded.add(value)
            if value != keep or bit in '.-':
                continue
            if visible:
                retained.add(value)
                if bit == '?':
                    holes.add(value)
            deps.add(value)
            if bit in 'x?':
                locks.add(value)
            if child:
                deps.add(root)
                if r in 'x?':
                    locks.add(root)
    return retained, holes, excluded, (deps, locks)


def bound_factor(log):
    import laws
    # Same root and named facts can arrive together OR on separate emissions.
    universe = ARMS[:3] + [('19', 'x', '7', v) for v in 's?-'] + [ARMS[6]]
    samples = {}
    for subset in laws.powerset(universe):
        meaning = set()
        for owner, mode, t, bit in subset:
            meaning.add(('pool', owner, mode))
            if bit != '.':
                meaning.add(('i', t, bit))
            if bit not in '.-':
                meaning.add(('enclosed', t, owner, mode))
        s = m.canonical(row for arm in subset for row in produce(arm).edges)
        meaning = frozenset(meaning)
        assert samples.setdefault(s, meaning) == meaning
        for selected, view in [(False, s), (True, m.select(s, 'i'))]:
            for t in ('19.n', '7', '2'):
                assert m.observe(view, keep=lambda _, v: v == t) == expected(subset, 0, selected, t)
    log(f'bound: {2**len(universe)} co-production subsets x 6 independent effect checks')
    laws.laws('bound', samples, log)
    return universe


def run(log):
    assert m.LIMIT == 8
    stats, examples = {}, {}
    def test(family, got, want, case):
        record = stats.setdefault(family, [0, 0])
        record[1] += 1
        record[0] += got == want
        if got != want and record[1] - record[0] == 1:
            log(f'FIRST FAIL {family}: {case}')
    def box(s):
        return m.pack({'z': s})
    def sel(s):
        return m.select(s, 'i')
    def locks(s):
        return sorted(m.observe(s, keep=lambda _, t: t == '7').bounds.locks)
    def snapshot(s, label):
        result = m.observe(s, current={'18': m.pack({'r': m.ref('b', '2', True), 'n': m.State()})})
        examples[label] = sorted(result.bounds.locks)
        test('stored example', examples[label], ['18', '2'], label)
    stored = m.project(m.ref('a', '18', True), 's', ('r',), stored=True)
    snapshot(stored, 'stored')
    snapshot(m.project(stored, 'q', ('n',)), 'followup')
    x, y = map(produce, ARMS[:2])
    examples['join-selected'] = locks(m.join(sel(x), sel(y)))
    examples['select-joined'] = locks(sel(m.join(x, y)))
    for _ in range(8):
        left = box(m.join(x, y))
        x, y = box(x), box(y)
        right = m.join(x, y)
    examples.update(left=locks(left), right=locks(right), equal=left == right)
    for k in ['join-selected', 'select-joined', 'left', 'right', 'equal']:
        test('context example', examples[k], True if k == 'equal' else [], k)
    log(f'observed {examples}')

    for pair in product(ARMS, repeat=2):
        x, y = map(produce, pair)
        joined = m.join(x, y)
        test('select before/after', sel(joined), m.join(sel(x), sel(y)), pair)
        for depth in range(10):
            case = (pair, depth)
            if depth:
                joined = box(m.join(x, y))
                x, y = box(x), box(y)
                test('pack before/after', joined, m.join(x, y), case)
            rebuilt = m.state(*joined)
            test('renormalize', rebuilt, joined, case)
            inner = joined
            for _ in range(depth):
                inner = m.select(inner, 'z')
            for selected, view in [(False, joined), (True, sel(inner))]:
                for t in ('7', '19.n', '2', '41', 'absent'):
                    got = m.observe(view, keep=lambda _, v: v == t)
                    test('narrowed effects', got, expected(pair, depth, selected, t), (case, selected, t))
    # A root-only 2 duplicated in legacy extras stays root-only after deduplication.
    root = m.raw('2', m.S, opaque=True)
    test('duplicate root', m.state([root, root]), produce(ARMS[6]), 'B')

    base = m.ref('a', '18', True)
    chain = base
    for n in range(8):
        chain = m.project(chain, str(n), (), True)
    direct = m.project(chain, 'cap', (), True)
    def load(s):
        return m.project(s, 'load', ('r',), stored=True)
    paths = {'stored': stored, 'prehidden': load(m.widen(base)), 'postcap': load(direct),
             'rewiden': m.widen(stored), 'direct-cap': direct, 'direct-wide': m.widen(base),
             'mixed': m.join(direct, stored), 'mixed-reversed': m.join(stored, direct)}
    for mode, cycle, name in product('sx?-.', (False, True), paths):
        leaf = m.state([m.raw('2', MODES[mode])]) if mode != '.' else m.State()
        inside = m.pack({'m': m.ref('b', '3'), 'sibling': m.ref('d', '4', True)})
        graph = {'18': m.pack({'r': leaf, 'n': inside})}
        if cycle:
            graph['2'] = m.ref('back', '18', extra=m.bounds(locks=['31']))
        s = paths[name]
        for step in (1, 2):
            s = m.project(s, 'q' + str(step), ('n',) if step == 1 else ('m',))
            test('no authority', s.access().unknown and not s.edges and not s.access().alts, True, (name, step))
            frozen = not name.startswith('direct-')
            reaches_two = frozen and mode in 'sx?'
            for t in ('2', '3', '4', 'absent'):
                active = (t == '3' or (t == '4' and (step == 1 or frozen)) or (t == '2' and reaches_two))
                life, exclusive = set(), set()
                if active:
                    life.update(['18', t]); exclusive.add('18')
                    if t == '4' or (t == '2' and mode in 'x?'):
                        exclusive.add(t)
                    if cycle and reaches_two:
                        life.update(['31', '2']); exclusive.add('31')
                        if mode in 'x?':
                            exclusive.add('2')
                got = m.observe(s, current=graph, keep=lambda _, v: v == t)
                test('traversal effects', got, (set(), set(), set(), (life, exclusive)), (name, mode, cycle, step, t))
    for name, (passed, total) in stats.items():
        log(f'{name}: {passed}/{total}')
    return all(a == b for a, b in stats.values()), dict(examples=examples, checks=stats, arms=ARMS)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    lines = []
    ok, _ = run(lines.append)
    data = '\n'.join(lines) + '\n'
    path = HERE / ('red.log' if '--base' in sys.argv else 'green.log')
    if '--record' in sys.argv:
        path.write_text(data)
    elif data != path.read_text():
        raise SystemExit('Result changed')
    print(data, end='')
    raise SystemExit(int(not ok))
