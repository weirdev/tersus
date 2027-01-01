"""Same route probes against C3 (--base) and C4. No model internals in the effect table."""
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
BASE = __name__ == '__main__' and '--base' in sys.argv
MODEL = HERE.parent / 'correction-3' if BASE else HERE
sys.path.insert(0, str(MODEL))
import narrow
import oracle as m
from controls import effect


# All live children start at 19.n. Columns: move filter, move owner walk, locks
# contributed on that route. The independent enclosing roots are NOT 19.
ROUTES = {'opaque': (True, False, '1 31 77'), 'direct': (True, True, '5'),
          'stored': (False, False, '6 19.n'), 'hole': (True, False, '41 19.n'),
          'excluded': (False, False, ''), 'absent': (False, False, '')}


def selected(parent, mode, *, stale=(), backing=()):
    rows = [m.raw(parent, m.X, opaque=True, extra=m.bounds(locks=backing))]
    if mode != '.':
        rows.append(m.raw('19.n', mode, ('i',), opaque=True, extra=m.bounds(locks=stale)))
    return m.select(m.state(rows), 'i')


def load(s):
    return m.project(s, 'load', ('r',), stored=True)


def advance(s, field='x'):
    return m.project(s, 'q' + field, (field,))


def observed(s, target, **kw):
    return m.observe(s, keep=lambda _, t: t == target, **kw)


def hidden(*locks):
    return effect(deps='19.n ' + ' '.join(locks), locks=' '.join(locks))


def literal(pair, step, target, mode='.', cycle=False):
    # Walk 19.n: reach 4, 3 and possibly 2. Walk x: drop 4. Walk x.y:
    # drop 3 as well. A back edge from 2 reaches x.y only, never 3 or 4.
    deps, locks = set(), set()
    for name in pair:
        move_filter, move_walk, held = ROUTES[name]
        if name in ('absent', 'excluded'):
            continue
        probe = ('19.n.x' if step == 1 else '19.n.x.y') if move_filter else '19.n'
        if target == '2' and mode in 'sx?':
            deps.add('2')
            if mode in 'x?':
                locks.add('2')
            if cycle:
                deps.add('19.n.x.y')
                locks.add('20')
        elif target == '3' and (not move_walk or step == 1):
            locks.add('3')
        elif target == '4' and not move_walk:
            locks.add('4')
        elif probe != target:
            continue
        deps.add('19.n')
        locks.update(held.split())
    return set(), set(), set(), (deps | locks, locks)


def run(log):
    assert m.LIMIT == 8 and narrow.m is m and Path(m.__file__).resolve() == MODEL / 'oracle.py'
    stats, examples, grid = {}, {}, []

    def test(family, case, got, want, *, show=False):
        def ordered(v):
            return v if isinstance(v, bool) else [*map(sorted, v[:3]), list(map(sorted, v[3]))]
        counts = stats.setdefault(family, [0, 0])
        counts[0] += got == want
        counts[1] += 1
        if show:
            examples[case] = ordered(got)
            log(f'{case}: {ordered(got)}')
        if got != want and counts[1] - counts[0] == 1:
            log(f'FIRST FAIL {family}: {case} got {ordered(got)}, expected {ordered(want)}')

    def no_access(s):
        return (s.access().unknown and not s.access().alts and not s.edges and
                not m.authorized(s.access(), m.ref('a', '19', True).access()))

    i = narrow.fixture()
    other = m.ref('b', '7')
    for j in range(m.LIMIT):
        other = m.project(other, str(j), ())
    assert not other.access().unknown and len(next(iter(other.access().alts)).chain) == 8
    p = m.project(m.widen(i), 'q', ('x',))
    left = m.project(m.join(i, other), 'q', ('x',))
    right = m.project(m.join(other, i), 'q', ('x',))
    a, b = m.project(i, 'q', ('x',)), m.project(other, 'q', ('x',))
    for label, s, visible in [('widen-first', p, False), ('join-first', left, False),
                              ('join-reversed', right, False), ('split', m.join(a, b), True),
                              ('split-reversed', m.join(b, a), True)]:
        want = effect('19.n.x', '', '', '19 19.n 19.n.x', '19') if visible else hidden('19')
        test('paired', label, observed(s, '19.n.x'), want, show=True)
        test('authority', label, s.access().unknown and not s.access().alts if visible else no_access(s), True)
        if label != 'widen-first':
            test('other arm', label, observed(s, '7.x'), effect(deps='7'))
    reentry = m.project(m.join(i, m.ref('q', '7')), 'q', ('x',))
    for label, s in [('explicit', p), ('overflow', left), ('reentry', reentry),
                     ('rewiden', m.widen(p)), ('twice', advance(m.widen(m.widen(i))))]:
        test('authority', label, no_access(s), True)
        for t, want in [('19.n.x', hidden('19')), ('19.n', effect()), ('19.x', effect()),
                        ('19', effect(deps='19', locks='19')), ('19.n.z', effect())]:
            test('direction', (label, t), observed(s, t), want)
        test('followup', label, observed(advance(s, 'y'), '19.n.x.y'), hidden('19'))
    test('hidden join', 'both orders and separate identity loss', left == right == m.join(p, b), True)

    # Losing correspondence, unlike losing identity, is permanent. Freeze both
    # the last supported filter and the owner even if they are now different.
    raw = m.state([m.raw('19', m.X, opaque=True), m.raw('19.n', m.S, ('i',), opaque=True)])
    truncated = m.widen(i)
    for _ in range(9):
        truncated = m.pack({'z': truncated})
    for _ in range(9):
        truncated = m.select(truncated, 'z')
    deep = m.project(m.widen(i), 'deep', ('a',) * 6)
    limit = m.project(deep, 'too-far', ('b', 'c'))
    for label, s, t in [('load', load(i), '19.n'), ('hidden-load', load(m.widen(i)), '19.n'),
                        ('load-later', load(p), '19.n.x'), ('lost', m.widen(i, lost=True), '19.n'),
                        ('unmatched', m.select(i, 'j'), '19.n'), ('select-later', m.select(p, 'j'), '19.n.x'),
                        ('carrier', m.widen(raw), '19.n'), ('boxed', m.widen(m.pack({'p': i})), '19.n'),
                        ('truncated', truncated, '19.n'), ('over-limit', limit, '19.n' + '.a' * 6),
                        ('invalid-mode', m.project(i, 'bad', ('x',), True), '19.n')]:
        final = advance(m.widen(s), 'v')
        test('fixed', label, observed(final, t), hidden('19'))
        test('fixed', (label, 'invented'), observed(final, t + '.v'), effect())
        test('fixed', (label, 'ancestor'), observed(final, '19.v'), effect())
        test('authority', label, no_access(final), True)

    opaque = selected('31', m.S, stale=['1'], backing=['77'])
    arms = {'opaque': m.widen(opaque), 'direct': m.widen(m.ref('d', '19.n', extra=m.bounds(locks=['5']))),
            'stored': load(m.ref('f', '19.n', True, m.bounds(locks=['6']))),
            'hole': m.widen(selected('41', None)), 'excluded': m.widen(selected('42', m.E)),
            'absent': m.widen(selected('43', '.'))}
    ox = advance(arms['opaque'])
    for label, kw, want in [('own', dict(owner='19'), effect()), ('skipped', dict(skip=['0']), effect()),
                            ('blocked outer', dict(owner='31'), hidden('1')),
                            ('prior', dict(prior=m.bounds(locks=['27'])), hidden('1', '31', '77', '27'))]:
        test('source-local', label, observed(ox, '19.n.x', **kw), want)
    inputs = [m.Input('0', 'alias', ox), m.Input('1', 'alias', advance(arms['direct']))]
    for order in [inputs, inputs[::-1]]:
        for slot, want in [('0', hidden('1', '31', '77')), ('1', hidden('5'))]:
            test('source-local', slot, m.receive(order, keep=lambda k, t: k == slot and t == '19.n.x'), want)
    for label, mode, want in [('missing', None, hidden('19', '19.n')), ('excluded', m.E, effect()),
                              ('exclusive', m.X, hidden('19', '19.n')), ('shared', m.S, hidden('19'))]:
        test('modes', label, observed(advance(m.widen(narrow.fixture(mode))), '19.n.x'), want, show=True)

    graphs = {}
    for mode, cycle in product('sx?-.', (False, True)):
        leaf = m.State() if mode == '.' else m.state([m.raw('2', {'s': m.S, 'x': m.X, '?': None, '-': m.E}[mode])])
        x = m.pack({'y': leaf, 'z': m.ref('z', '3', True)})
        n = m.pack({'x': x, 'r': m.ref('r', '4', True)})
        graph = {'19': m.pack({'n': n, 'j': m.ref('outside', '9', True)}), '1': m.ref('stale', '99', True)}
        if cycle:
            graph['2'] = m.ref('back', '19.n.x.y', extra=m.bounds(locks=['20']))
        graphs[mode, cycle] = graph
    current = graphs['x', False]
    for label, s, t, want in [('opaque-sibling', ox, '4', hidden('1', '31', '77', '4')),
                              ('direct-sibling', advance(arms['direct']), '4', effect()),
                              ('stored-sibling', advance(arms['stored']), '4', hidden('19.n', '6', '4')),
                              ('opaque-current', ox, '2', hidden('1', '31', '77', '2')),
                              ('load-after-x', advance(load(ox), 'y'), '4', hidden('1', '31', '77', '4'))]:
        test('owner examples', label, observed(s, t, current=current), want, show=True)

    for pair in product(ROUTES, repeat=2):
        l, r = (arms[key] for key in pair)
        joined = m.join(l, r)
        for step, field in enumerate('xy', 1):
            case = pair, step
            joined = advance(m.widen(joined), field)
            l, r = advance(l, field), advance(r, field)
            boxed = m.pack({'p': joined, 'j': m.ref('bad', '19.n', True)})
            test('hidden join', case, joined == m.join(l, r) == m.join(r, l) == m.state(*joined)
                 == m.select(boxed, 'p') == m.widen(joined), True)
            test('authority', case, no_access(joined), True)
            for t in ('19.n', '19.n.x', '19.n.x.y', '19.n.y', '19.x', 'absent'):
                got = observed(joined, t)
                test('filter grid', (case, t), got, literal(pair, step, t))
                grid.append([*pair, step, t, got])
            for (mode, cycle), graph in graphs.items():
                for t in ('2', '3', '4', '9', '99'):
                    got = observed(joined, t, current=graph)
                    test('owner grid', (case, mode, cycle, t), got, literal(pair, step, t, mode, cycle))
                    if mode == 'x' and not cycle:
                        grid.append([*pair, step, t, got])
    for name, (ok, total) in stats.items():
        log(f'{name}: {ok}/{total}')
    passed, count = map(sum, zip(*stats.values()))
    log(f'{passed}/{count} route checks passed')
    return passed == count, dict(examples=examples, checks=stats, routes=ROUTES, grid=grid)


if __name__ == '__main__':
    if not __debug__ or sys.argv[1:] not in ([], ['--base'], ['--record'], ['--base', '--record']):
        raise SystemExit('Use python3 -B routes.py [--base] [--record], without optimization')
    lines = []
    ok, _ = run(lines.append)
    data = ('\n'.join(lines) + '\n').encode()
    path = HERE / ('red.log' if BASE else 'green.log')
    if '--record' in sys.argv:
        path.write_bytes(data)
    elif data != path.read_bytes():
        print('Result changed: ' + path.name, file=sys.stderr)
        raise SystemExit(2)
    sys.stdout.buffer.write(data)
    raise SystemExit(int(not ok))
