"""Identical narrowing checks for the frozen correction 1 and the new model."""
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
BASE = __name__ == '__main__' and '--base' in sys.argv
if BASE:
    sys.path.insert(0, str(HERE.parent / 'correction-1'))
import oracle as m
from controls import effect


def fixture(mode=m.S, *, hidden=False):
    parent = m.raw('19', m.X, opaque=True)
    child = m.raw('19.n', mode, ('i',), opaque=True)
    if hidden:
        f = m.pack({'i': m.widen(m.state([m.raw('19.n', mode)]))})
        s = m.state([parent], f.leaves, f.guards, f.fields)
    else:
        s = m.state([parent, child])
    return m.select(s, 'i')


def ninth():
    s = m.ref('start', '19', True)
    for j in range(m.LIMIT):
        s = m.project(s, str(j), (), True)
    assert not s.access().unknown and not s.guards
    return m.project(s, 'overflow', ('n',))


def run(log):
    failed, vectors = [], []
    def check(name, got, want):
        def ordered(x):
            return list(map(sorted, x[:3])) + [list(map(sorted, x[3]))] if isinstance(x, tuple) else x
        actual = ordered(got)
        vectors.append([name, actual])
        if got != want:
            failed.append(name)
            log(f'FAIL {name}: {actual} != {ordered(want)}')
        else:
            log(f'PASS {name}: {actual}')
    def narrow(s, target='19.n', **kw):
        return m.observe(s, keep=lambda slot, t: t == target, **kw)

    known = m.ref('shared', '19.n')
    i, hidden, cap = fixture(), fixture(hidden=True), ninth()
    expected = effect('19.n', '', '', '19 19.n', '19')
    check('broad', m.observe(i), expected)
    check('selected', narrow(i), expected)
    raw = m.state([m.raw('19', m.X, opaque=True), m.raw('19.n', m.S, ('i',), opaque=True)])
    check('whole-narrowed', narrow(raw), expected)
    check('wide-before-select', narrow(m.widen(raw)), effect(deps='19 19.n', locks='19'))
    check('nested-wide-before-select', narrow(m.widen(m.pack({'p': raw}))), effect(deps='19 19.n', locks='19'))
    check('overflow-followup', narrow(m.project(cap, 'z', ('v',)), '19.n.v'), effect(deps='19', locks='19'))
    check('wide-followup', narrow(m.project(m.widen(m.ref('a', '19', True)), 'z', ('n',))), effect(deps='19', locks='19'))
    check('overflow-followup-reject', narrow(m.project(cap, 'z', ('v',)), '19.n'), effect())
    check('opaque-root-not-projected', narrow(m.project(i, 'again', ('x',)), '19.x'), effect())
    check('selected-hidden', narrow(hidden), effect(deps='19 19.n', locks='19'))
    check('widen-selected', narrow(m.widen(i)), effect(deps='19 19.n', locks='19'))
    check('ninth-alone', narrow(cap), effect(deps='19', locks='19'))
    check('ninth-broad', m.observe(cap), effect(deps='19', locks='19'))
    check('ninth-left', narrow(m.join(cap, known)), expected)
    check('ninth-right', narrow(m.join(known, cap)), expected)
    check('ninth-no-authority', cap.access().unknown and not cap.edges and not cap.access().alts, True)
    check('no-new-row', [(tuple(k), c.bits, c.carried) for k, c in i.edges] ==
          [(((), (), '19.n', True), m.S, m.Bounds())], True)
    check('selected-reject', narrow(i, '7'), effect())
    check('overflow-reject', narrow(cap, '7'), effect())
    check('selected-self', narrow(i, owner='19'), effect(excluded='19.n'))
    check('hidden-self', narrow(hidden, owner='19'), effect())
    check('skipped', narrow(i, skip=['0']), effect(excluded='19.n'))
    check('excluded', narrow(fixture(m.E)), effect(excluded='19.n'))
    check('hidden-excluded', narrow(fixture(m.E, hidden=True)), effect())
    check('slot-local', m.receive([m.Input('0', 'a', i), m.Input('1', 'b', known)],
          keep=lambda slot, t: slot == '1'), effect('19.n', '', '', '19.n'))
    check('filter-rejected-arm', narrow(m.join(i, m.ref('k', '7')), '7'), effect('7', '', '', '7'))
    check('rejected-guards', narrow(m.join(m.widen(m.ref('j', '7', True)), known)), effect('19.n', '', '', '19.n'))
    check('project-again', narrow(m.project(i, 'again', ('x',)), '19.n.x'),
          effect('19.n.x', '', '', '19 19.n 19.n.x', '19'))
    shadow = m.pack({'p': i, 'j': m.widen(m.ref('s', '19.n', True, m.bounds(locks=['7'])))})
    check('same-target-sibling', narrow(m.select(shadow, 'p')), expected)
    check('other-sibling', narrow(m.select(shadow, 'j')), effect(deps='7 19.n', locks='7 19.n'))
    check('rejected-same-field', narrow(m.select(m.state([m.raw('19', m.X, opaque=True),
          m.raw('19.n', m.S, ('i',)), m.raw('38', None, ('i',), extra=m.bounds(locks=['7']))]), 'i')), expected)
    check('opaque-hole', narrow(m.select(m.state([m.raw('19', opaque=True), m.raw('19.n', m.S, ('i',))]), 'i')), expected)
    mixed = m.join(i, m.state([m.raw('19.n')]))
    check('unresolved-collision', narrow(mixed), effect('19.n', '19.n', '', '19 19.n', '19 19.n'))
    check('hidden-hole-collision', narrow(m.join(hidden, m.state([m.raw('19.n')]))),
          effect('19.n', '19.n', '', '19 19.n', '19 19.n'))
    unrelated = m.select(m.state([m.raw('31', m.X, opaque=True, extra=m.bounds(locks=['77'])),
                                 m.raw('19.n', m.S, ('i',))]), 'i')
    check('different-place-enclosure', narrow(unrelated), effect('19.n', '', '', '19.n 31 77', '31 77'))
    check('blocked-enclosing-source', narrow(unrelated, owner='31'), effect('19.n', '', '', '19.n'))
    via = m.ref('a', '18', True)
    check('selected-in-current', narrow(via, current={'18': i}), effect('19.n', '', '', '18 19 19.n', '18 19'))
    check('prior-and-typed', narrow(via, current={'18': hidden}, prior=m.bounds(locks=['27'])),
          effect(deps='18 19 19.n 27', locks='18 19 27'))
    check('current-skipped', narrow(via, current={'18': hidden}, skip=['0']), effect(excluded='18'))
    check('unrelated-owner', narrow(m.join(i, m.widen(m.ref('s', '38', True))),
          current={'38': m.ref('x', '7', True)}), expected)
    # A second typed filter sees only 2, reached through 19.n. 19's unrelated
    # sibling 9 must not contribute. 2 -> 19.n makes the bounds grow on re-entry.
    count = 0
    for form, mode, back in product(['selected', 'hidden', 'wide', 'ninth', 'joined', 'other', 'other-wide'], ['s', 'x', '?', '-', '.'], (False, True)):
        s = {'selected': i, 'hidden': hidden, 'wide': m.widen(i), 'ninth': cap,
             'joined': m.join(known, cap), 'other': unrelated, 'other-wide': m.widen(unrelated)}[form]
        leaf = m.State() if mode == '.' else m.state([m.raw('2', {'s':m.S, 'x':m.X, '?':None, '-':m.E}[mode])])
        graph = {'19': m.pack({'n': leaf, 'j': m.ref('j', '9', True)})}
        if back:
            graph['2'] = m.ref('loop', '19.n', extra=m.bounds(locks=['20']))
        actual = narrow(s, '2', current=graph)
        visible = form in ('selected', 'joined', 'other')
        live = mode not in '-.'
        want = effect('2' if live and visible else '', '2' if visible and mode == '?' else '',
                      '2' if visible and mode == '-' else '')
        if live:
            want[3][0].add('2')
            for xs in want[3]:
                xs.update(['31', '77'] if form.startswith('other') else ['19'])
            if form != 'ninth' or back:
                want[3][0].add('19.n')
            if mode in ('?', 'x'):
                want[3][1].add('2')
            if back:
                for xs in want[3]:
                    xs.add('20')
        if actual == want:
            count += 1
        else:
            log(f'GRID mismatch {form}/{mode}/{back}')
    check('narrow-current-grid', count, 70)
    log(f'{len(vectors)-len(failed)}/{len(vectors)} checks passed; {count}/70 grid matches')
    return failed, vectors


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    lines = []
    failed, _ = run(lines.append)
    data = '\n'.join(lines) + '\n'
    path = HERE / ('red.log' if BASE else 'green.log')
    if '--record' in sys.argv:
        path.write_text(data)
    elif data != path.read_text():
        raise SystemExit('Result changed')
    print(data, end='')
    raise SystemExit(int(bool(failed)))
