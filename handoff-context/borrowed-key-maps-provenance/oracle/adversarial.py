"""Same review cases for both checkpoints. A failure always returns nonzero."""
from itertools import permutations
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
BASE = __name__ == '__main__' and '--base' in sys.argv
if BASE:
    sys.path.insert(0, str(HERE.parent))
import oracle as m
import laws
import witness


def run(log):
    failed, vectors = [], []
    def check(name, got, expected):
        ok = got == expected
        if not ok:
            failed.append(name)
        log(('PASS ' if ok else 'FAIL ') + name + ': ' + str(got) + ('' if ok else ' expected ' + str(expected)))
        vectors.append([name, got])

    def facts(s, current, **kw):
        b = m.observe(s, current=current, **kw).bounds
        return [sorted(b.deps), sorted(b.locks)]

    def both(names):
        return [sorted(names.split())] * 2

    a = m.ref('35', '18', True)
    stale = m.ref('35', '18', True, m.bounds(locks=['1']))
    now = {'18': m.ref('r', '2', True)}
    prior = m.bounds(locks=['27'])
    check('direct-current', facts(a, now), both('18 2'))
    check('wide-current', facts(m.widen(a), now), both('18 2'))
    hole = {'18': m.state([m.raw('2')])}
    check('stale-wide-hole-prior', facts(m.widen(stale), hole, owner='36', prior=prior), both('1 18 2 27'))
    stored = m.project(stale, 's', ('r',), True, stored=True)
    check('stored-load', facts(stored, now), both('1 18 2'))
    opaque = m.select(m.state([m.raw('18', m.X, opaque=True)]), 'i')
    check('opaque-selection', facts(opaque, now), both('18 2'))
    cycle = {'18': m.ref('r', '2', True), '2': m.ref('s', '18', True, m.bounds(locks=['19']))}
    check('opaque-cycle', facts(opaque, cycle), both('18 2 19'))
    check('stored-cycle', facts(stored, cycle), both('1 18 2 19'))
    check('repeated-wide-cycle', facts(m.widen(m.widen(a)), cycle), both('18 2 19'))
    check('guard-not-evidence', all(s.access().unknown and not s.edges and not s.access().alts
          and not m.observe(s, current=now).retained for s in [m.widen(a), stored, opaque]), True)
    check('no-expansion-through-backing', facts(m.widen(stale), dict(now, **{'1': m.ref('f', '9', True)})), both('1 18 2'))
    check('guard-self', facts(m.widen(a), now, owner='18'), both(''))
    check('guard-skip', facts(m.widen(a), now, skip=['0']), both(''))
    check('guard-shared-leaf', facts(m.widen(a), {'18': m.ref('r', '2')}), [['18', '2'], ['18']])

    def box(s):
        return m.pack({'z': s})
    d = m.ref('x', '3')
    for _ in range(m.LIMIT - 1):
        d = box(d)
    x = m.pack({'p': a, 'i': m.State()})
    y = m.pack({'p': a, 'i': d})
    for label, l, r in [('xy', x, y), ('yx', y, x)]:
        lhs, rhs = box(m.join(l, r)), m.join(box(l), box(r))
        check('overflow-' + label, [facts(s, now) for s in (lhs, rhs)], [[['18', '2', '3'], ['18', '2']]] * 2)
        check('overflow-equality-' + label, lhs == rhs, True)
        check('overflow-sibling-' + label, m.select(m.select(lhs, 'z'), 'p') == a, True)
    third = m.pack({'p': a, 'i': m.ref('f', '4', True)})
    arms = {'A': x, 'B': y, 'C': third}
    after = dict(witness.trees({k: box(s) for k, s in arms.items()}, m.join))
    check('overflow-all-trees', sum(box(s) == after[t] and facts(box(s), now) == [['18', '2', '3', '4'], ['18', '2', '4']]
          for t, s in witness.trees(arms, m.join)), 12)
    grew = 0
    for seed in [stale, opaque, stored, m.join(stale, opaque)]:
        for current in [now, hole, cycle]:
            s = seed
            before = m.observe(s, current=current).bounds
            for _ in range(m.LIMIT * 2 + 3):
                s = box(s)
                after_bounds = m.observe(s, current=current).bounds
                grew += before.deps <= after_bounds.deps and before.locks <= after_bounds.locks
                before = after_bounds
    check('growth-no-loss', grew, 12 * (m.LIMIT * 2 + 3))

    path = m.project(a, 'q', ('i',))
    owner = m.pack({'i': now['18'], 'b': m.ref('s', '9', True)})
    projected = {'18': owner}
    expected = [['18', '18.i', '2'], ['18', '2']]
    check('projected-no-sibling', facts(path, projected), expected)
    check('projected-wide', facts(m.widen(path), projected), expected)
    check('projected-stored', facts(m.project(path, 'k', ('v',), stored=True), projected), expected)
    check('projected-hole', facts(path, {'18': m.pack({'i': hole['18'], 'b': m.ref('s', '9', True)})}), expected)
    nested = m.project(a, 'q', ('i', 'r'))
    check('nested-no-sibling', facts(nested, {'18': m.pack({'i': m.pack({'r': now['18'], 's': m.ref('bad', '7', True)}),
                                                             's': m.ref('s', '9', True)})}),
          [['18', '18.i.r', '2'], ['18', '2']])
    check('explicit-empty', facts(path, {'18': m.pack({'i': m.State(), 'b': m.ref('s', '9', True)})}),
          [['18', '18.i'], ['18']])
    for label, graph in [('missing-path', {'18': m.pack({'b': m.ref('s', '9', True)})}),
                         ('invalid-root', {'18.i': now['18']}), ('unavailable', {'18': None})]:
        try:
            facts(path, graph)
            rejected = False
        except (LookupError, ValueError):
            rejected = True
        check(label, rejected, True)

    def alt(line, t='1', footprint=None, source=None):
        return m.Alt(line[-1], source or line[0], True, t, footprint or t, tuple(line[:-1]))
    for label, child, parent, want in [
        ('cycle', alt('aa'), alt('a'), False), ('interior-cycle', alt('abac'), alt('a'), False),
        ('parent-cycle', alt('abc'), alt('aa'), False), ('too-long', alt('abcdefghij'), alt('a'), False),
        ('at-limit', alt('abcdefghi'), alt('a'), True), ('broader-target', alt('ab'), alt('a', '1.i'), False),
        ('broader-footprint', alt('ab', '1.i', '1'), alt('a', '1.i'), False),
        ('unrelated-target', alt('ab', '1.b', '1'), alt('a', '1.i', '1'), False),
        ('bad-footprint', alt('ab', '2', '1'), alt('a'), False),
        ('forged-origin', alt('ab', source='z'), alt('a', source='z'), False),
        ('contained', alt('ab', '1.i'), alt('a'), True)]:
        check('authority-' + label, m.authorized(m.Access(frozenset([child]), False),
                                                m.Access(frozenset([parent]), False)), want)
    rows = laws.encode([laws.Event('F', '?'), laws.Event('G', '?')])
    check('same-bucket-two-suppliers', len(witness.gaps(rows)), 2)
    exported = witness.run(lambda line: None)
    check('no-new-distances', 'new_i_above_for_2' not in exported, True)
    check('canonical-export', all('facts' in v for v in exported['joins']), True)
    log(f'{len(vectors) - len(failed)}/{len(vectors)} passed')
    return failed, vectors


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    lines = []
    failed, _ = run(lines.append)
    text = '\n'.join(lines) + '\n'
    if '--record' in sys.argv:
        (HERE / ('red.log' if BASE else 'green.log')).write_text(text)
    elif text != (HERE / ('red.log' if BASE else 'green.log')).read_text():
        raise SystemExit('Result changed')
    print(text, end='')
    raise SystemExit(int(bool(failed)))
