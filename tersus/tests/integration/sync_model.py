#!/usr/bin/env python3
"""Bounded sequentially consistent left-right model; no native pointers or threads.

Explore all interleavings of finite actor programs, merging equal states including
program counters. Replay named schedules against the same transitions. Publication
numbers, generations, guard lists and departure counts are oracle information;
the waiting algorithm sees only pinned identities and wrapping epoch bits.
"""

import argparse
from collections import Counter, deque
from dataclasses import dataclass, replace


MODULUS = 4
STATE_BUDGET = 50_000  # per exploration, not a truncation depth
IDLE, ANNOUNCED, NULL = -2, -1, 0


class Violation(Exception):
    """Only an exact expected violation counts as a mutant kill."""


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def put(items, index, value):
    return items[:index] + (value,) + items[index + 1:]


@dataclass(frozen=True)
class Record:
    generation: int
    handle: bool = True
    epoch: int = 0
    depth: int = 0
    loaded: int = IDLE
    guards: tuple = ()
    departures: int = 0


def register(slab, generation, pins, probes=None):
    """Under the registry lock. A dead weak slot retains only the control block.

    `pins` contains strong owners other than handles. Only the negative control
    passes a list to collect upgrades deferred until after unlocking.
    """
    slots = list(slab)
    if None not in slots:
        for i, record in enumerate(slots):
            if not record.handle and record.generation not in pins:
                slots[i] = None
            elif probes is not None:
                probes.append(record.generation)
    if None not in slots:
        slots.append(None)
    slot = slots.index(None)
    slots[slot] = Record(generation)
    return tuple(slots), slot


@dataclass(frozen=True)
class Sample:
    slot: int
    generation: int
    epoch: int
    departures: int

    def matches(self, record, mutant):
        same = self.generation == record.generation or mutant == 'slot-only'
        return same and self.epoch != record.epoch


@dataclass(frozen=True)
class Retirement:
    publication: int
    samples: tuple
    pending: tuple


@dataclass(frozen=True)
class State:
    slab: tuple = ()
    generation: int = 0
    registering: bool = False
    published: int = 1  # odd publications use A, even use B; zero is closed
    reclaimed: tuple = ()
    retired: tuple = ()
    previous: Retirement | None = None  # history is not a strong pin
    first: Retirement | None = None
    phase: str = 'free'
    staged: tuple = ()  # generation per slab slot; zero skips a hole or expired weak
    visits: int = 0
    samples: tuple = ()
    retiring: int = 0
    log: str = 'empty'
    queued_guard: bool = False
    factory: bool = True

    def pins(self):
        return tuple(g for g in self.staged if g) + tuple(
            p.generation for t in self.retired for p in t.samples)

    def reader(self, slot, record):
        return replace(self, slab=put(self.slab, slot, record))


def depart(r):
    return replace(r, epoch=(r.epoch + 1) % MODULUS, departures=r.departures + 1)


def read_step(s, op, i, mutant, cap):
    r = s.slab[i]
    require(r and r.handle, 'missing reader')
    result = 'ok'
    if op == 'begin':
        require(r.loaded == IDLE, 'entry already in flight')
        if r.depth == cap and mutant != 'saturate':
            return s, 'limit'
        epoch = r.epoch if r.depth else (r.epoch + 1) % MODULUS
        r = replace(r, loaded=ANNOUNCED, epoch=epoch)
    elif op == 'load':
        require(r.loaded == ANNOUNCED, 'load without announcement')
        r = replace(r, loaded=s.published)
    elif op == 'issue':
        require(r.loaded >= NULL, 'issue without load')
        if r.loaded == NULL:
            if not r.depth or mutant == 'inner-depart':
                r = depart(r)
            result = 'none'
        else:
            require(r.loaded not in s.reclaimed, 'issue after reuse')
            result = str(r.loaded)
            r = replace(r, depth=min(cap, r.depth + 1), guards=r.guards + (r.loaded,))
        r = replace(r, loaded=IDLE)
    elif op in ('release', 'last'):
        require(r.loaded == IDLE, 'release during entry')
        if not r.guards:  # conditional release after a racing null load
            return s, 'none'
        require(not s.queued_guard, 'guard owned by queued operation')
        guards = r.guards[1:] if op == 'release' else r.guards[:-1]
        result = str(r.guards[0 if op == 'release' else -1])
        r = replace(r, depth=r.depth - 1, guards=guards)
        if not r.depth:
            r = depart(r)
    elif op == 'drop':
        require(not r.guards and r.loaded == IDLE, 'reader drop with loan')
        if mutant == 'locking-drop' and s.phase != 'free':
            return s, 'blocked'
        r = replace(r, handle=False)
    else:
        raise ValueError(op)
    if r.depth != len(r.guards) or r.depth > cap:
        raise Violation('inexact nesting depth')
    if bool(r.epoch % 2) != bool(r.guards or r.loaded != IDLE):
        raise Violation('departure with live loan')
    return s.reader(i, r), result


def poll(s, i, mutant):
    # One epoch observation can settle several retirements, never several
    # generations. A wrapped equal odd value deliberately yields no evidence.
    pending = [p for t in s.retired for p in t.pending if p.slot == i]
    if not pending:
        return s, 'idle'
    r = s.slab[i]
    require(r and all(p.generation == r.generation for p in pending), 'lost pin')
    retired = []
    uses = Counter()
    for t in s.retired:
        remaining = list(t.pending)
        for p in t.samples:
            if p.slot != i or not p.epoch % 2 or not p.matches(r, mutant):
                continue
            require(r.departures > p.departures, 'change without departure')
            if mutant == 'second-departure':
                uses[p.departures] += 1
                if r.departures - p.departures < uses[p.departures]:
                    continue
            if p in remaining:
                remaining.remove(p)
        retired.append(replace(t, pending=tuple(remaining)))
    if tuple(retired) == s.retired:
        return s, 'blocked'
    return replace(s, retired=tuple(retired)), 'ok'


def reclaim(s):
    require(s.retired and s.phase in ('free', 'waiting'), 'no completed scan')
    if any(t.pending for t in s.retired):
        return s, 'blocked'
    reclaimed = s.reclaimed
    for t in s.retired:
        # Check address conflicts independently of the algorithm's scan. A
        # pointer loaded but not issued is already a potential loan.
        for r in s.slab:
            if r and any(p > 0 and p % 2 == t.publication % 2
                         for p in (*r.guards, r.loaded)):
                raise Violation(f'premature reclaim {t.publication}')
        require(t.publication == len(reclaimed) + 1, 'missing or repeated retirement')
        reclaimed += (t.publication,)
    return replace(s, retired=(), reclaimed=reclaimed, phase='free'), 'ok'


def step(s, action, mutant='', cap=3):
    """A blocked action does not advance its actor. SC fences are implicit."""
    if action[-1].isdigit():
        op, i = action[:-1], int(action[-1])
        if op == 'poll':
            return poll(s, i, mutant)
        return read_step(s, op, i, mutant, cap)
    if action == 'start':
        require(s.factory and not s.registering, 'no registrar')
        return replace(s, registering=True), 'ok'
    if action == 'register':
        require(s.registering, 'registration not started')
        if s.phase != 'free':
            return s, 'blocked'
        s = replace(s, registering=False)
        if not s.published:
            return s, 'closed'
        slab, slot = register(s.slab, s.generation + 1, s.pins())
        return replace(s, slab=slab, generation=s.generation + 1), f'{slot}.{s.generation + 1}'
    if action == 'destroy':
        require(not s.published and not s.retired and not s.registering and s.factory
                and not any(r and r.handle for r in s.slab), 'metadata still in use')
        return replace(s, slab=(), factory=False), 'ok'
    if action == 'lock':
        require(s.published and s.phase == 'free', 'invalid writer acquisition')
        return replace(s, phase='pinning'), 'ok'
    if action in ('pin', 'busy', 'limit'):
        require(s.phase == 'pinning', 'pin without lock')
        r = s.slab[len(s.staged)]
        if r is None:
            outcome = 'hole'
        elif not r.handle and r.generation not in s.pins():
            outcome = 'expired'
        elif action != 'pin':  # injected CAS contention or unavailable count headroom
            return replace(s, phase='aborting'), action
        else:
            outcome = 'live'
        generation = r.generation if outcome == 'live' else 0
        return replace(s, staged=s.staged + (generation,)), outcome
    if action == 'abort':
        require(s.phase == 'aborting', 'not a failed admission')
        return replace(s, phase='free', staged=()), 'ok'
    if action in ('flip', 'close'):
        require(s.phase == 'pinning' and len(s.staged) == len(s.slab), 'incomplete cutoff')
        if action == 'flip':
            require(not s.retired, 'reuse without reclaim')
            target = s.published + 1
        else:
            require(s.log == 'empty', 'close masked by replay')
            target = NULL
        return replace(s, phase='scanning', retiring=s.published, published=target), 'ok'
    if action == 'visit':
        require(s.phase == 'scanning', 'sample before swap')
        i = s.visits
        s = replace(s, visits=i + 1)
        if not s.staged[i]:
            return s, 'skip'
        r = s.slab[i]
        require(r.generation == s.staged[i], 'pin changed generation')
        sample = Sample(i, r.generation, r.epoch, r.departures)
        return replace(s, samples=s.samples + (sample,)), str(r.epoch)
    if action == 'unlock':
        require(s.phase == 'scanning' and s.visits == len(s.slab), 'unfinished scan')
        samples = s.samples
        if mutant == 'first-coverage' and s.retiring == 3:
            samples = s.first.samples
        elif mutant == 'previous-snapshot' and not s.published:
            samples = s.previous.samples
        elif mutant == 'old-population' and s.previous:
            old = {p.generation for p in s.previous.samples}
            samples = tuple(p for p in samples if p.generation in old)
        t = Retirement(s.retiring, samples, tuple(p for p in samples if p.epoch % 2))
        phase = 'waiting' if mutant in ('hold-lock', 'locking-drop') else 'free'
        return replace(s, phase=phase, retired=s.retired + (t,), first=s.first or t,
                       previous=t, staged=(), visits=0, samples=(), retiring=0), 'ok'
    if action == 'finish':
        return reclaim(s)
    if action == 'foreign':
        # Present the new occupant's real epoch as evidence for the old slot.
        old, = s.previous.samples
        current = s.slab[old.slot]
        require(old.epoch % 2 and old.generation != current.generation
                and old.epoch != current.epoch, 'vacuous generation probe')
        if old.matches(current, mutant):
            raise Violation('foreign completion')
        return s, 'refused'
    if action == 'return':
        # The caller can return only a guard that the queue did not take.
        if s.queued_guard:
            return s, 'retained'
        return read_step(s, 'release', 0, mutant, cap)
    if action == 'enqueue':
        require(s.slab[0].guards and s.log == 'empty', 'missing retained guard')
        if mutant != 'self-wait':
            return s, 'refused'
        return replace(s, queued_guard=True, log='queued'), 'accepted'
    if action == 'append':
        require(s.log == 'empty', 'log already occupied')
        return replace(s, log='queued'), 'ok'
    if action in ('replay', 'hook', 'drain'):
        before, after = {'replay': ('queued', 'replay'), 'hook': ('replay', 'drop'),
                         'drain': ('drop', 'empty')}[action]
        require(s.log == before, 'wrong log stage')
        if s.retired or s.phase != 'free':
            return s, 'blocked'
        return replace(s, log=after), 'ok'
    raise ValueError(action)


def commit(width=1, *, close=False):
    return 'lock ' + 'pin ' * width + ('close ' if close else 'flip ') + 'visit ' * width + 'unlock '


R0 = 'start register:0.1 '
A = 'begin0 load0 issue0:1 '
B = 'begin0 load0 issue0:2 '
FLIP = 'lock pin:live flip visit:1 unlock '
EVEN = 'lock pin:live flip visit:0 unlock '
CLOSE = 'lock pin:live close visit:1 unlock '
WAIT = 'poll0:blocked finish:blocked '
DONE = 'poll0:ok finish '


@dataclass(frozen=True)
class Case:
    name: str
    trace: str
    reclaims: int
    faults: tuple = ()
    cap: int = 3


def cases():
    yield Case('reuse', R0 + A + FLIP + WAIT + 'release0:1 ' + DONE
               + 'lock pin:live flip visit:2 unlock finish', 2)
    yield Case('load-gap', R0 + 'begin0 load0 ' + FLIP + WAIT + 'issue0:1 release0:1 ' + DONE, 1)
    yield Case('announcement-gap', R0 + 'begin0 ' + FLIP + WAIT + 'load0 issue0:2 release0:2 ' + DONE, 1)
    for order, first, last in [('outer', 'release0:1 ', 'release0:2 '),
                               ('inner', 'last0:2 ', 'release0:1 ')]:
        nested = R0 + A + FLIP + B
        releases = first + WAIT + last + DONE
        yield Case('nest-' + order, nested + WAIT + releases, 1)
        yield Case('close-' + order, nested + CLOSE + 'begin0 load0 issue0:none ' + WAIT + releases, 2,
                   (('inner-depart', 'departure with live loan'),
                    ('second-departure', 'blocked at finish')))
    yield Case('fourth', R0 + (EVEN + 'finish ') * 2 + 'begin0 load0 issue0:3 ' + FLIP
               + 'finish:blocked release0:3 ' + DONE + commit() + 'finish', 4,
               (('first-coverage', 'premature reclaim 3'),))

    retired = R0 + A + FLIP + 'release0:1 drop0 '
    stale = (('old-population', 'premature reclaim 2'),)
    yield Case('different-slot', retired + 'start register:1.2 begin1 load1 issue1:2 ' + DONE
               + 'lock pin:expired pin:live close visit:skip visit:1 unlock '
               + 'finish:blocked release1:2 poll1:ok finish', 2, stale)
    yield Case('recycled-slot', retired + DONE + 'start register:0.2 foreign:refused ' + B
               + FLIP + 'finish:blocked release0:2 ' + DONE, 2,
               stale + (('slot-only', 'foreign completion'),))
    yield Case('hole', R0 + 'start register:1.2 start register:2.3 drop0 drop1 start register:0.4 '
               'lock pin:live pin:hole pin:live flip visit:0 ' + B
               + 'visit:skip visit:0 unlock finish release0:2', 1)
    yield Case('racing-registration', R0 + 'start lock pin close register:blocked visit:0 unlock '
               'register:closed finish drop0 destroy', 1)
    yield Case('late-close', R0 + 'append ' + EVEN + 'finish replay hook drain ' + B + CLOSE
               + 'finish:blocked release0:2 ' + DONE, 2,
               (('previous-snapshot', 'premature reclaim 2'),))
    yield Case('depth', R0 + A + A + 'begin0:limit ' + FLIP + 'release0:1 ' + WAIT
               + 'release0:1 ' + DONE, 1, (('saturate', 'inexact nesting depth'),), cap=2)
    yield Case('wrap', R0 + A + FLIP + 'release0 ' + B + B + 'last0 release0 ' + B + WAIT
               + 'release0 ' + DONE + B + 'lock pin close visit:3 unlock release0 ' + DONE, 2, cap=2)

    yield Case('registration-cycle', R0 + A + FLIP + WAIT + 'start register:1.2 release0 ' + DONE,
               1, (('hold-lock', 'blocked at register'),))
    yield Case('drop-cycle', R0 + 'start register:1.2 ' + A + commit(2) + WAIT
               + 'drop1 release0 ' + DONE, 1, (('locking-drop', 'blocked at drop1'),))
    yield Case('callbacks', R0 + 'append ' + EVEN + 'finish replay start register:1.2 '
               'hook start register:2.3 drain', 1)
    yield Case('self-wait', R0 + A + 'enqueue ' + FLIP + WAIT + 'return ' + DONE, 1,
               (('self-wait', 'blocked at poll0'),))
    yield Case('expire-first', R0 + 'lock drop0 pin:expired flip visit:skip unlock finish '
               'start register:0.2', 1)
    yield Case('pin-first', R0 + 'lock pin:live drop0 flip visit:0 unlock start register:1.2 '
               'finish start register:0.3', 1)
    yield Case('failed-pin', R0 + 'start register:1.2 lock pin:live busy:busy abort '
               'lock pin:live limit:limit abort ' + commit(2) + 'finish', 1)
    yield Case('factory', R0 + commit(close=True) + 'finish begin0 load0 issue0:none '
               'start register:closed drop0 destroy', 1)


# Keep acceptance independent of the schedule generator. A missing variant is a
# coverage failure even if every other program terminates safely.
REQUIRED = (
    'reuse load-gap announcement-gap nest-outer nest-inner',
    'fourth',
    'different-slot recycled-slot hole racing-registration',
    'late-close close-outer close-inner',
    'depth wrap',
    'registration-cycle drop-cycle callbacks self-wait',
    'expire-first pin-first failed-pin factory churn',
)


def replay(case, mutant='', verbose=False):
    s = State()
    path = []
    tokens = deque(case.trace.split())
    while tokens:
        action, _, expected = tokens.popleft().partition(':')
        path.append(action)
        if action == 'lock':
            before = s
        prior = s
        try:
            s, result = step(s, action, mutant, case.cap)
            if result == 'blocked' and expected != 'blocked':
                raise Violation('blocked at ' + action)
        except Violation as error:
            if (mutant, str(error)) not in case.faults:
                raise AssertionError(f'{case.name}: {path}: {error}') from error
            print(f'{case.name}/{mutant}: {" ".join(path)} -> {error}')
            return
        if verbose:
            print(f'{action}: {result}; pub={s.published} pending={[t.pending for t in s.retired]} '
                  f'guards={[r.guards if r else None for r in s.slab]} reclaimed={s.reclaimed}')
        if action == 'abort':
            require(s == before, 'failed admission changed obligations')
        if action == 'begin0' and result == 'limit':
            require(s == prior, 'overflow changed obligations')
        if action == 'issue0' and result == 'none' and prior.slab[0].depth:
            require(s.slab[0] == replace(prior.slab[0], loaded=IDLE), 'nested null changed interval')
        if action == 'return' and s.queued_guard:
            require(step(s, 'replay', mutant)[1] == 'blocked', 'queue can drain without reuse')
        if action == 'enqueue':
            expected = 'accepted' if mutant == 'self-wait' else 'refused'
        if action == 'begin0' and expected == 'limit' and result == 'ok':
            # Follow unexpected admission through issue to test the actual grant.
            tokens.extendleft(('issue0:limit', 'load0'))
            continue
        require(not expected or result == expected, f'{case.name}: {path}: {result} != {expected}')
    require(not any(m == mutant for m, _ in case.faults), f'{mutant} survived {case.name}')
    require(s.reclaimed == tuple(range(1, case.reclaims + 1)) and s.reclaimed and not s.retired
            and not s.pins() and not s.registering and s.phase == 'free'
            and not any(r and (r.depth or r.loaded != IDLE) for r in s.slab), case.name)
    if case.name in ('close-inner', 'close-outer'):
        require(s.slab[0].departures == 1, 'expected exactly one departure')
    if case.name == 'wrap':
        require(s.slab[0].epoch == 0 and s.slab[0].departures == 4, 'wrap not reached')


def explorations():
    # Fixed program lengths are the bounds. In particular, don't prune the
    # fourth flip to make the multi-reader search fit the state budget.
    one = 'start register '
    enter = 'begin0 load0 issue0 '
    nested = enter * 2 + 'release0 last0 '
    flip = commit() + 'poll0 finish '
    yield 'reuse', one, (flip * 2, nested), 2
    yield 'fourth', one, (flip * 4, enter + 'release0'), 4
    yield 'two-readers', one * 2, (commit(2) + 'poll0 poll1 finish', nested,
                                  'begin1 load1 issue1 release1'), 1
    yield 'close', one, (commit() + commit(close=True) + 'poll0 finish',
                         enter * 3 + 'last0 release0 release0'), 2
    yield 'wrap', one, (flip, (enter + 'release0 ') * 4), 1
    yield 'weak-death', one, (flip, 'drop0'), 1
    yield 'new-generation', one + enter + commit(), ('poll0 finish', 'release0 drop0 start register'), 1
    yield 'late-registration', one + 'lock ', ('pin close visit unlock poll0 finish',
                                              'start register', enter + 'release0'), 1


def explore(name, setup, actors, count):
    programs = [actor.split() for actor in actors]
    bounds = tuple(map(len, programs))
    s = State()
    for action in setup.split():
        s, result = step(s, action)
        require(result != 'blocked', f'{name}: blocked setup')
    root = (s, (0,) * len(actors))
    seen = {root}
    queue = deque([(root, ())])
    terminals = edges = longest = 0
    while queue:
        (s, pcs), path = queue.popleft()
        if pcs == bounds:
            require(s.reclaimed == tuple(range(1, count + 1)) and s.reclaimed
                    and not s.retired and not s.pins() and s.phase == 'free'
                    and not any(r and (r.depth or r.loaded != IDLE) for r in s.slab),
                    f'{name}: incomplete continuation {path}')
            terminals += 1
            longest = max(longest, len(path))
            continue
        enabled = False
        for actor, pc in enumerate(pcs):
            if pc == bounds[actor]:
                continue
            action = programs[actor][pc]
            try:
                after, result = step(s, action)
            except (AssertionError, Violation) as error:
                raise AssertionError(f'{name}: {path + (action,)}: {error}') from error
            if result == 'blocked':
                continue
            enabled = True
            edges += 1
            # Retry a partially successful wait if two scans sampled different
            # intervals. Unchanged polls are stutter steps and aren't enqueued.
            retry = action.startswith('poll') and any(
                p.slot == int(action[-1]) for t in after.retired for p in t.pending)
            child = (after, put(pcs, actor, pc if retry else pc + 1))
            if child not in seen:
                require(len(seen) < STATE_BUDGET, f'{name}: exhausted {STATE_BUDGET} states')
                seen.add(child)
                queue.append((child, path + (action,)))
        require(enabled, f'{name}: no finite continuation {path}')
    require(terminals > 0, f'{name}: never reclaimed')
    print(f'{name}: setup={len(setup.split())} actor_steps={bounds} states={len(seen)} '
          f'edges={edges} terminals={terminals} longest={longest}')
    return len(seen), edges, terminals


def churn(cycles, pinning=False):
    """Alternate registrars. Resume the previous one only after this unlock."""
    s = State()
    paused = None
    deferred = []
    handles = probes = writers = capacity = blocks = 0
    for generation in range(1, cycles + 1):
        current = []
        slab, slot = register(s.slab, generation, set(deferred).union(s.pins()),
                              current if pinning else None)
        s = replace(s, slab=slab, generation=generation)
        # Both registrars may be paused here. Count references, not just the
        # distinct records to which they point.
        handles = max(handles, sum(r.handle for r in slab if r))
        probes = max(probes, len(current) + len(deferred))
        writers = max(writers, len(s.pins()))
        capacity = max(capacity, len(slab))
        blocks = max(blocks, sum(r is not None for r in slab))
        if not pinning:
            require(capacity <= 2 and blocks <= 2 and not probes and not writers,
                    f'growth at cycle {generation}')
        if paused is not None:
            s, _ = read_step(s, 'drop', paused, '', 3)
        paused, deferred = slot, current
    s, _ = read_step(s, 'drop', paused, '', 3)
    deferred.clear()
    retained = sum(r is not None for r in s.slab)
    require(not any(r and r.handle for r in s.slab), 'handle leak')
    print(f'{"pinning-sweep" if pinning else "churn"}: cycles={cycles} peak_handles={handles} '
          f'peak_probe_pins={probes} peak_writer_pins={writers} capacity={capacity} '
          f'peak_blocks={blocks} retained_blocks={retained}')
    return handles, probes, writers, capacity, blocks, retained


def check_churn(full):
    require(churn(1_000, pinning=True) == (2, 1_997, 0, 1_000, 1_000, 1_000),
            'pinning sweep did not reproduce historical growth')
    require(churn(1_000_000 if full else 10_000) == (2, 0, 0, 2, 2, 2), 'unexpected retention')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full-churn', action='store_true', help='run one million create/drop cycles')
    parser.add_argument('--replay', help='show one named trace and its controls instead of the suite')
    args = parser.parse_args()
    runs = list(cases())
    required = {name for group in REQUIRED for name in group.split()}
    if args.replay:
        if args.replay not in required:
            parser.error('choose a trace from: ' + ', '.join(sorted(required)))
        required = {args.replay}
    else:
        totals = [explore(*spec) for spec in explorations()]
        require(len(totals) == 8, 'missing exploration')
        states, edges, terminals = map(sum, zip(*totals))
        print(f'SC: budget={STATE_BUDGET}/search epoch_modulus={MODULUS} depth_caps=2,3 '
              f'states={states} edges={edges} terminals={terminals}')
    visited = set()
    failures = Counter()
    for case in runs:
        if args.replay and case.name != args.replay:
            continue
        require(case.name not in visited, 'duplicate case')
        replay(case, verbose=bool(args.replay))
        if case.name == 'drop-cycle':
            replay(case, 'hold-lock')  # the lock alone cannot block a lock-free drop
        for mutant, _ in case.faults:
            replay(case, mutant, bool(args.replay))
            failures[mutant] += 1
        visited.add(case.name)
    if 'churn' in required:
        check_churn(args.full_churn)
        visited.add('churn')
        failures['pinning-sweep'] += 1
    require(visited == required, f'schedule mismatch: {visited ^ required}')
    if not args.replay:
        require(failures == Counter({
            'first-coverage': 1, 'old-population': 2, 'slot-only': 1, 'previous-snapshot': 1,
            'inner-depart': 2, 'second-departure': 2, 'saturate': 1, 'hold-lock': 1,
            'locking-drop': 1, 'self-wait': 1, 'pinning-sweep': 1,
        }), f'missing control: {failures}')
    print(f'passed {len(visited)} schedules; reproduced {sum(failures.values())} counterexamples '
          f'across {len(failures)} mutants')
    print(0)


if __name__ == '__main__':
    main()
