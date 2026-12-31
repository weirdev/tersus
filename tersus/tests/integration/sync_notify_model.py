#!/usr/bin/env python3
"""D0e: bounded SC interleavings and representation costs, not a runtime benchmark.

One already pending receiver (slot 0), up to two first polls (1, 2),
one sender. An exclusive &mut receiver can repoll OR cancel, not both.
Snapshot IDs denote allocation generations, not addresses. Each snapshot
member is a strong reference to the same mutable slot, never a waker copy.
"""

import argparse
from collections import deque
from time import perf_counter
from typing import NamedTuple


EMPTY, TAKEN, CANCELED = 0, 1, 2
CLOSED = -1
POINTER, BANKS = 'pointer', 'state'
ENCODINGS = POINTER, BANKS
OLD, A, B, NEW, PROBE = range(1, 6)  # unique owned waker rights


class Slot(NamedTuple):
    # Low bits are terminal flags. Armed payload: aligned owning pointer
    # (abstract address 4*right) or index+1 of an inline waker bank.
    word: int = EMPTY
    banks: tuple = ()

    def owner(self):
        if self.word == EMPTY or self.word & (TAKEN | CANCELED):
            return 0
        payload = self.word >> 2
        return self.banks[payload - 1] if self.banks else payload

    def arm(self, encoding, right):
        if encoding == POINTER:
            return Slot(right << 2)
        # Prepare the inactive bank privately; only the selector is published.
        return Slot(8, (0, right)) if self.word == 4 else Slot(4, (right, 0))

    def take(self):
        # Sender fetch_or(TAKEN); Canceled dominates even after the OR.
        return Slot(self.word | TAKEN), self.owner()

    def cancel(self):
        # One strong CAS from the receiver's last published word. Only the
        # sender can have changed it, in which case Taken is irrevocable.
        return (Slot(CANCELED), self.owner()) if self.owner() else (self, 0)

    def exchange(self, expected, prepared):
        # Never resurrect a terminal slot. A failed CAS returns the unused right.
        return (prepared, self.owner()) if self.word == expected else (self, prepared.owner())


def will_wake(encoding, cached_key, context_key):
    # The receiver caches (data, vtable tag). Never borrow from a slot that
    # may concurrently have handed the owning pointer to the sender.
    return encoding == POINTER and cached_key == context_key


class Poll(NamedTuple):
    pc: str = 'clone'
    base: int = CLOSED
    retire: int = CLOSED
    result: str = ''


class State(NamedTuple):
    word: int = 0
    snapshots: tuple = ((0,), None, None)
    slots: tuple = (Slot(), Slot(), Slot())
    gate: int = 0
    polls: tuple = ()
    sender: str = 'write'
    value: bool = False
    final: int = CLOSED
    cursor: int = 0
    waking: int = 0
    receiver: str = 'idle'
    displaced: int = 0
    ready: bool = False
    queued: frozenset = frozenset()
    issued: frozenset = frozenset((OLD, PROBE))
    woke: frozenset = frozenset()
    dropped: frozenset = frozenset()


def put(items, i, item):
    return items[:i] + (item,) + items[i + 1:]


class Violation(Exception):
    pass


def require(ok, reason):
    if not ok:
        raise Violation(reason)


def snapshot(s, p):
    require(p != CLOSED and s.snapshots[p] is not None, f'UAF/ABA: dereference freed P{p}')
    return s.snapshots[p]


def try_edit(s, actor):
    if s.gate:
        require(s.gate != actor, 'reentrancy: drop re-enters own edit gate')
        return s
    return s._replace(gate=actor)


def callback(s, actor, kind, right):
    # Adversarial callback: synchronously try a queue inspection, then release.
    # A different registrar may be paused; contention never blocks the caller.
    if s.word == CLOSED:
        require(s.value, 'observed Closed before value')
    else:
        nested = try_edit(s, actor)
        if nested.gate == actor:
            snapshot(nested, nested.word)
    if kind == 'clone':
        require(right not in s.issued, 'duplicate clone')
        return s._replace(issued=s.issued | {right})
    require(right in s.issued - s.dropped - s.woke, f'double consumption of {right}')
    if kind == 'wake':
        return s._replace(woke=s.woke | {right})
    return s._replace(dropped=s.dropped | {right})


def destroy(s, actor, p):
    snapshot(s, p)
    require(p not in (s.word, s.final), 'destroying published snapshot')
    s = s._replace(snapshots=put(s.snapshots, p, None))
    # Test-only destructor canary. Live slots normally survive in P', so
    # releasing P alone need not invoke any actual slot's waker destructor.
    if p == 0:
        s = callback(s, actor, 'drop', PROBE)
    require(s.gate != actor, 'snapshot destroyed before release')
    return s


class Model:
    def __init__(self, encoding, race, mutant=''):
        self.encoding = encoding
        self.race = race
        self.mutant = mutant
        self.initial = State(
            slots=(Slot().arm(encoding, OLD), Slot(), Slot()),
            polls=(Poll(), Poll()) if race == 'builders' else (Poll(),),
            receiver={'cancel': 'cancel', 'builders': 'idle', 'single': 'idle'}.get(race, 'prepare'),
        )

    def poll(self, s, i):
        p = s.polls[i - 1]
        right = (A, B)[i - 1]

        def advance(state, pc, **updates):
            new = p._replace(pc=pc, **updates)
            return state._replace(polls=put(state.polls, i - 1, new))

        if p.pc == 'clone':
            if s.word == CLOSED:
                return advance(s, 'done', result='Ready'), 'Closed: Ready'
            base = s.word if self.mutant == 'early' else CLOSED
            s = callback(s, i, 'clone', right)
            return advance(s, 'try', base=base), f'cache P{base}' if base != CLOSED else 'clone'
        if p.pc == 'try':
            s = try_edit(s, i)
            if s.gate != i:
                return advance(s, 'loser'), 'gate busy'
            return advance(s, 'read'), 'win gate'
        if p.pc == 'loser':
            # Only inspect the sentinel. Never retain or follow an open address.
            if s.word == CLOSED:
                return advance(s, 'unused', result='Ready'), 'Closed: Ready'
            return advance(s, 'schedule'), 'open bit'
        if p.pc == 'schedule':
            if self.mutant == 'inline' and s.gate and s.word != CLOSED:
                # Replay the nested poll's try and loser check with the holder
                # frozen. Returning to the same PC adds another stack frame.
                nested = s._replace(polls=put(s.polls, i - 1, Poll(pc='try')))
                nested, _ = self.poll(nested, i)
                nested, _ = self.poll(nested, i)
                require(nested != s, 'inline recursion: wakeByRef -> poll -> busy -> wakeByRef')
            s = s._replace(queued=s.queued | {i})
            return advance(s, 'unused', result='Pending'), 'wakeByRef (later poll)'
        if p.pc == 'read':
            if s.word == CLOSED:
                return advance(s, 'release', result='Ready'), 'Closed: Ready'
            base = p.base if self.mutant == 'early' else s.word
            return advance(s, 'build', base=base), f'read P{base}'
        if p.pc == 'build':
            kept = tuple(j for j in snapshot(s, p.base)
                         if not s.slots[j].word & CANCELED
                         and not (self.mutant == 'gap' and s.slots[j].word == EMPTY))
            s = s._replace(snapshots=put(s.snapshots, i, kept + (i,)),
                           slots=put(s.slots, i, Slot().arm(self.encoding, right)))
            return advance(s, 'cas'), f'build P{i}={kept + (i,)}'
        if p.pc == 'cas':
            if s.word == CLOSED:
                return advance(s, 'release', retire=i, result='Ready'), 'CAS lost to Closed'
            require(s.word == p.base, 'stale snapshot CAS')
            s = s._replace(word=i)
            return advance(s, 'release', retire=p.base, result='Pending'), f'install P{i}'
        if p.pc == 'release':
            require(s.gate == i, 'lost gate')
            if self.mutant == 'under' and p.retire == p.base != CLOSED:
                destroy(s, i, p.retire)
            s = s._replace(gate=0)
            return advance(s, 'unused' if p.retire == CLOSED else 'retire'), 'release'
        if p.pc == 'retire':
            s = destroy(s, i, p.retire)
            if p.retire == i:
                slot, removed = s.slots[i].cancel()
                require(removed == right, 'lost unpublished right')
                s = s._replace(slots=put(s.slots, i, slot))
            return advance(s, 'unused' if p.retire == i else 'done'), f'free P{p.retire}'
        require(p.pc == 'unused', 'unknown registrar step')
        return advance(callback(s, i, 'drop', right), 'done'), 'drop unused clone'

    def send(self, s):
        if s.sender == 'write':
            return s._replace(value=True, sender='close'), 'write value'
        if s.sender == 'close':
            require(s.value and s.word != CLOSED, 'bad close')
            return s._replace(word=CLOSED, final=s.word, sender='scan'), f'exchange P{s.word}->Closed'
        if s.sender == 'wake':
            s = callback(s, -1, 'wake', s.waking)
            return s._replace(waking=0, sender='scan'), f'wake {s.waking}'
        require(s.sender == 'scan', 'unknown sender step')
        members = snapshot(s, s.final)
        if s.cursor == len(members):
            return s._replace(sender='done'), 'finish'
        j = members[s.cursor]
        slot, right = s.slots[j].take()
        return s._replace(slots=put(s.slots, j, slot), cursor=s.cursor + 1,
                          waking=right, sender='wake' if right else 'scan'), f'take slot {j}'

    def receive(self, s):
        slot = s.slots[0]
        if s.receiver == 'prepare':
            context = (7, 1) if self.race == 'same' else (7, 2)
            if will_wake(self.encoding, (7, 1), context):
                return s._replace(receiver='check'), 'willWake hit'
            s = callback(s, -2, 'clone', NEW)
            pc = 'clear' if self.mutant == 'gap' else 'exchange'
            return s._replace(receiver=pc), 'clone replacement'
        if s.receiver == 'check':
            ready = s.word == CLOSED
            return s._replace(receiver='drop', ready=ready), 'SC Ready' if ready else 'SC Pending'
        if s.receiver == 'drop':
            if s.displaced:
                s = callback(s, -2, 'drop', s.displaced)
            return s._replace(receiver='done', displaced=0), 'finish cleanup'
        if s.receiver == 'cancel':
            updated, removed = slot.cancel()
            pc = 'drop'
        elif s.receiver == 'clear':
            if not slot.owner():
                return s._replace(receiver='check', displaced=NEW), 'already Taken'
            updated, removed, pc = Slot(), slot.owner(), 'store'
        elif s.receiver == 'store':
            updated, removed = slot.exchange(EMPTY, slot.arm(self.encoding, NEW))
            if removed:
                s = callback(s, -2, 'drop', removed)
            removed, pc = s.displaced, 'check'
        else:
            require(s.receiver == 'exchange', 'unknown receiver step')
            expected = self.initial.slots[0]
            updated, removed = slot.exchange(expected.word, expected.arm(self.encoding, NEW))
            pc = 'check'
        return s._replace(slots=put(s.slots, 0, updated), displaced=removed, receiver=pc), s.receiver

    def check_end(self, s):
        require(not s.gate and s.value and s.word == CLOSED, 'incomplete close')
        require(s.cursor == len(snapshot(s, s.final)), 'incomplete traversal')
        require(all(p is None or i == s.final for i, p in enumerate(s.snapshots)), 'leaked snapshot')
        for i, poll in enumerate(s.polls, 1):
            if poll.result == 'Pending':
                require(i in s.queued or (A, B)[i - 1] in s.woke, f'lost wakeup: registrar {i}')
            else:
                require(poll.result == 'Ready', 'no poll result')
        if self.race != 'cancel' and not s.ready:
            latest = NEW if self.race == 'changed' or (self.race == 'same' and self.encoding == BANKS) else OLD
            require(latest in s.woke, f'lost wakeup: Pending receiver missing right {latest}')
        if self.race == 'cancel':
            require(bool(s.slots[0].word & CANCELED) == (OLD in s.dropped), 'cancel/take mismatch')
        require(not any(slot.owner() for slot in s.slots), 'live right after drain')
        # Channel destruction is the first point at which final may be freed.
        s = destroy(s._replace(final=CLOSED), -3, s.final)
        require(s.issued == s.dropped | s.woke, 'unaccounted waker')

    def steps(self, s):
        for i, poll in enumerate(s.polls, 1):
            if poll.pc != 'done':
                yield f'R{i}', self.poll(s, i)
        if s.receiver not in ('idle', 'done'):
            yield 'receiver', self.receive(s)
        if s.sender != 'done':
            yield 'send', self.send(s)

    def explore(self):
        queue = deque([self.initial])
        parent = {self.initial: None}
        ends = 0
        while queue:
            s = queue.popleft()
            try:
                if s.sender == 'done' and s.receiver in ('idle', 'done') and all(
                        p.pc == 'done' for p in s.polls):
                    self.check_end(s)
                    ends += 1
                    continue
                for actor, (child, action) in self.steps(s):
                    if child not in parent:
                        parent[child] = s, f'{actor}: {action}'
                        queue.append(child)
            except Violation as error:
                trace = [str(error)]
                while parent[s]:
                    s, action = parent[s]
                    trace.append(action)
                return len(parent), ends, ' -> '.join(reversed(trace))
        return len(parent), ends, ''

    def paused(self, after):
        s = self.initial
        target = 'release' if after else 'cas'
        while s.polls[0].pc != target:
            s, _ = self.poll(s, 1)
        require(s.gate == 1 and s.word == int(after), 'missed pause')
        frozen = s.polls
        n = len(snapshot(s, s.word))
        for steps in range(1, 3 + 2 * n + 1):
            s, _ = self.send(s)
            require(s.polls == frozen and s.gate == 1, 'sender advanced registrar')
            if s.sender == 'done':
                break
        require(s.sender == 'done' and (A in s.woke) == after, 'paused send failed')
        while s.polls[0].pc != 'done':
            s, _ = self.poll(s, 1)
        self.check_end(s)
        require((A in s.dropped) != after, 'wrong paused cleanup')
        return steps


def check_models():
    for encoding in ENCODINGS:
        for race in ('builders', 'changed', 'same', 'cancel'):
            count, ends, trace = Model(encoding, race).explore()
            require(not trace and ends, trace or 'no terminal states')
            print(f'{encoding} {race}: {count} states, {ends} terminal')
        model = Model(encoding, 'single')
        print(f'{encoding} paused before/after: {model.paused(False)}/{model.paused(True)} sender steps')
        for mutant, race, reason in [('early', 'builders', 'UAF/ABA'), ('gap', 'changed', 'lost wakeup'),
                                     ('under', 'builders', 'reentrancy'), ('inline', 'builders', 'inline recursion')]:
            _, _, trace = Model(encoding, race, mutant).explore()
            require(reason in trace, f'{mutant} survived or failed for wrong reason: {trace}')
            print(f'{encoding} rejected {mutant}: {trace}')


# Count target objects, not Python allocator calls: one Arc allocation per
# slot, one box per owning pointer, one packed array or cursor per publish,
# and one allocation per segment. Context handles and empty roots are inputs.
WIDTH = 32


class Entry:
    def __init__(self, slot):
        self.slot = slot


class Array:
    def __init__(self):
        self.entries = []
        self.allocs = self.slot_clones = self.segment_clones = 0
        self.retained = self.dead = 0

    def members(self):
        return iter(self.entries)

    def publish(self, entry):
        fresh = [e for e in self.entries if not e.slot.word & CANCELED]
        fresh.append(entry)
        self.allocs += 1
        self.slot_clones += len(fresh)
        self.retained = len(fresh)
        self.dead = 0
        self.entries = fresh


class Segment:
    def __init__(self, previous):
        self.previous = previous
        self.entries = []


class Log:
    def __init__(self):
        self.root = (None, 0)
        self.allocs = self.slot_clones = self.segment_clones = 0
        self.retained = self.dead = 0

    def members(self):
        return self.read(self.root)

    @staticmethod
    def read(root):
        tail, length = root
        while tail:
            yield from tail.entries[:length]
            tail, length = tail.previous, WIDTH

    def append(self, tail, entry):
        if tail is None or len(tail.entries) == WIDTH:
            tail = Segment(tail)
            self.allocs += 1
        tail.entries.append(entry)
        self.slot_clones += 1
        return tail

    def publish(self, entry):
        # Charge each rebuild to at least as many cancellations as survivors.
        # The dead count is a cost-model hint, never a readiness predicate.
        tail, _ = self.root
        if self.dead >= WIDTH and 2 * self.dead >= self.retained:
            tail = None
            for old in self.members():
                if not old.slot.word & CANCELED:
                    tail = self.append(tail, old)
            self.retained -= self.dead
            self.dead = 0
        elif tail:
            self.segment_clones += 1  # old tail into new cursor or new segment
        tail = self.append(tail, entry)
        self.allocs += 1
        # Publish a pointer to this immutable pair, not two atomic words.
        # The previous cursor cannot see an unpublished suffix.
        self.root = (tail, len(tail.entries))
        self.retained += 1


def check_compaction(encoding):
    log = Log()
    entries = [Entry(Slot().arm(encoding, i + 1)) for i in range(2 * WIDTH + 1)]
    log.publish(entries[0])
    first = log.root
    for entry in entries[1:-1]:
        log.publish(entry)
    require(list(Log.read(first)) == entries[:1], 'old cursor exposed new suffix')
    before = log.root
    for entry in entries[:-1:2]:
        entry.slot, _ = entry.slot.cancel()
        log.dead += 1
    log.publish(entries[-1])
    require(set(Log.read(before)) == set(entries[:-1]), 'compaction invalidated old cursor')
    survivors = entries[1:-1:2] + entries[-1:]
    require(set(log.members()) == set(survivors) and log.retained == len(survivors), 'bad compaction')


def benchmark(layout, encoding, cycles, burst):
    """One possible concurrent schedule, not host-thread contention timing.

    A wave arrives at a busy gate. Losers drop their temporary clones, queue
    once, then win in order. Keep every receiver live through the last install.
    Churn repeats waves of eight with same-target repoll then cancellation.
    Burst starts from empty for each wave size, without cancellation or repoll.
    """
    store = layout()
    peak_slots = peak_wakers = boxes = clones = 0
    wave = cycles if burst else 8
    start = perf_counter()
    for base in range(0, cycles, wave):
        queued = deque()
        live = []
        gate = None
        for client in range(base + 1, base + wave + 1):
            clones += 1
            if gate is None:
                gate = client
            else:
                # The gate holder keeps its clone. Each loser drops its own
                # before the next arrival; no slot allocated for retries yet.
                peak_wakers = max(peak_wakers, 2)
                queued.append(client)
        while gate is not None:
            client = gate
            entry = Entry(Slot().arm(encoding, client))
            boxes += encoding == POINTER
            live.append(entry)
            peak_slots = max(peak_slots, store.retained + 1)
            peak_wakers = max(peak_wakers, len(live))
            store.publish(entry)
            gate = None
            if queued:
                clones += 1
                gate = queued.popleft()
        if not burst:
            for client, entry in enumerate(live, base + 1):
                if will_wake(encoding, (client, 1), (client, 1)):
                    continue
                clones += 1
                peak_wakers = max(peak_wakers, len(live) + 1)
                old = entry.slot
                entry.slot, removed = old.exchange(old.word, old.arm(encoding, old.owner() + cycles))
                require(removed == old.owner(), 'lost displaced waker')
            for entry in live:
                entry.slot, removed = entry.slot.cancel()
                require(removed, 'empty cancellation')
                store.dead += 1
            live.clear()
    ms = (perf_counter() - start) * 1000
    remaining = list(store.members())
    armed = sum(bool(e.slot.owner()) for e in remaining)
    require(len(remaining) == store.retained and armed == (cycles if burst else 0), 'retention mismatch')
    require(peak_slots <= (wave if burst else wave + (1 if layout == Array else WIDTH)), 'unbounded retention')
    require(peak_wakers == wave + (not burst and encoding == BANKS), 'unexpected waker peak')
    if burst:
        expected = cycles * (cycles + 1) // 2 if layout == Array else cycles
        require(store.slot_clones == expected and set(remaining) == set(live), 'bad burst')
    if not burst or cycles in (1, 10, 64, 100, 1000):
        print('burst' if burst else 'churn', cycles, encoding, layout.__name__,
              f'allocs={cycles + boxes + store.allocs} (boxes={boxes}), '
              f'Arc clones slots/segments={store.slot_clones}/{store.segment_clones}, '
              f'waker clones={clones}, peak slots/wakers={peak_slots}/{peak_wakers}, '
              f'end={store.retained}/{armed}, {ms:.3f} ms')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('compiler', nargs='?', help='unused integration-runner argument')
    parser.add_argument('--full-bench', action='store_true')
    args = parser.parse_args()
    check_models()
    for encoding in ENCODINGS:
        check_compaction(encoding)
        for layout in (Array, Log):
            benchmark(layout, encoding, 100000 if args.full_bench else 800, burst=False)
            for n in range(1, 1001 if args.full_bench else 65):
                benchmark(layout, encoding, n, burst=True)


if __name__ == '__main__':
    main()
