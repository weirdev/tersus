# Concurrency proofs (design)

> This is the phased plan for proving data-race freedom, deadlock freedom, and lock-free / state-machine protocol properties in Tersus, extending Stage 6 concurrency (`REFERENCES.md`, `POINTERS.md`, `LANGUAGE.md`). All five phases (Phases 1–5) are implemented (see Status at the end).

[Verifying synchronization in Tersus](SYNCHRONIZATION.md) proposes replacing the single-word invariant model. Its [bounded SC checks](SYNCHRONIZATION.md#bounded-sc-checks) exercise the `left-right` design, not the validator or the generated code.

## Motivation

Tersus's validator reasons over single-threaded sequential MIR paths using congruence closure, difference constraints, linear arithmetic, one-level `forall`, struct invariants, and `shrinks` termination. Today `Thread::spawn` (`lib/std/thread/thread.tersus`) enforces share-nothing concurrency (`MirMoves.checkSpawns` rejects closures or results holding references) and is modeled sequentially as `f()`.

That leaves three gaps when writing concurrent code, especially code that uses raw `Addr<T>` pointers or shared synchronization primitives rather than exclusive `&mut` borrows:

1. **Shared-memory data races**: `Addr<T>` is `Copy` and freely aliasable. `Block<T>` + `Block::split` already proves race freedom for disjoint slices, but there is no way to share read access to overlapping memory across threads or transfer ownership through locks or atomics.
2. **Deadlock freedom**: There is no way to enforce lock ordering, require that every acquired lock is released along every path without runtime token overhead, or prove that a thread blocked on a channel or condition variable will be woken in finite steps.
3. **Lock-free & protocol properties**: There is no atomic invariant opening or ghost transition system to prove safety (`□ Inv`) and bounded progress (`◇ Goal`) across concurrent interleavings.

Rather than adding temporal-logic modal operators (`□`, `◇`, `U`) directly to the bounded heuristic solver, this plan reduces race freedom, deadlock freedom, and protocol verification to **linear ghost tokens, integer orderings, invariants, and `shrinks` termination** — mechanisms Tersus already has.

---

## Phase 1: General `ghost` types and ghost functions

### Goal
Lift the `Block<T>`-only restriction on `ghost` (`LANGUAGE.md`, Addresses and permissions) so any user type — especially `linear struct` capability tokens, protocol phases, and auxiliary proof state — can be marked `ghost` and erased after validation with zero runtime cost.

### Changes
- `lib/parser/syntax/syntax.tersus`: Accept `ghost` on type declarations (`ghost struct`, `ghost linear struct`, `ghost enum`), `ghost fn`, locals, parameters, struct fields, and tuple elements.
- `lib/elaborate/`: Enforce ghost non-interference — runtime values may flow into ghost expressions, but ghost values may never influence runtime control flow, runtime fields, or runtime return values.
- `lib/mir/moves/`: Apply existing linearity checks (`linear struct` / `linear enum` used exactly once on every path) to `ghost linear` types identically to `Block<T>`.
- `lib/mir/erase/erase.tersus`: Generalize `isGhostTypeIn` beyond `Type::TBlock` so all `ghost`-declared types, fields, locals, parameters, and `ghost fn` calls are erased before ownership and native codegen.

### Before
```tersus
// Today: `ghost` is only valid on Block<T>, so a linear capability token has runtime cost.
linear struct Held { maxLevel: Int };

fn enterLevel(h: Held, nextLevel: Int) -> Held
    [{ affirm nextLevel > h.maxLevel; }]
    [{ affirm return.maxLevel = nextLevel; }]
{
    return Held { maxLevel: nextLevel }; // passed at runtime on every call
};
```

### After Phase 1
```tersus
ghost linear struct Held { maxLevel: Int };

// Zero runtime bytes and zero runtime instructions: `Held` is checked by MirMoves
// (must be used once along every path) and by the validator, then erased by mir_erase.
fn enterLevel(ghost held: Held, nextLevel: Int) -> ghost Held
    [{ affirm nextLevel > held.maxLevel; }]
    [{ affirm return.maxLevel = nextLevel; }]
{
    return ghost Held { maxLevel: nextLevel };
};
```

---

## Phase 2: Fractional `Block<T>` permissions and cross-thread `Addr<T>` sharing

### Goal
Prove **no read-write or write-write data races** on aliased `Addr<T>` memory across threads without relying on `&mut` borrow rules.

### Changes
- `lib/stdlib.tersus` & `lib/mir/encode/`: Add a positive ghost integer weight `frac(b)` (with full weight `full(b)`) to `Block<T>` and two ghost operations:
  - `Block::share(b, k)` (`0 < k < frac(b)`) -> `(b1, b2)` with the same `base`/`origin`/`start`/`cap`/`filled`/`at`, `frac(b1) = k`, and `frac(b2) = frac(b) - k`.
  - `Block::unshare(b1, b2)` (same `base`/`origin`/`start`/`cap`) -> `b` with `frac(b) = frac(b1) + frac(b2)`.
- Builtin contracts on memory operations:
  - `Addr::get` requires `frac(b) > 0`.
  - `Addr::write`, `Addr::take`, `Addr::dropValue`, `Addr::dropRange`, `Addr::resize`, and `Addr::free` require `frac(b) = full(b)`.
- `lib/mir/moves/` (`checkSpawns`) & `lib/std/thread/`: `Thread::spawn` closures can move `Addr<T>` and `ghost Block<T>` (disjoint slices from `Block::split` for concurrent writes, or fractional shares from `Block::share` for concurrent reads). Because `Addr::write` requires `frac = full` and fractions sum to `full`, no thread can write while any other thread holds a share. A fraction is not exclusive just because the token moved: sharing still requires a shareable element type.

### Transfer and protected state

`Send` (moving a value) and `Sync` (sharing a reference) do not establish a
loan, a region, or permission to use an address. The generated declarations
for atomic and local invariants identify their proof-state type in their
compiler metadata. Linking keeps that state and its field types reachable
through the handle, including when the state is generic and has no concrete
layout. This metadata describes where to look; it does not by itself authorize
a transfer.

| Storage path | How the payload is exposed | Required rule when protected-payload qualification is enabled |
|---|---|---|
| `MpmcChannel<T>` via `MpmcRing<T>`, and `Oneshot<T>` via `OneshotSlot<T>` | A filled slot gives up its value on receive | `T: Send` |
| Pool `ResultSlot<T>` | A single take transfers the result; cancellation must still dispose of unclaimed ownership once | `T: Send` |
| `OblOneshot<T>::withRecv`, `RwLock<T>`, `OnceCell<T>` | A reader can borrow the payload in place | Retain `Send + Sync` |
| `Mutex<T>` via `MutexInv<T>` | Exclusive access under a lock | `T: Send` only after callback loans are proved to end before unlock |
| `LazyLock<T, F>` | Shares the initialized `T`; consumes `F` once | `T: Send + Sync`, `F: Send` |

These are rules for the specified storage paths, not for every field of a
wrapper. Other fields still need checking. A wrapper's name, layout, or `@lang`
annotation is not evidence that it implements the protocol. No positive rule
is enabled until the compiler can tie both the implementation and the original
payload substitutions to the actual specialized operation.

Source calls to raw `spawnTask` and `joinTask` are reserved for the audited
`std::thread` module. The front end checks the bytes it actually loaded, not
just the `--std-root` mount. It compares against a compiled copy of the audited
source, so the frontend does not need a separate copy of SHA-256. If the file
changes, review both pairing paths and run `python3 scripts/update_raw_task_source.py`.
Use `Thread::spawn` and join
its typed handle to carry borrowed data until join. The separate `fn(Int)` OS
thread entry point is outside this guarantee. A failed OS launch drops the
moved closure, frees the job and result slot, and yields `(0, null)`:
`Thread::spawn` then traps with status 103, `Thread::trySpawn` returns a handle
whose `tryJoin` gives `None`, and joining such a handle traps before it reads
or frees a slot.

### Before
```tersus
// Today: threads cannot share memory at all; even read-only sharing requires cloning.
a = clone(buf);
b = clone(buf);
t1 = Thread::spawn(|| sum(a));
t2 = Thread::spawn(|| maxVal(b));
```

### After Phase 2
```tersus
// Two threads concurrently read the same aliased Addr<Int> via fractional Block shares.
// Any attempt to call Addr::write inside either thread fails validation:
//   Could not prove: frac(b) = full(b)
(p, ghost blk) = Addr::alloc(n);
// ... initialize p[0..n] ...
(ghost r1, ghost r2) = Block::share(blk, full(blk) / 2);

t1 = Thread::spawn(|| readSum(p, n, ghost r1));
t2 = Thread::spawn(|| readMax(p, n, ghost r2));

(s, ghost r1Back) = t1.join();
(m, ghost r2Back) = t2.join();
ghost fullBlk = Block::unshare(r1Back, r2Back);        // frac = full again
ghost fullBlk = Addr::write(p, 0, s + m, fullBlk);     // exclusive write proved race-free
```

---

## Phase 3: Lock-ordered `Mutex<T>` / `RwLock<T>` with ghost invariants

### Goal
Prove **no data races** on shared mutable state, **preservation of shared invariants** across critical sections, and **no lock-cycle deadlock**.

### Changes
- `lib/std/sync/`: Add `Mutex<T>` (holding a runtime lock word, `Addr<T>`, and a `level: Int`) and `RwLock<T>`, plus `linear struct Guard<T>` (must be unlocked on every path).
- Per-thread `ghost linear struct Held { maxLevel: Int }` (from Phase 1):
  - `Mutex::lock(m, ghost held)` requires `affirm m.level > held.maxLevel;`, returns `(Guard<T>, ghost Block<T>, ghost Held)` with `newHeld.maxLevel = m.level`, `frac(blk) = full(blk)`, and assumes `T`'s struct invariant on slot `0`.
  - `Mutex::unlock(guard, ghost blk, ghost held, prevLevel)` requires `T`'s struct invariant on slot `0` and `frac(blk) = full(blk)`, consumes `Guard<T>` and `Block<T>`, and restores `Held { maxLevel: prevLevel }`.
  - `RwLock::readLock` yields a fractional `Block<T>` (`0 < frac < full`); `RwLock::writeLock` yields `frac = full`.
- Because `Guard<T>` is `linear` and non-`~` functions prove termination (`shrinks`), every lock acquired in a terminating function is released in finite steps, and strict level ordering (`m1.level < m2.level`) rules out circular wait.

### Before
```tersus
// Today: no Mutex/RwLock primitive, no shared mutable state across threads,
// and no static check against AB/BA lock-order inversion.
```

**After Phase 3**
```tersus
struct Account { balance: Int } invariant [{ affirm balance >= 0; }];

// Proves:
//   1. No data race (writes require the Mutex's exclusive ghost Block<Account>)
//   2. Balance invariant holds at every unlock
//   3. No lock-cycle deadlock (strictly increasing level order + linear Guard + termination)
fn transfer(a: &Mutex<Account>, b: &Mutex<Account>, amount: Int, ghost held: Held) -> ghost Held
    [{ affirm amount >= 0; affirm a.level > held.maxLevel; affirm b.level > a.level; }]
    [{ affirm return.maxLevel = held.maxLevel; }]
{
    define prev = held.maxLevel;
    (ga, ghost ba, ghost h1) = a.lock(ghost held);   // ok: a.level > held.maxLevel
    (gb, ghost bb, ghost h2) = b.lock(ghost h1);     // ok: b.level > a.level (reversed order fails validation)

    accA = Addr::get(a.addr(), 0, &ba);
    accB = Addr::get(b.addr(), 0, &bb);
    if accA.balance >= amount {
        ghost ba = Addr::write(a.addr(), 0, Account { balance: accA.balance - amount }, ba);
        ghost bb = Addr::write(b.addr(), 0, Account { balance: accB.balance + amount }, bb);
    };

    ghost h1 = b.unlock(gb, ghost bb, ghost h2, a.level); // re-checks Account invariant
    return a.unlock(ga, ghost ba, ghost h1, prev);        // omitting either unlock fails MirMoves
};
```

---

## Phase 4: Linear ghost obligations for channels and condition variables (blocking liveness)

### Goal
Extend deadlock freedom to blocking synchronization (`Channel<T>`, `CondVar`) so a waiting thread is proved never to block forever because another thread forgot to send or signal, or because two threads wait on each other in a cycle.

### Changes
- `lib/std/sync/`: Add `Channel<T>` (carrying `level: Int`) and `ghost linear struct MustSend<T> { ch: Int, level: Int }` (following Chalice / Leino–Müller wait-order obligations).
- Obligation discipline:
  - Creating a oneshot channel (or reserving a send) yields `(Sender<T>, Receiver<T>, ghost MustSend<T>)`.
  - `Sender::send(tx, val, ghost obl)` consumes `MustSend<T>`. Linearity forces every code path — including error/early-return paths — to discharge `MustSend<T>` (or pass it on to another terminating thread), and termination (no `~`) guarantees discharge in finite steps.
  - `Receiver::recv(rx, ghost held)` requires `affirm rx.level > held.maxLevel;` and forbids holding any `MustSend` whose level is `<= rx.level` (no self-deadlock or cross-channel wait cycle).
  - Condition variables use the same pattern (`MustSignal` obligation + `level` check on `wait`).

### Before
```tersus
// Today: nothing catches a producer forgetting to send on an early return,
// or a consumer calling recv() while holding a lock the producer needs.
```

### After Phase 4
```tersus
fn worker(tx: Sender<Int>, x: Int, ghost obl: MustSend<Int>) -> Int
    [{ affirm obl.ch = tx.id(); }]
    [{ }] // no `~`: must terminate, so `obl` must be sent in finite steps
{
    if x < 0 {
        // Returning without sending is rejected by MirMoves:
        //   "obl is linear and is not used"
        tx.send(0, ghost obl);
        return 0;
    };
    tx.send(x * 2, ghost obl);
    return 1;
};

fn coordinator(x: Int, ghost held: Held) -> (Int, ghost Held)
    [{ }]
    [{ affirm return.1.maxLevel = held.maxLevel; }]
{
    (tx, rx, ghost obl) = Channel::oneshot(held.maxLevel + 1);
    t = Thread::spawn(|| worker(tx, x, ghost obl)); // transfers obligation to terminating thread
    v = rx.recv(ghost held);                        // ok: rx.level > held.maxLevel
    _ = t.join();
    return (v, ghost held);
};
```

---

## Phase 5: Atomic state-transition invariants and ghost protocols (lock-free & TLA+-style safety/progress)

### Goal
Validate **lock-free algorithms** (atomics/CAS without locks) and **protocol temporal properties** — safety (`□ Inv`), monotonic state transitions (`□ (s -> ○ step(s, s'))`), and bounded progress (`◇ Goal`) — without adding temporal modal operators to the solver.

### Changes
- `lib/parser/syntax/` & `lib/elaborate/`: Add an `atomic_invariant` declaration tying an `Atomic<T>` state value to:
  - an `invariant` block relating the atomic state to owned ghost resources (e.g. `Option<Block<T>>`), and
  - a `step` block (using `pred` / `=>`) defining allowed state transitions `(old, new)`.
- `lib/mir/encode/` & `lib/validation/`: Open the invariant for exactly one atomic operation (`load`, `cas`, `observe`, `loadAfter`) called directly on the handle (`a.cas(old, new, ghost dep)`; the zero-binder `atomic(a) { op }` wrapper that once marked it stood for `op` alone and is retired):
  - On entry, the validator introduces a fresh `cur` value satisfying `invariant` (plus any rely-stable monotonic witness the thread previously observed, e.g. `cur >= obs.minState` when `step` implies `old <= new`).
  - On exit, the validator checks `step(cur, next)` and re-checks `invariant` on `next`, transferring any ghost `Block<T>` into or out of the invariant atomically.
  - Safety (`□ Inv`) is proved inductively across every atomic step; bounded progress (`◇ Goal`) is proved using `shrinks` over the protocol state.

### Before
```tersus
// Today: lock-free handoff through an atomic flag cannot transfer ownership of a
// ghost Block<T> without an unverified `assume` / `Block::assumeRaw`.
```

### After Phase 5
```tersus
// Lock-free one-shot handoff: 0 = Empty, 1 = Ready (invariant holds Block<Int>), 2 = Taken
pred handoffStep(old, new) [{
    affirm old <= new;
    affirm new <= 2;
    affirm old = 0 => new <= 1;
}];

atomic_invariant HandoffInv(state: Int, p: Addr<Int>, ghost slot: Option<Block<Int>>) {
    invariant [{
        affirm state >= 0; affirm state <= 2;
        affirm state = 1 => slot is Option::Some;
        affirm state = 1 => base((slot as Option::Some).v) = p;
        affirm state = 1 => filled((slot as Option::Some).v, 0) = true;
    }];
    step [{ affirm handoffStep(old, new); }];
};

// Producer writes privately, then atomically publishes value + ghost Block<Int>
fn publish(flag: &Atomic<Int, HandoffInv>, p: Addr<Int>, val: Int, ghost blk: Block<Int>) -> Int
    [{ affirm base(blk) = p; affirm cap(blk) = 1; affirm frac(blk) = full(blk); }]
    [{ }]
{
    ghost blk = Addr::write(p, 0, val, blk); // exclusive write: no race possible
    // Checks handoffStep(0, 1) and HandoffInv; deposits `blk` into the shared invariant
    flag.cas(0, 1, ghost Option::Some { v: blk });
    return 0;
};

// Consumer atomically transitions 1 -> 2 and receives the exclusive ghost Block<Int>
fn tryTake(flag: &Atomic<Int, HandoffInv>, p: Addr<Int>) -> Option<Int> [{ }] [{ }] {
    res = flag.cas(1, 2, ghost Option::None);
    match res {
        Option::Some { v: ghost blk } => {
            x = Addr::get(p, 0, &blk); // proved safe & race-free
            _ = Addr::free(p, blk);
            return Option::Some { v: x };
        },
        Option::None => { return Option::None; },
    };
};
```

---

## Summary

| Phase | Core addition | Properties newly provable |
|---|---|---|
| **1** | General `ghost` types & `ghost fn` | Zero-cost linear tokens & protocol state |
| **2** | Fractional `Block<T>` + cross-thread `Addr<T>` | Data-race freedom for concurrent reads + disjoint writes without `&mut` borrow rules |
| **3** | `Mutex`/`RwLock` with level + `Guard` + invariant | Data-race freedom on shared mutable state + lock-cycle deadlock freedom |
| **4** | Linear `MustSend`/`MustSignal` obligations + wait-levels | Deadlock freedom / liveness for channels & condition variables |
| **5** | `atomic_invariant` + transition `step` + rely stability | Lock-free data-race freedom + TLA+-style safety (`□ Inv`) and bounded progress (`◇ Goal`) |

Phases 1–4 require almost no new solver theory: they reuse `MirMoves` linearity, integer difference constraints (`level > maxLevel`, `frac > 0`), `pred`/`=>`, and `shrinks` termination. Phase 5 adds the single-step atomic invariant opening and rely-stability check on top.

## Status

- **Synchronous concurrency stdlib foundation**: Landed (`std::atomic`, `std::sync::{park,locks,channel}`, `examples/concurrency.tersus`, PRs #370, #373, #375, #379).
- **Phase 1 (General `ghost` types and ghost functions)**: **Done** — `ghost struct`, `ghost linear struct`, `ghost enum`, `ghost linear enum`, `ghost fn` (top-level and `impl` methods), `ghost` parameters/returns/fields/tuples/locals/expressions, elaborator non-interference & purity checks, `MirMoves` linearity, cross-module interface export, and zero-runtime-cost erasure in `lib/mir/erase/erase.tersus` (`tests/corpus/ghost.tests`).
- **Phase 2 (Fractional `Block<T>` permissions and cross-thread `Addr<T>` sharing)**: **Done** — `frac(b)`/`full(b)` ghost weights (`full(b) = 1073741824`), `Block::share(b, k)` / `Block::unshare(b1, b2)`, fractional preconditions (`Addr::get` requires `frac(b) > 0`; `Addr::write`/`take`/`dropValue`/`dropRange`/`resize`/`free`/`Block::cast` require `frac(b) = full(b)`), `whole(b)` expanded to include `frac(b) = full(b)`, `lib/mir/erase/` zero-cost erasure of all fractional ops, and `ReadSlice<E>` in `lib/std/thread/thread.tersus` (`tests/corpus/fractional.tests`).
- **Phase 3 (Lock-ordered `Mutex<T>` / `RwLock<T>` with ghost invariants)**: **Done** — `std::sync::ordered` (`ghost linear struct Held`, `ghost struct LevelTag`, `OrderedMutex<T>` backed by `MutexCore<T>`, linear `OrderedMutexGuard<T>`, `@sharesInner OrderedRwLock<T>` backed by `RwCore<T>`, linear `OrderedReadGuard<T>` / `OrderedWriteGuard<T>`) enforcing strictly increasing lock levels, LIFO guard release, protected struct invariants, non-`Copy` guard accessors (`set`/`replace`/`withGuard`/`writeSet`/`writeReplace`/`withReadGuard`/`withWriteGuard`/`intoInner`), live-guard `Drop`/`intoInner` trap guards and `stateAddr` ownership checks, `@sharesInner` `!Sync` enforcement on `OrderedRwLock<T>`, and zero assumptions / zero runtime cost for `Held`/`LevelTag` (`tests/corpus/lock_order.tests`, `tests/corpus/sync.tests`). `std::sync::locks` also provides unboxed `LazyLock<T, F>` over `OnceCell<T>` + `MutexCore<Option<F>>` (`new`/`withBackend`/`isInitialized`/`withRef`/`get`/`intoInner`, running `F` at most once outside locks with Release–Acquire publication before reading/cloning, inheriting `OnceCell<T>`'s `@sharesInner` for `T` while keeping owned `!Sync` captures in `F` `Send`).
- **Phase 4 (Linear ghost obligations for channels and condition variables)**: **Done** — `std::sync::obligations` (`ghost linear struct OblDebt`, `ghost linear struct MustSend<T>`, `ghost linear struct MustSignal`, `@sharesInner OblOneshot<T>` backed by `RwCore<OnceValue<T>>` + `AtomicU32` with no placeholder or `T: Copy` bound, terminating `send`, `recv`/`withRecv`, and `pub chId: Int`; `OblCondVar`) enforcing Chalice wait-order (`self.level > held.maxLevel` / `guard.prev.value` and `debt.pending > 0 => self.level < debt.minLevel`) and linear obligation discharge on every code path with zero assumptions and zero runtime cost for ghost obligations (`tests/corpus/obligations.tests`).
- **Phase 5 (Atomic state-transition invariants and ghost protocols)**: **Done** — `atomic_invariant Name(state: Int, ..., [ghost ...]) { invariant [{ ... }]; [monotonic] step [{ ... }]; };` and single-operation opening (each `load`/`cas`/`observe`/`loadAfter` call on the handle; the zero-binder `atomic(a) { op }` wrapper is retired) backed by internal-only erased ghost MIR ops (`atomicGhostDeposit`/`atomicGhostSwap`/`atomicGhostRead`), verifying inductive `□ Inv` safety, monotonic rely-stability (`monoName`, `observe`, `loadAfter`), bounded progress (`shrinks`), and zero-assumption lock-free `Block<T>` ownership transfer across OS threads (`tests/corpus/atomic_invariant.tests`, `examples/verified_ledger.tersus`).
- **Async concurrency stdlib (`std::async`)**: **Done** — `std::async::{waiter,combinators,locks,channel,ordered,obligations}` (PRs #414, #417, #418, #419) brings refcounted async locks, bounded MPMC / oneshot channels, cooperative `yieldNow`/`join2`/`select2`, lock-ordered `AsyncOrderedMutex`/`AsyncOrderedRwLock` (linear `pollStep`/`takeGuard`/`cancel`/`wait` reusing `Held`), and Chalice wait-ordered `AsyncOblOneshot`/`AsyncOblNotify`/`AsyncOblCondVar` (reusing `OblDebt`/`MustSend`/`MustSignal`, with lock-free terminating `send` and `Future<T>` `recv`/`wait`) to `std::task`/`std::future` with zero assumptions (`tests/corpus/async_{core,locks,channel,proofs}.tests`, `examples/async_verified_ledger.tersus`).
