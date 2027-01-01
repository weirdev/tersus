# Async and await foundations (design)

> **Status: Steps 28a, `std::async` concurrency stdlib, and Step 28b (`async fn`, generic `async fn`, `async fn` in traits & trait impls, `async` / `async move` blocks, and prefix `await`) implemented.** `std::task` (`lib/std/task/task.tersus`), `std::future` (`lib/std/future/future.tersus`), `std::async::{waiter,combinators,locks,channel,ordered,obligations}` (`lib/std/async/*.tersus`), `async fn` + generic `async fn` + `async fn` in traits/impls + `async` / `async move` blocks + prefix `await` (`lib/elaborate/asyncfn.tersus`, `lib/elaborate/lowercoroutine.tersus`, `lib/elaborate/traits.tersus`), `examples/{futures,async_await,async_verified_ledger}.tersus`, and `tests/corpus/{future,async_await,async_blocks,async_generics_traits,async_core,async_locks,async_channel,async_proofs}.tests` are implemented with zero assumptions. `linear async fn` (step 28c) remains follow-up work.

## The idea

Tersus's MIR already represents every function as a graph of basic blocks ending in terminators (`Call`, `SwitchBool`, `Goto`, `Return`), which maps directly onto stackless state-machine coroutines (`MirCoroutine`, step 28b). Before introducing `async fn` / `.await` syntax or coroutine lowering, the standard library needs a runtime-agnostic set of foundational types that both hand-written futures and future compiler-generated state machines implement.

This design adapts Rust's `core::task` and `core::future` stack:

- **`std::task`** (`lib/std/task/task.tersus`): `Poll<T>`, `RawWakerVTable`, `RawWaker`, `Waker`, `Context`.
- **`std::future`** (`lib/std/future/future.tersus`): the `Future` trait (`type Output;`), `SpecPred`/`TrivialSpec`, leaf futures (`Ready<T>`, `Pending<T>`, `PollFn<T, F>`), and single-step driver (`pollOnce`), depending only on `std::core` and `std::task`.
- **`std::async::block`** (`lib/std/async/block.tersus`): reusable pooled `Parker` (`atomic_invariant shared ParkerSlot`) and parking `blockOn` over `std::sync::park` + `std::atomic`.

It adapts four details where Tersus's borrow checker, proof model, and current type system differ from Rust:

1. **No `Pin` in `Future::poll` for v1**: `poll` takes `self: &mut Self` directly.
2. **`Context` owns its `Waker`** instead of holding `&Waker`, avoiding a `MirMoves` restriction on mutable reference-holders passed into bounded trait calls.
3. **Handle-preserving, inline `RawWakerVTable`**: keeps `RawWaker` `Copy` without `&'static` references and lets `impl Clone for Waker` prove `affirm return = self;` without `assume`.
4. **Associated-type `Future` (`type Output;`) and total `poll`**: matches Tersus's associated-type trait system (`ASSOC_TYPES_CONSTS.md`) and total execution model (no `panic!`).

Modules remain explicit imports initially (`import std::task::task { Poll, Context, Waker };`, `import std::future::future { Future };`). Because the native compiler discovers `lib/std/` submodules dynamically, adding these modules needs no compiler or manifest changes. Once `async` / `await` syntax lands, `Future`, `Poll`, and `Context` move into the default prelude and register as protocol roles in `lib/std/package.tersus` alongside `List`, `Box`, `Clone`, `Copy`, `Drop`, `Deref`, and `Eq`.

---

## Core types

### `std::task` (`lib/std/task/task.tersus`)

#### `Poll<T>`

```tersus
import std::core::ownership { Clone, Copy, Drop };
import std::eq::eq { Eq };

enum Poll<T> {
    Ready { value: T },
    Pending,
};

impl<T: Clone> Clone for Poll<T> { };
impl<T: Copy> Copy for Poll<T> { };
impl<T: Eq> Eq for Poll<T> { };

impl<T> Poll<T> {
    fn isReady(self: &Self) -> Bool [{ }] [{ affirm return = (self is Self::Ready); }] {
        return self is Self::Ready;
    };

    fn isPending(self: &Self) -> Bool [{ }] [{ affirm return = (self is Self::Pending); }] {
        return self is Self::Pending;
    };

    // Statically checked unwrap: callers prove `self is Poll::Ready`, so no panic exists.
    fn unwrap(self: Self) -> T
        [{ affirm self is Self::Ready; }]
        [{ affirm return = (self as Self::Ready).value; }]
    {
        return (self as Self::Ready).value;
    };
};

// Free function so closure arguments infer parameter types from the bound
// (matching `hashMapForEach` / `hashMapFold` in `LANGUAGE.md`).
fn pollMap<T, U, F: Fn(self, T) -> U>(p: Poll<T>, f: F) -> Poll<U> {
    return match p {
        Poll::Ready { value: v } => Poll::Ready { value: f(v) },
        Poll::Pending => Poll::Pending,
    };
};
```

#### `RawWakerVTable`, `RawWaker`, and `Waker`

A `Waker` is a type-erased, clonable, droppable handle that notifies an executor that a suspended task can make progress. Following Rust, `Waker` sits over a runtime-agnostic vtable of thin `fn` pointers and an untyped data word so runtimes can back wakers with atomic refcounts (`Arc`-style), task IDs, futex parkers, or zero-allocation no-ops without coupling `std::task` to any single executor or allocator.

```tersus
// Runtime-agnostic wakeup vtable over thin fn pointers and an untyped address word.
// `cloneFn` registers another handle (for example, increments a refcount) while
// preserving the same `data` address.
struct RawWakerVTable {
    cloneFn: fn(Addr<Byte>) -> Int,
    wakeFn: fn(Addr<Byte>) -> Int,
    wakeByRefFn: fn(Addr<Byte>) -> Int,
    dropFn: fn(Addr<Byte>) -> Int,
};
impl Clone for RawWakerVTable { };
impl Copy for RawWakerVTable { };

// Inline vtable (32 bytes, Copy) avoids needing `&'static` references.
struct RawWaker {
    data: Addr<Byte>,
    vtable: RawWakerVTable,
};
impl Clone for RawWaker { };
impl Copy for RawWaker { };

struct Waker {
    raw: RawWaker,
};

impl Waker {
    // Explicit trust boundary for custom runtimes (analogous to Rust's unsafe Waker::from_raw).
    // Once field visibility exists, `raw` becomes private so callers go through `fromRaw`.
    fn fromRaw(raw: RawWaker) -> Self {
        return Self { raw: raw };
    };

    // Zero-allocation, assumption-free waker usable in unit tests and immediate polling.
    fn noop() -> Self {
        return Self {
            raw: RawWaker {
                data: Addr::null(),
                vtable: RawWakerVTable {
                    cloneFn: noopWakerOp,
                    wakeFn: noopWakerOp,
                    wakeByRefFn: noopWakerOp,
                    dropFn: noopWakerOp,
                },
            },
        };
    };

    // Consumes the waker and notifies the task without also running `dropFn`.
    fn wake(self: Self) -> Int {
        Waker { raw: r } = self;   // dissolves self, suppressing Waker::drop
        f = r.vtable.wakeFn;
        return f(r.data);
    };

    // Notifies the task without consuming the waker.
    fn wakeByRef(self: &Self) -> Int {
        f = self.raw.vtable.wakeByRefFn;
        return f(self.raw.data);
    };
};

impl Clone for Waker {
    fn clone(self: &Self) -> Self [{ }] [{ affirm return = self; }] {
        f = self.raw.vtable.cloneFn;
        d = f(self.raw.data);
        return Self { raw: self.raw };
    };
};

impl Drop for Waker {
    fn drop(self: Self) -> Int {
        f = self.raw.vtable.dropFn;
        return f(self.raw.data);
    };
};

fn noopWakerOp(data: Addr<Byte>) -> Int { return 0; };
```

*(Void-like methods return `Int` (`0`), matching `Drop::drop`, `Addr::free`, and `std::sync`. If empty tuples `()` are adopted later, these signatures can switch to `-> ()`.)*

#### `Context`

```tersus
struct Context {
    waker: Waker,
};

impl Context {
    fn fromWaker(waker: Waker) -> Self { return Self { waker: waker }; };
    fn waker(self: &Self) -> &Waker from self { return &self.waker; };
    fn intoWaker(self: Self) -> Waker { return self.waker; };
};
```

### `std::future` (`lib/std/future/future.tersus`)

#### `Future`

```tersus
import std::task::task { Poll, Context, Waker };

@lang("future")
trait Future {
    type Output;
    fn poll(self: &mut Self, cx: &mut Context) -> Poll<Self::Output> [{ }] [{ }];
};
```

Omitting `writes(...)` on `trait Future` defaults to `writes(self, cx)`, letting future `Context` extensions mutate task-local state while allowing concrete `Future` impls to narrow their footprint to `writes(self)` (as `LANGUAGE.md` allows for trait impls).

#### Starter leaf futures and drivers

- **`Ready<T>`, `ReadySpec<T>`, and `ready(value)`**: invariant-free enum `Ready<T> { Value { value: T }, Done { spec: ReadySpec<T> } }` with `ReadySpec<T>` (`pub expected: T`) and `SpecPred<T>` (`holds(self, out) <=> out === self.expected`). First poll snapshots `ReadySpec<T>` via `snapshotReady(&*self)` and uses `mem::replace(self, Ready::Done { spec: sp })` to move `v` out with zero cloning and zero heap allocation (erased `spec` keeps `Ready::Done` zero-sized), returning `Poll::Ready { value: v }`; subsequent polls see `Ready::Done` and return `Poll::Pending` while preserving `Future::spec(*self)`. Because `ready(value)` snapshots `value` into `ReadySpec<T>` before moving it into `Ready::Value`, `T` must be non-linear and free of interior mutability (`RefCell`/`RawCell`/`&mut` are rejected fail-closed).
- **`Pending<T>` and `pending()`**: empty generic struct `struct Pending<T> { };` whose `poll` always returns `Poll::Pending`.
- **`PollFn<T, F>` and `pollFn(f)`**: wraps a stateful `F: Fn(&mut self, &mut Context) -> Poll<T>` closure as a `Future` with `type Output = T;`.
- **`pollOnce<F: Future>(f: &mut F, cx: &mut Context) -> Poll<F::Output>`**: single non-blocking poll step (terminating, usable from non-`~` callers and tests).
- **Combinator and stdlib future specifications (`YieldNowSpec`, `SleepSpec`, `ReadChunkSpec<R>`, `ReadAllSpec<R>`, `ReadExactSpec<R>`, `WriteAllSpec<W>`, `FlushSpec<W>`, `CopySpec<R, W>`, `Join2Spec<SA, SB>`, `Select2Spec<SA, SB>`, `TimeoutSpec<S>`)**: concrete `std::async::combinators`, `std::async::timer`, and `std::async::io` futures implement `Future::Spec` + bidirectional `SpecPred` (`SleepSpec`/`YieldNowSpec` prove `out = 0`; `ReadChunkSpec<R>`/`ReadAllSpec<R>` prove `size(buf) <= maxBytes`/`limit`; `ReadExactSpec<R>` proves `size(buf) = target`; `WriteAllSpec<W>` proves `Result::Err => total >= 1` (empty writes cannot fail); `FlushSpec<W>` completes `Future::spec(return) === Option::Some { value: FlushSpec<W> { } }`; `CopySpec<R, W>` proves `0 <= copied <= limit`). `Join2<FA, FB>`, `Select2<FA, FB>`, and `Timeout<F>` each store a single erased `ghost spec` field carrying their inner future `Option<Spec>`s and implement `Future::Spec` + bidirectional `SpecPred` via `optSpecHolds`, struct invariants, and borrowed ghost proof lemmas (`proveJoin2Holds`, `proveSelect2Holds`, `proveTimeoutHolds`) so postconditions compose cleanly across `blockOn(join2(...))`, `blockOn(select2(...))`, `blockOn(timeout(...))`, and `await` inside `async fn`.
- **Blocking & positioned buffered I/O specifications (`OwnedBlockingSpec<B, W, R>`, `BufferedIoSpec`)**: `OwnedBlockingFuture<B, W, R>` (`std::async::blocking`) implements `Future::Spec = OwnedBlockingSpec<B, W, R>` via an erased ghost anchor on `OwnedBlockingInv`, proving that every `Result::Err((returned, poolError))` returns the exact submitted owned `input: B` unchanged while preserving drop-outside-lock and wake-outside-lock cancellation guarantees. `BufferedIoFuture` (`std::async::fs`, returned by `readAtBuf`, `writeAtBuf`, and `async{Read,Write}AtBufOn{,Inline}`) implements `Future::Spec = BufferedIoSpec` via an erased ghost anchor on `BufferedIoInv`, proving checked transfer-count bounds (`0 <= n <= maxBytes` on read `Ok`, `0 <= n <= len` on write `Ok`), exact buffer length transitions (`size(buffer) = size(initial) + n` on read `Ok`, `size(buffer) = size(initial)` on read `Err`), allocation identity (`listAddr`, `origin(*listBlock(...))`, `listCap`) when spare capacity suffices (and `buffer === initial` on writes), and initialized-prefix preservation (`forall j in 0..size(initial): at(*listBlock(buffer), j) === at(*listBlock(initial), j)`) on both `Ok` and `Err`.

### `std::async::block` (`lib/std/async/block.tersus`)

- **`ParkerSlot`, `Parker`, and `blockOn<F: Future>(f: F) -> F::Output ~`**: real single-task executor backed by `std::sync::park` (`waitWord` / `wakeOne` over `LinuxFutex` or `PortableSpin`) and `std::atomic` (`AtomicInt` state word + refcount). `blockOn` allocates a small parker state, constructs a real parking `Waker`, polls `f`, and parks on the atomic word whenever `poll` returns `Poll::Pending` until a cloned `Waker` wakes it (including from another `Thread`), freeing the parker state once both `blockOn` and all cloned wakers have dropped. Kept in `std::async::block` (rather than `std::future`) so `std::prelude` does not transitively pull in `std::atomic`, `std::sync`, `std::sys`, `std::arc`, or `std::time`.

#### Owned input on a blocking pool

Use `std::async::blocking::spawnBlockingOwned(&ioThreadPool(), input, work)` when a scheduling failure must return owned input. Implement `OwnedBlockingWork<B, R>` for the type that owns the run-only resources. Its `runOwned(self, input)` consumes both. Keep resources that must be released before completion out of `R`.

`OwnedBlockingFuture<B, W, R>` returns `Ok(result)` once the worker claims and finishes the job, or `Err((input, poolError))` if the worker never claims it. A job discarded after acceptance reports `Shutdown`; a rejected job keeps the actual pool error. Dropping the future revokes a queued job or discards its eventual result if it is already running. It neither returns input nor interrupts a running worker.

Use `spawnBlockingOwnedOnFixed` for `FixedThreadPool` and `spawnBlockingOwnedInline` for `InlinePool`, or choose among these three concrete pools with `OwnedBlockingPool` and `spawnBlockingOwnedWith`. These pool paths release queue locks before invoking a dequeued job, executing a full-queue fallback, or disposing of a rejected job. The queue's final release has exclusive ownership of any jobs left in its ring. Other pool implementations cannot use the owned API: `ThreadPool` does not require this lock boundary. Ordinary `spawnBlocking` is unchanged.

---

## Design rationale: where Tersus diverges from Rust

### 1. No `Pin<&mut Self>` on `Future::poll` in v1

Rust requires `Pin<&mut Self>` on `Future::poll` for two reasons: `async fn` state machines may hold internal references pointing at other fields of the same state struct across `.await` points, and intrusive waiters (such as mutex queue nodes) may register `&self.node` into a linked list. Because Rust committed to bitwise moves everywhere and zero-allocation `no_std` futures, moving a polled future would dangle those pointers unless prevented by `Pin<P>` + `Unpin`.

In Tersus today, a Rust-style `Pin<P>` library wrapper hits four structural gaps:

- **No field privacy**: all struct fields are public, so `struct Pin<P> { pointer: P }` cannot prevent callers from reading `p.pointer` directly and bypassing pinning.
- **No auto-traits**: Tersus has no `Unpin` auto-trait (traits like `Copy` are opt-in per type), so requiring `T: Unpin` would force manual `impl Unpin` boilerplate on every ordinary struct and enum.
- **No arbitrary `self` receivers**: trait methods currently accept `self: Self`, `self: &Self`, or `self: &mut Self` only, so `fut.poll(&mut cx)` would not work with `self: Pin<&mut Self>`.
- **Held-`&mut` wrapper validation**: although `Deref::deref` / `DerefMut::derefMut` return `&Self::Target` / `&mut Self::Target`, native held-reference validation (`lib/mir/encode/`) is strictest on wrapper structs holding `&mut` leaves.

Meanwhile, Tersus has cleaner paths for borrows across `.await`:

- **External borrows** (for example `async fn sum(xs: &List<Int>) -> Int`) point outside the future frame and are **not** self-referential. Moving the future struct never moves `xs`, so Tersus's existing reference-bearing structs and `from` provenance handle them soundly without `Pin`.
- **Internal self-borrows** (borrowing a local created inside an `async fn` across an `.await`) can be lowered later by placing only the self-borrowed local in a `Box<T>` (whose heap `Addr<T>` stays stable when the `Box` handle moves), keeping every future movable.
- **Intrusive stack waiters** already have no `&local -> Addr<T>` conversion in Tersus (`POINTERS.md`); waiter nodes naturally live in a `Box` or slab (`Addr<Node>` + `Block<Node>`).

This matches `REFERENCES.md` ("without requiring Rust's ... pinning API") and `README.md` step 28. Because Tersus is alpha, if zero-allocation self-referential stack futures ever become a requirement, we can add `!Move` immovable types or compiler-enforced `Pin` later once field visibility and immutability exist.

### 2. `Context` owns `Waker` rather than borrowing `&Waker`

In Tersus, `MirMoves` enforces a conservative rule for reference-bearing structs passed via `&mut`: a call that may run a generic body, a trait-bound impl, or a function value is treated as potentially storing any reference its arguments lend or hold into every reference-holding struct reachable through an `&mut` parameter.

If `Context` held `waker: &Waker` and `Future::poll` took `cx: &mut Context`, then every generic combinator (`Map`, `Join`, `Select`) forwarding `cx` to a bounded `F::poll(&mut (*self).inner, cx)` would be rejected by `MirMoves` as potentially storing a reference into caller-owned `cx`.

Owning `waker: Waker` inside `Context` makes `Context` completely reference-free (`!mayHoldReference(Context)`):

- `cx: &mut Context` forwards cleanly through arbitrary bounded combinators.
- The executor still pays zero per-poll clone/drop: it constructs `Context::fromWaker(waker)` once per task or poll loop, reborrows `&mut cx` on each `poll`, and can reclaim the waker with `intoWaker()` if needed.
- `cx: &mut Context` retains Rust's extensibility for future mutable task-local state or cooperative poll budgets.

*(Alternative: if `Context { waker: &Waker }` is preferred, `Future::poll` can take `cx: &Context` read-only instead of `&mut Context`, which also avoids the `MirMoves` `&mut` holder check.)*

### 3. Handle-preserving `RawWakerVTable` and why not `Closure<fn() -> Int>`

- **Why `RawWakerVTable` over `Closure<fn() -> Int>`**: boxed `Closure` in Tersus is neither `Clone` nor `Copy` and always heap-allocates (`LANGUAGE.md`, Boxed closures). A `Waker` must be clonable so futures can store it in timers, channels, and reactors, and a noop waker should not allocate.
- **Why `cloneFn: fn(Addr<Byte>) -> Int` instead of `-> RawWaker`**: Tersus's `Clone` trait requires proving `affirm return = self;`. Real waker implementations (refcounted `Arc`-like task handles, task IDs, and noop wakers) keep the same `data` handle on clone and only bump a refcount or do nothing. Returning `Self { raw: self.raw }` after calling `cloneFn(self.raw.data)` proves `return = self` automatically without `assume` and avoids any type recursion between `RawWakerVTable` and `RawWaker`.
- **Why `Addr<Byte>` instead of `Addr<Opaque>`**: `Opaque` is documented in `POINTERS.md` as design-only and is not yet a concrete type. `Addr<Byte>` is Tersus's implemented untyped address word; `Waker` can switch to `Addr<Opaque>` if `Opaque` is added later.
- **Why `Waker { raw: r } = self;` in `wake`**: Tersus's dissolve statement consumes `self` into its fields without running `Waker::drop`, giving Rust's `ManuallyDrop` behavior natively so `wakeFn` is not followed by a duplicate `dropFn`.
- **Indirect-call cycles**: Tersus refuses potential recursion cycles through `fn` pointers (`LANGUAGE.md`, Function values). Because waker vtable callbacks only enqueue a task ID or signal a ready flag and never call back into `Future::poll`, they form no cycle.

### 4. Total `poll` (no `panic!`) and post-completion contracts

Rust's `Ready::poll` panics if polled after returning `Poll::Ready`. Tersus has no `panic!` construct, so `Ready<T>` transitions from `Ready::Value { value }` to `Ready::Done { spec }` (carrying its ghost `ReadySpec<T>` snapshot) via `mem::replace` and returns `Poll::Pending` on any subsequent poll — total, memory-safe, and requiring no extra proof burden on executors or combinators.

Once conditional output contracts (roadmap step 16: `affirm return is Poll::Ready => ...`) land, we can revisit adding a `fn isDone(self: &Self) -> Bool` method and contract on `Future` (or a stricter sub-trait) so re-polling a completed future is rejected at compile time.

### 5. Associated-type `Future`, termination (`~`), and linearity

- **Associated type `Output`**: `Future` declares `type Output;` (`ASSOC_TYPES_CONSTS.md`), so each future type has one output type `F::Output` without redundant type arguments on `pollOnce`, `blockOn`, `join2`, `select2`, or combinators; bounds constrain it with `F: Future<Output = T>` when needed.
- **Termination (`~`)**: `poll` itself is synchronous and terminating in normal futures (one non-blocking state step). An impl that may diverge declares `~`, and Tersus's generic copy pass propagates `~` automatically to callers. `blockOn` loops until `Poll::Ready` without a static step bound, so `blockOn` is `~`.
- **Linear values**: `Future` values are affine (dropped via `Drop` on cancellation). Linear locals cannot live inside a `Future` struct or across `.await` until step 28c defines a cancellation protocol for linear state.

---

## Compiler prerequisites and status

1. **Generic enums (`enum Name<T, ...>`)** — **Done** (PR #358). Also unlocked `Option<T>` and `Result<T, E>` in `std::core::types` + prelude (PR #369).
2. **Allow `impl Drop` on non-`Block` types** — **Done** (PR #378). Any non-`Copy`, non-`linear` struct or enum may implement `Drop`, with `Uninit<NonBlockDrop>` kept linear and `match self` inside `Drop::drop` peeking `self` without recursive drops.
3. **Generic `mem::replace(&mut T, T) -> T`** — **Done** (PR #376). Allows `Ready<T>::poll` and hand-written `Future` state machines to move owned values out of `&mut Self` during state transitions without cloning or heap indirection.
4. **Atomics and futex parking (`std::atomic`, `std::sync::park`, `std::sync::channel`)** — **Done** (`f1ae8e8d`, `b107761c`, `789f8482`). Enables a real parking `blockOn` driver and cross-thread wake tests right in the first `std::future` PR.

---

## Delivery sequence

1. **Generic enums** (PR #358) & **`Option`/`Result`** (PR #369) — **Merged**.
2. **Non-`Block` `Drop` impls** (PR #378) — **Merged**.
3. **Move-based `replace` and generic `mem::replace(&mut T, T) -> T`** (PR #376) — **Merged**.
4. **`std::task` and `std::future`** — **Implemented** (`lib/std/task/task.tersus`, `lib/std/future/future.tersus`, `tests/corpus/future.tests`): `Poll<T>` (with `unwrapOr` and `pollMap`), `RawWakerVTable` (with `tag`), `RawWaker`, sealed `Waker` (private `raw`, `fromRaw`, `intoRaw`, `willWake`, dissolve-on-`wake`), `Context` (private `waker`, `cloneWaker`, `wakeByRef`), `Future` (`type Output;`), `SpecPred`/`TrivialSpec`, `Ready<T>` (with ghost `ReadySpec<T>` + `mem::replace`), `Pending<T>`, `PollFn<T, F>`, and `pollOnce`.
5. **`std::async` concurrency stdlib** — **Implemented** (`lib/std/async/*.tersus`, `examples/async_verified_ledger.tersus`, modernized onto `Arc` + `Mutex` + `MutexCore<T>` / `RwCore<T>` / `OnceCell<T>` for arbitrary non-`Copy` `T` with zero `pageAlloc`):
   - `std::async::block` (reusable pooled `Parker` via `atomic_invariant shared ParkerSlot` backed by `Addr::alloc(2)` over `std::sync::park` + `std::atomic`, and parking `blockOn`), `std::async::waiter` (`WaitQueue` with zero-clone in-place `Option<WaiterEntry>` shifting, `&self` `WaitList`), and `std::async::combinators` (`yieldNow`, `join2`, `select2`, `Either`) — `tests/corpus/async_core.tests`.
   - `std::async::locks` (`Arc`-backed `AsyncMutex<T>`, writer-fair `@sharesInner` `AsyncRwLock<T>`, stored-permit/broadcast `AsyncNotify`, `OnceCell<T>` + `WaitList`-backed `@sharesInner` `AsyncOnceCell<T>` with reference-free futures, `Drop` guards, and cancellation baton-passing) — `tests/corpus/async_locks.tests`.
   - `std::async::channel` (`AsyncOneshot<T>` with linear `AsyncOneshotTx<T>` + `AsyncOneshotRx<T>: Future<Output = RecvResult<T>>`, bounded MPMC `AsyncChannel<T>` over `List<Option<T>>` ring) — `tests/corpus/async_channel.tests`.
   - `std::async::ordered` (`AsyncOrderedMutex<T>`, `AsyncOrderedRwLock<T>` with concrete linear futures `pollStep`/`takeGuard`/`cancel`/`wait` reusing `Held`/`LevelTag`) and `std::async::obligations` (`AsyncOblOneshot<T>` with terminating `send` over `MutexCore<OnceValue<T>>` + `MutexCore<Option<Waker>>` and `Future<Output = T>` `recv(&held, &debt)`, `AsyncOblNotify`, `AsyncOblCondVar` reusing `OblDebt`/`MustSend`/`MustSignal`) — `tests/corpus/async_proofs.tests`.
6. **Follow-ups (step 28b–e)**:
   - Protocol bindings (`Future`, `Poll`, `Context`) in `lib/std/package.tersus` and prelude wiring.
   - `async fn` / `.await` syntax and `MirCoroutine` MIR state-machine lowering (liveness across `.await`, boxing self-borrowed locals, cancellation drop semantics, proof framing across suspensions, and `~` termination rules).
   - [`std::async::reactor`](lib/std/async/reactor/reactor.tersus) provides a standalone Linux x86-64 `epoll` readiness driver with explicit shutdown. Its integration tests exercise the freestanding backend; the hosted pthread path is not covered. A default reactor and async socket APIs remain follow-up work.

---

## Decisions settled for v1

1. **No `Pin` in `Future::poll` (`fn poll(self: &mut Self, cx: &mut Context) -> Poll<Self::Output>`)**: box only self-borrowed locals later if needed; revisit immovable types only if zero-allocation self-referential stack futures become a requirement.
2. **`Waker::fromRaw` trust boundary**: ordinary function (runtime unsafe ops already surface in `tersus assumptions`); `Waker.raw` is private so callers go through `fromRaw`.
3. **Void return convention**: keep `-> Int` (`0`) on `wake` / `wakeByRef` / vtable callbacks for consistency with `Drop::drop` and `std::sync`.
4. **Post-completion polling**: total (`Done -> Poll::Pending`), since Tersus has no `panic!`.

---

## Step 28b: `async fn` and prefix `await` design

### 1. Surface syntax & precedence

- **Reserved keywords**: `async` (`KwAsync`) and `await` (`KwAwait`) in `lib/parser/lexer/lexer.tersus`.
- **Protocol & prelude bindings**: `Future`, `Poll`, and `Context` are registered as `@lang` items (`@lang("future")` on `std::future::Future`, `@lang("poll")` on `std::task::Poll`, `@lang("context")` on `std::task::Context`), and `Future` is re-exported through `lib/std/prelude/prelude.tersus` (matching Rust's prelude so common user names like `Context` and `Poll` never collide).
- **Prefix `await`**: unary prefix operator at the same precedence as `!`, `-`, `*`, `&` (looser than postfix `.field`/`.method()`/calls, tighter than binary operators):
  - `await fetch(id)` parses as `await (fetch(id))`.
  - `await a() + await b()` parses as `(await a()) + (await b())`.
  - Valid only inside an `async` body; requires the operand to satisfy `Future` and evaluates to `F::Output`.
- **Forms (phased)**:
  1. `async fn` (top-level functions, inherent `impl` methods, and generic `async fn<T, ...>`), with contracts, `writes(...)`, and optional `~`.
  2. `async { ... }` / `async move { ... }` blocks (phase 2, reusing closure capture analysis).
  - Trait support: every `async fn m(...) -> R` on a `trait Tr` desugars to a hidden compiler-managed associated type `type $m$Future: Future<Output = R>` (defaulting to `Tr::$default::m$Future<Self, ...>` when `Tr` provides an `async fn` default body, bound to `<S as Tr>::m$Future<...>` for explicit impls, and exported across body-free `AstInterface` module boundaries). Generic `async fn`s, `async fn` trait defaults, and sync generic callers (`fn run<T: Tr>(x: &T) -> Int ~ { return blockOn(x.m(...)); }` or helpers `<F: Future<Output = R>>`) lower directly in `F0` to polymorphic `generic <fn>$Future<...>` / `genericenum <fn>$State<...>` / `generic <fn>$Spec<...>` declarations and `BoundedDef`s (`ctor`, `<$Future as Future>::poll`, `Future for $Future::poll`), instantiated via `MirCopies` with zero `tersus-mir 4` wire-format changes and zero duplicate-symbol link collisions across modules. Cross-module `async fn` default inheritance, overrides, and private-helper calls work seamlessly across packages. Input (`requires`) contracts are enforced at call sites and preserved into `poll` across `.await` via contract-referenced `<fn>$Spec<...>` ghost snapshots (capturing only parameters referenced by `requires`/`ensures` or non-linear, interior-mutability-free concrete outer parameters forwarded into an awaited callee's `$Spec` (a forwarded `@sharedMutable` type such as an `atomic_invariant` handle, `RawCell`/`local_invariant`, `CellPerm`, or thread handle is never snapshotted), with post-monomorphization `check-spawns` rejecting any instantiated `$Spec` field that may hold a `linear` value, `Cell`/`Perm`/guard, `ThreadHandle`, or `&mut`) on concrete `async fn`s, generic `async fn`s, inherent generic `async fn`s, `async fn` trait defaults, and bounded/generic `async fn` trait impls. Output (`ensures`) contracts on concrete `async fn`s, generic `async fn`s, inherent generic `async fn`s, `async fn` trait defaults (including `Self::Item` projections), and bounded/generic `async fn` trait impls (including awaited polymorphic callees and cross-module callers) propagate generically through `std::future::SpecPred<Out>`, `Future::Spec` (default `TrivialSpec<Self::Output>`), polymorphic `ghost fn Future::spec(&self) -> Option<Self::Spec>` and `ghost fn SpecPred::holds(&self, out: Out) -> Bool`, `Future::poll`'s variant-guarded postcondition, and `blockOn`—with zero `Future`-specific compiler or validator axioms. Generic `<T: Tr>` callers propagate trait `async fn` postconditions both through `blockOn(t.m(...))` and across nested `await t.m(...)` (same-module and cross-module, for arbitrary return types including `Int`, `Bool`, `String`, `Option<T>` equality/identity `===`/`=`, `Self::Item`, and generic `U`, as well as compound `&&` and implication `=>` postconditions) via synthesized `TraitStub` `Forall` postconditions, `BoundCall` await-frame invariants, and general guard-directed `ValidatorFn::Symbol` e-matching in `lib/validation/saturation.tersus` (`return is Variant` via `ForallTemplate` / `stepRequireVariant` remains out of scope while `Option<T>` equality/identity `===`/`=` works). Out of v1: `async` closures, size-parameterized `async fn`, `forall`/`old(...)` inside `async fn` postconditions, and unboxed direct recursion in `async fn`.

### 2. Return type & module boundary

- Every `async fn foo<...>(params...) -> T` synthesizes a sealed nominal struct `foo$Future<...>` (private `state` field) and an `impl<...> Future for foo$Future<...>` with `type Output = T;`.
- `foo` lowers to `fn foo<...>(params...) -> foo$Future<...>` (lazy: calling `foo` stores arguments in `Start` and runs no body code until first `poll`).
- Cross-module interfaces export `foo$Future` as a sealed type (public name, private fields) plus `impl Future for foo$Future` (`type Output = T;`), avoiding any `impl Trait` prerequisite.
- External borrowed parameters (`xs: &List<Int>`) automatically infer `-> foo$Future from xs` via Tersus's existing reference-holding structs and `from` provenance.

### 3. Pipeline placement: purely valid existing `tersus-mir 4`

- No `async`/`await` constructs are added to the `tersus-mir 4` wire format or any `lib/mir/` pass.
- `lib/elaborate/lower.tersus` lowers `await` to an internal-only `Term::Await { future, dest, next }` on the in-memory `LFn` CFG (`lib/elaborate/lowerstate.tersus`).
- `lib/elaborate/lowercoroutine.tersus` runs on each `async` `LFn` before `lowerout.tersus`, computing live locals across each `Term::Await` and rewriting the function into ordinary `TDecl`s (`foo$State` enum + sealed `foo$Future` struct) and ordinary `LFn`s (`foo` constructor + `<foo$Future as Future>::poll`).
- `lowerout.tersus` emits standard `tersus-mir 4`. `MirMono`, `MirEncode`, `MirOwnership`, `MirErase`, and `MirEmit` remain unchanged; `lib/validation/` has zero `Future`-specific axioms (only general guard-directed `ValidatorFn::Symbol` e-matching in `lib/validation/saturation.tersus`); `MirCopies` normalizes associated-type projections (`$m$Future`) during polymorphic monomorphization and `MirMoves` recognizes polymorphic `$m$Future` projections as borrow-carrying handles, keeping the coroutine pass and async trait desugaring outside the TCB.

### 4. State-machine layout, polling, and Tersus rules

- **Minimal live-set variants**: each `Await_k` variant holds only locals live across suspension point `k` plus the active inner future `fut_k`. Cancellation drops the enum structurally with zero synthetic drop flags.
- **Outer borrowed params & in-place polling**: external `&T` params live as immutable fields on `foo$Future` (keeping `foo$State` free of parameter borrows), and active inner futures are polled in place via `&mut` projection into `(*self).state`, avoiding per-poll moves on `Poll::Pending` and supporting inner futures that hold `&T`.
- **Self-borrows across `await`**: rejected in v1 with a diagnostic; follow-up boxes self-borrowed locals into `Box<T>` inside the frame (still zero `Pin`).
- **Owned `Drop` locals across `await`**: coroutine lowering (`lib/elaborate/lowercoroutine.tersus`) tracks 3-state ownership (`Empty`, `Owned`, `MaybeOwned`, plus fail-closed `Partial`) for owned `Drop`-bearing locals and temporaries across `await` points and loop headers (straight-line code, branches, `while`, `for`, `while let`, and `let ... else`). Definitely-owned `Drop` locals are saved directly in `$State::AwaitK`/`LoopI`; conditionally initialized or moved (`MaybeOwned`) locals are lowered to mutually exclusive `Option<T>` slots on `Empty`/`Owned -> MaybeOwned` edges with LIFO drop ordering preserved at `scopeend`, overwrites, and `return`. `$State` variants declare fields in reverse creation-order RPO (`p_n..p_1` in `Start`, active inner `fut` first followed by saved locals in descending RPO order in `AwaitK`), so dropping a suspended `<fn>$Future` runs the compiler-generated structural `drop.<fn>$State` helper and drops every live `Drop` value exactly once in LIFO order on cancellation with zero double-drops on `Ready` and zero premature drops on `Pending`.
- **Temporary borrows ending before `await`**: when evaluating an awaited expression `await expr` whose `Future` type is provably reference-free (`!typeMayCarryRefForAwaitL`, fail-closed on type parameters, references, closures, `Block<&T>`, `Addr<&T>`, and unknown types), coroutine lowering (`coroEndAwaitTempBorrows`) emits a `scopeend` right before suspension for any reference-holding `Drop` temporaries (such as `Ref<'_, T>`, `RefMut<'_, T>`, or custom borrow-guard structs) created inside `expr` and dead at resumption. Already-moved `Drop` arguments (such as `self.src.share()` / `self.dst.share()` passed into an owned-future constructor) and pure `&`/`&mut` field borrows end before suspension without needing wrapper methods, while non-reference `Drop` temporaries keep their enclosing scope's LIFO drop order (never silently dropped early). `MirMoves` (`checkScopeEndLiveBorrows`) additionally rejects any runtime heap/`Drop` local leaving a `scopeend` while borrowed by a still-live runtime local.
- **Linear values & cyclic recursion across `await`**: rejected in v1 because ordinary `Future` values are affine (cancellable by `Drop`) and inline coroutine frames must be finite-sized. Concrete `async fn`s check both directly during `F0` coroutine lowering, and `pass check-spawns` (`lib/mir/moves/moves.tersus`) enforces the concrete post-`MirCopies` `$State` / `$Future` check after monomorphization (using merged cross-module `linear` trailer metadata) so instantiated generic `async fn`s holding a `linear` value across `.await` (`generic_async<LinearType>`) and mutual/generic cyclic async recursion are rejected cleanly. Linear values created and consumed between `await` points work normally; `linear async fn` / cancellation protocols remain a purely additive follow-up (step 28c).
- **Contracts & proof facts**: input contracts check at call sites and attach to `foo$Future`'s `invariant` (both concrete and polymorphic `<fn>$Future<...>`), using a contract-referenced `ghost struct foo$Spec<...>` that captures only parameters mentioned in `requires`/`ensures` (plus non-linear concrete outer parameters forwarded into an awaited callee's `$Spec`); unmentioned linear or interior-mutable parameters (such as `tag: T` instantiated with `Tok` or `Cell<Int>`, or any `@sharedMutable` type) are never captured in `$Spec`, while any concrete `$Spec` field that may hold a linear or interior-mutable value is rejected post-monomorphization by `pass check-spawns`. Output contracts on concrete and polymorphic `async fn`s (generic `async fn`s, inherent generic `async fn`s, `async fn` trait defaults, and bounded/generic `async fn` trait impls) become `poll`'s conditional postcondition `(return is Poll::Ready) => SpecPred::holds((*self).spec, (return as Poll::Ready).value) = true` (erased before codegen by `MirErase`), with the `Some` variant taken from the named type the `@lang("future")` trait's `spec` returns (a `spec` returning anything else is refused when a contract needs it); per-state `invariant` clauses preserve active facts across `await` points (including awaited polymorphic callees and non-`$Future` `Future::spec(return)` constructors such as `ready`, `yieldNow`, `join2`, `select2`, `sleep`, `sleepUntil`, `timeout`, `readChunkAsync`, `readAllAsync`, `readExactAsync`, `writeAllAsync`, `writeStrAsync`, `flushAsync`, and `copyAsync`, both same-module and cross-module, with nested combinator arg substitution and scoped `resB -> polB` unification preserving `Result`-returning VGI bounds) for `lib/validation/`. The elaborator tags each `foo$Spec` with DefTable metadata (`$coroSpec`, naming `foo$Future`, and `$coroSpecPred`, the full `SpecPred<Out>` spec): coroutine lowering resolves `holds` by the exact `<foo$Spec as SpecPred<Out>>::holds` key, and `check-spawns` recognizes spec types by `$coroSpec` rather than by name, so a user type named `Spec` or `Future` is an ordinary type.
- **Termination**: acyclic / `shrinks`-bounded non-`~` `async fn` lowers to a terminating `poll`; `async fn ... ~` lowers to a `~` `poll` (`traitCheckWrapper` + `divergingCopies`).

### 5. Phased delivery

1. **PR 1**: Register `Future`/`Poll`/`Context` protocols + default prelude exports, reserve `async`/`await` keywords in the lexer, and record this design in `ASYNC.md`.
2. **PR 2**: Parser, AST, elaborator, and `lib/elaborate/lowercoroutine.tersus` for `async fn` + prefix `await`, `tests/corpus/async_await.tests`, and `examples/async_await.tersus`.
3. **PR 3**: `async { ... }` / `async move { ... }` blocks and stdlib async combinators (`join`, `select`, async `Oneshot`).
4. **Follow-ups**: Automatic `Box<T>` promotion for self-borrows across `await`, richer symbolic state invariants, and `linear async fn`.

## Async Timers (`std::async::timer`)

`std::async::timer` provides non-blocking `Sleep` and `Timeout<F>` futures backed by a single lazily-started futex timer daemon thread (torn down cleanly before leak checking at process exit in `std::sys::exit`):

- `sleep(dur: Duration) -> Sleep` and `sleepUntil(deadline: Instant) -> Sleep`: affine `Future<Output = Int>` with `type Spec = SleepSpec` (`SpecPred<Int>`, proving `out = 0`), `Drop` cancellation, `deadline()`, `isElapsed()`, and `reset(newDeadline)`. Zero-duration sleeps resolve immediately without spawning the timer daemon.
- `timeout<F: Future>(dur: Duration, fut: F) -> Timeout<F>` and `timeoutAt<F: Future>(deadline: Instant, fut: F) -> Timeout<F>`: `Future<Output = Result<F::Output, Elapsed>>` with `type Spec = TimeoutSpec<F::Spec>` (`SpecPred<Result<F::Output, Elapsed>>`, propagating `F::Spec` on `Result::Ok` and allowing `Result::Err(Elapsed)`) that polls `fut` first (so an already-ready future succeeds even with `Duration::zero()`), drops `fut` promptly on `Elapsed`, and cancels `Sleep` on `Ok`.
