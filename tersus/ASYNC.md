# Async and await foundations (design)

> **Draft (design in progress).** This is the design for the foundational types of step 28 of the roadmap in `README.md` (preparing for `async` / `await`). It builds on `POINTERS.md` (step 25), `DROPS.md` (step 26), linear types (step 27), `REFERENCES.md` (stages 1 to 5), and closures. Nothing here is built yet; open design decisions are recorded at the end.

## The idea

Tersus's MIR already represents every function as a graph of basic blocks ending in terminators (`Call`, `SwitchBool`, `Goto`, `Return`), which maps directly onto stackless state-machine coroutines (`MirCoroutine`, step 28b). Before introducing `async fn` / `.await` syntax or coroutine lowering, the standard library needs a runtime-agnostic set of foundational types that both hand-written futures and future compiler-generated state machines implement.

This design borrows heavily from Rust's `core::task` and `core::future` stack:

- **`std::task`** (`lib/std/task/task.tersus`): `Poll<T>`, `RawWakerVTable`, `RawWaker`, `Waker`, `Context`.
- **`std::future`** (`lib/std/future/future.tersus`): the `Future<T>` trait, leaf futures (`Ready<T>`, `Pending<T>`, `PollFn<T, F>`), and minimal drivers (`pollOnce`, `blockOn`).

It adapts four details where Tersus's borrow checker, proof model, and current type system differ from Rust:

1. **No `Pin` in `Future::poll` for v1**: `poll` takes `self: &mut Self` directly.
2. **`Context` owns its `Waker`** instead of holding `&Waker`, avoiding a `MirMoves` restriction on mutable reference-holders passed into bounded trait calls.
3. **Handle-preserving, inline `RawWakerVTable`**: keeps `RawWaker` `Copy` without `&'static` references and lets `impl Clone for Waker` prove `affirm return = self;` without `assume`.
4. **Type-parameterized `Future<T>` and total `poll`**: matches Tersus's existing trait system (no associated types) and total execution model (no `panic!`).

Modules remain explicit imports initially (`import std::task { Poll, Context, Waker };`, `import std::future { Future };`). Once `async` / `await` syntax lands, `Future`, `Poll`, and `Context` move into the default prelude and register as protocol roles in `lib/std/package.tersus` alongside `List`, `Box`, `Clone`, `Copy`, `Drop`, `Deref`, and `Eq`.

---

## Core types

### `std::task` (`lib/std/task/task.tersus`)

#### `Poll<T>`

```tersus
import std::core::ownership { Clone, Copy, Drop };
import std::eq { Eq };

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

    fn map<U, F: FnOnce(T) -> U>(self: Self, f: F) -> Poll<U> {
        return match self {
            Self::Ready { value: v } => Poll<U>::Ready { value: f(v) },
            Self::Pending => Poll<U>::Pending,
        };
    };
};
```

#### `RawWakerVTable`, `RawWaker`, and `Waker`

A `Waker` is a type-erased, clonable, droppable handle that notifies an executor that a suspended task can make progress. Following Rust, `Waker` sits over a runtime-agnostic vtable of thin `fn` pointers and an untyped data word so runtimes can back wakers with atomic refcounts (`Arc`-style), task IDs, or zero-allocation no-ops without coupling `std::task` to any single executor or allocator.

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
    fn fromRaw(raw: RawWaker) -> Self {
        return Self { raw: raw };
    };

    // Zero-allocation, assumption-free waker usable in both `eval` and native tests.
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

*(Void-like methods return `Int` (`0`), matching `Drop::drop` and `Addr::free`. If empty tuples `()` land first, these signatures can switch to `-> ()`.)*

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

#### `Future<T>`

```tersus
import std::task { Poll, Context, Waker };

trait Future<T> {
    fn poll(self: &mut Self, cx: &mut Context) -> Poll<T> [{ }] [{ }];
};
```

Omitting `writes(...)` on `trait Future<T>` defaults to `writes(self, cx)`, letting future `Context` extensions mutate task-local state while allowing concrete `Future` impls to narrow their footprint to `writes(self)` (as `LANGUAGE.md` allows for trait impls).

#### Starter leaf futures and drivers

- **`Ready<T>` and `ready(value)`**: wraps `enum ReadyState<T> { Value { value: T }, Done }`. First poll transitions `*self` to `Done` and returns `Poll::Ready { value: v }`; subsequent polls return `Poll::Pending`.
- **`Pending<T>` and `pending()`**: empty generic struct `struct Pending<T> { };` whose `poll` always returns `Poll::Pending`.
- **`PollFn<T, F>` and `pollFn(f)`**: wraps a stateful `F: FnMut(&mut Context) -> Poll<T>` closure as a `Future<T>`.
- **`pollOnce<T, F: Future<T>>(f: &mut F, cx: &mut Context) -> Poll<T>`**: single non-blocking poll step (terminating, usable from non-`~` callers and tests).
- **`blockOn<T, F: Future<T>>(f: F) -> T ~`**: minimal spin-polling driver using `Waker::noop()` for immediate and cooperative futures. Real executors supply their own `Waker` backed by `futex` / `epoll` or a ready queue.

---

## Design rationale: where Tersus diverges from Rust

### 1. No `Pin<&mut Self>` on `Future::poll` in v1

Rust requires `Pin<&mut Self>` on `Future::poll` for two reasons: `async fn` state machines may hold internal references pointing at other fields of the same state struct across `.await` points, and intrusive waiters (such as mutex queue nodes) may register `&self.node` into a linked list. Because Rust committed to bitwise moves everywhere and zero-allocation `no_std` futures, moving a polled future would dangle those pointers unless prevented by `Pin<P>` + `Unpin`.

In Tersus today, a Rust-style `Pin<P>` library wrapper hits four structural gaps:

- **No field privacy**: all struct fields are public, so `struct Pin<P> { pointer: P }` cannot prevent callers from reading `p.pointer` directly and bypassing pinning.
- **No auto-traits**: Tersus has no `Unpin` auto-trait (traits like `Copy` are opt-in per type), so requiring `T: Unpin` would force manual `impl Unpin` boilerplate on every ordinary struct and enum.
- **No arbitrary `self` receivers**: trait methods currently accept `self: Self`, `self: &Self`, or `self: &mut Self` only, so `fut.poll(&mut cx)` would not work with `self: Pin<&mut Self>`.
- **Value-returning `Deref<T>`**: Tersus's `Deref<T>::deref(self: &Self) -> T` returns by value rather than `&T` / `&mut T`, and native held-reference validation (`lib/mir/encode/`) is strictest on structs holding `&mut` leaves.

Meanwhile, Tersus has cleaner paths for borrows across `.await`:

- **External borrows** (for example `async fn sum(xs: &List<Int>) -> Int`) point outside the future frame and are **not** self-referential. Moving the future struct never moves `xs`, so Tersus's existing reference-bearing structs and `from` provenance handle them soundly without `Pin`.
- **Internal self-borrows** (borrowing a local created inside an `async fn` across an `.await`) can be lowered later by placing only the self-borrowed local in a `Box<T>` (whose heap `Addr<T>` stays stable when the `Box` handle moves), keeping every future movable.
- **Intrusive stack waiters** already have no `&local -> Addr<T>` conversion in Tersus (`POINTERS.md`); waiter nodes naturally live in a `Box` or slab (`Addr<Node>` + `Block<Node>`).

This matches `REFERENCES.md` ("without requiring Rust's ... pinning API") and `README.md` step 28. Because Tersus is alpha, if zero-allocation self-referential stack futures ever become a requirement, we can add `!Move` immovable types or compiler-enforced `Pin` later once field visibility and immutability exist.

### 2. `Context` owns `Waker` rather than borrowing `&Waker`

In Tersus, `MirMoves` enforces a conservative rule for reference-bearing structs passed via `&mut`: a call that may run a generic body, a trait-bound impl, or a function value is treated as potentially storing any reference its arguments lend or hold into every reference-holding struct reachable through an `&mut` parameter (`TestBorrow.hs`, "nor through a generic call").

If `Context` held `waker: &Waker` and `Future::poll` took `cx: &mut Context`, then every generic combinator (`Map`, `Join`, `Select`) forwarding `cx` to a bounded `F::poll(&mut (*self).inner, cx)` would be rejected by `MirMoves` as potentially storing a reference into caller-owned `cx`.

Owning `waker: Waker` inside `Context` makes `Context` completely reference-free (`!mayHoldReference(Context)`):

- `cx: &mut Context` forwards cleanly through arbitrary bounded combinators.
- The executor still pays zero per-poll clone/drop: it constructs `Context::fromWaker(waker)` once per task or poll loop, reborrows `&mut cx` on each `poll`, and can reclaim the waker with `intoWaker()` if needed.
- `cx: &mut Context` retains Rust's extensibility for future mutable task-local state or cooperative poll budgets.

*(Alternative: if `Context { waker: &Waker }` is preferred, `Future::poll` can take `cx: &Context` read-only instead of `&mut Context`, which also avoids the `MirMoves` `&mut` holder check.)*

### 3. Handle-preserving `RawWakerVTable` and why not `Closure<fn() -> Int>`

- **Why `RawWakerVTable` over `Closure<fn() -> Int>`**: boxed `Closure` in Tersus is neither `Clone` nor `Copy` and always heap-allocates (`LANGUAGE.md`, Boxed closures). A `Waker` must be clonable so futures can store it in timers, channels, and reactors, and a noop waker should not allocate.
- **Why `cloneFn: fn(Addr<Byte>) -> Int` instead of `-> RawWaker`**: Tersus's `Clone` trait requires proving `affirm return = self;`. Real waker implementations (refcounted `Arc`-like task handles, task IDs, and noop wakers) keep the same `data` handle on clone and only bump a refcount or do nothing. Returning `Self { raw: self.raw }` after calling `cloneFn(self.raw.data)` proves `return = self` automatically without `assume` and avoids any type recursion between `RawWakerVTable` and `RawWaker`.
- **Why `Addr<Byte>` instead of `Addr<Opaque>`**: `Opaque` is documented in `POINTERS.md` as design-only and is not yet a concrete type in `Types.hs` or `lib/elaborate/`. `Addr<Byte>` is Tersus's implemented untyped address word; `Waker` can switch to `Addr<Opaque>` if `Opaque` is added later.
- **Why `Waker { raw: r } = self;` in `wake`**: Tersus's dissolve statement consumes `self` into its fields without running `Waker::drop`, giving Rust's `ManuallyDrop` behavior natively so `wakeFn` is not followed by a duplicate `dropFn`.
- **Indirect-call cycles**: Tersus refuses potential recursion cycles through `fn` pointers (`LANGUAGE.md`, Function values). Because waker vtable callbacks only enqueue a task ID or signal a ready flag and never call back into `Future::poll`, they form no cycle.

### 4. Total `poll` (no `panic!`) and post-completion contracts

Rust's `Ready::poll` panics if polled after returning `Poll::Ready`. Tersus has no `panic!` construct, so `Ready<T>` transitions to `ReadyState::Done` and returns `Poll::Pending` on any subsequent poll — total, memory-safe, and requiring no extra proof burden on executors or combinators.

Once conditional output contracts (roadmap step 16: `affirm return is Poll::Ready => ...`) land, we can revisit adding a `fn isDone(self: &Self) -> Bool` method and contract (`[{ affirm !self.isDone(); }]`, `[{ affirm return is Poll::Ready => (*self).isDone(); }]`) on `Future<T>` (or a stricter sub-trait) so re-polling a completed future is rejected at compile time.

### 5. Type-parameterized `Future<T>`, termination (`~`), and linearity

- **Type parameter instead of associated type**: Tersus traits have type parameters (`Sequence<E>`, `Deref<T>`) and no associated types yet (roadmap step 22). Because Tersus already forbids implementing the same trait twice for one type (`LANGUAGE.md`, Traits And Impls), each future type still has at most one output type `T`.
- **Termination (`~`)**: `poll` itself is synchronous and terminating in normal futures (one non-blocking state step). An impl that may diverge declares `~`, and Tersus's generic copy pass propagates `~` automatically to callers. `blockOn` loops until `Poll::Ready` without a static step bound, so `blockOn` is `~`.
- **Linear values**: `Future<T>` values are affine (dropped via `Drop` on cancellation). Linear locals cannot live inside a `Future` struct or across `.await` until step 28c defines a cancellation protocol for linear state.

---

## Compiler prerequisites

Two small compiler changes are needed before `std::task` and `std::future` can compile:

1. **Generic enums (`enum Name<T, ...>`)**
   - `AstStatement::EnumDef` (`lib/data/ast/`, `lib/parser/syntax/`, `lib/elaborate/`, `src/Syntax.hs`, `lib/mir/mono/`) currently supports only non-generic enums (`LANGUAGE.md`, Structs with types).
   - Add type parameters to `EnumDef`, generic enum `impl<T>` blocks, and derived `Clone` / `Copy` / `Eq` for generic enums, mirroring `StructDef`.
   - *Why not approximate `Poll<T>` with `struct Poll<T> { ready: Bool, value: Uninit<T> }`?* An `Uninit<T>` of an owning type is linear, cannot implement `Drop`, cannot be stored in `List` / `Box`, and breaks `match` ergonomics. Generic enums are also needed for `Option<T>`, `Result<T, E>`, and compiler-generated async state machines.

2. **Allow `impl Drop` on types without a `Block<T>` permission**
   - `lib/elaborate/traits.tersus` currently refuses `impl Drop` for any struct that holds no `Block<T>` permission, directing non-`Block` handles to `linear struct`.
   - `Waker` cannot be `linear`: futures, `List<Waker>`, `HashMap`, and `Option<Waker>` must store and cancel wakers, and `linear` types cannot go into collections or type parameters. Yet `Waker` owns a type-erased handle (`Addr<Byte>` + `dropFn`), not a typed `Block<T>`.
   - Lift the `holds no permission (Block<T>)` gate while preserving all other `Drop` rules (non-`Copy`, no marker `impl Clone for T { };`, affine move tracking, drop flags, and checked bodied `Clone`). This also unlocks custom cancellation drops for future state machines in step 28c.

---

## Delivery sequence

1. **PR 1 — Generic enums**: parser, AST codec, elaborator, monomorphization, derived `Clone`/`Copy`/`Eq`, and frontend/parser/emitter seed updates as required.
2. **PR 2 — Non-`Block` `Drop` impls**: lift the `Block<T>` gate in `lib/elaborate/traits.tersus`, add move/ownership/native `Checked`-allocator tests, and update `DROPS.md` / `LANGUAGE.md` / frontend seed.
3. **PR 3 — `std::task` and `std::future`**: add `lib/std/task/task.tersus` and `lib/std/future/future.tersus`, wire them into `package.yaml` / `PreludeSource` / `LibPackage`, and add tests (`TestFuture`) covering:
   - `Poll<T>` construction, `match`, `isReady`/`isPending`, checked `unwrap`, `map`, `Clone`/`Copy`/`Eq`;
   - `Waker::noop` and a custom `RawWaker` tracking clone/wake/wakeByRef/drop counts (including verifying `wake` dissolves `self` and does not also invoke `dropFn`);
   - `Context` creation, `waker()`, `intoWaker()`, and forwarding `&mut Context` through a generic `Map<F, G>` combinator;
   - `Ready`, `Pending`, `PollFn`, a hand-written multi-step state-machine `Future<T>`, and `blockOn` agreeing between `eval` and native (`Checked` allocator).
4. **Follow-ups (out of scope for this milestone)**:
   - Protocol bindings (`Future`, `Poll`, `Context`) in `lib/std/package.tersus` and prelude wiring.
   - `async fn` / `.await` syntax and `MirCoroutine` MIR state-machine lowering (step 28b–e).
   - Freestanding Linux reactor primitives (`epoll`, `futex`, atomics) in `std::sys`.

---

## Open decisions

1. **`Pin` vs. no-`Pin` in `Future::poll`**: Confirm whether `fn poll(self: &mut Self, cx: &mut Context) -> Poll<T>` (no `Pin` in v1; box self-borrowed locals later if needed) is the desired direction, or whether zero-allocation self-referential stack futures via Rust-style `Pin` + field privacy + `Unpin` should be built from day one.
2. **`Waker::fromRaw` trust visibility**: Confirm whether `Waker::fromRaw` should remain an ordinary function (relying on the runtime's `Block::assume` / `intrinsic::rawStoreInt` appearing in `tersus assumptions`), or whether constructing a custom `RawWaker` should carry an explicit `assume`-visible marker.
3. **Void return convention**: Keep `-> Int` (`0`) on `wake` / `wakeByRef` / vtable callbacks for consistency with `Drop::drop` and `Addr::free`, or wait for / adopt `()` empty tuples first.
4. **Post-completion polling**: Keep total `Done -> Poll::Pending` in v1, or block `Future<T>` on conditional output contracts (step 16) to make re-polling after `Ready` a compile-time proof error.
