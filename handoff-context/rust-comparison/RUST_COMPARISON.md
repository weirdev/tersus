# Tersus vs. Rust: Post-In-Flight Gap Analysis

**Snapshot:** 2027-01-01 UTC  
**Baseline `master` HEAD:** `e88b9a2eeb94c244a289ebdaa3e56a18b91c4b53`  
**Scope:** Assumes all currently in-flight workstreams published under `handoff/*` on `weirdev/tersus` have landed, and analyzes the exact remaining gaps relative to production Rust.

---

## 1. Assumed Baseline (Landed on `master` + In-Flight `handoff/*`)

### Landed on `master` through `e88b9a2e`
- **Dynamic dispatch (Phases 1–7):** `DynRef<'a, trait I>`, `DynRefMut<'a, trait I>`, `DynBox<trait I>`, supertrait upcasting via `From`/`Into`, and proof-gated concrete `is`/`as` downcasting.
- **Pattern matching:** `while let`, `let ... else`, scalar/`Str`/`String` literals, named `const` items and endpoints, `..`/`..=` ranges, nested `|` or-patterns, pure `if` match guards, `Array`/`Slice`/`List` sequence patterns, and `@` bindings.
- **Verified numeric & ownership model:** 12-type integer matrix with compile-time overflow proofs across all integers including `I64` (zero `@tersus_overflow`), NaN-free `F32`/`F64` + `RawF32`/`RawF64`, `?Drop` generic linearity (`<T: ?Drop>`), full linear async (`LinearPoll`, `LinearFuture`, `blockOnLinear`, linear coroutines with LIFO `Drop` across `await`), named lifetimes + lending GATs + proof-gated lifetime rebinding, and `Option<Box<Self>>` recursive types.
- **Iteration & collections:** `FiniteIterator`, `LendingFiniteIterator`, `IndexedIterator`, `IntoIterator`, `Iterable`, first-class `a..b` `Range`, `HashMap::entry` (`MapEntry`), zero-`Clone` `HashMap`/`HashSet::remove`, `Option`/`Result::{asRef,asMut}`, `Sequence::getMut`, `Ref<'a, T>`/`RefMut<'a, T>`, `Slice<'a, Byte>` I/O, and `Future::Spec` combinators.
- **Proofs, ABI & tooling:** Scoped proof blocks (`affirm ... by { ... }`), `pred` composition, pure ghost lemma calls, `tersus proof explain` budget-crowding attribution, Native ABI static library `ET_REL` objects (`lib-build`), inline `test`/`proof test`/`reject test` declarations, Markdown doctests, `tersus fmt`, DWARF `LineTablesOnly` + LLVM remarks, `std::testing`, `std::property` (seeded shrinking), block-coverage instrumentation, and mutation testing.

### Assumed Landed from In-Flight `handoff/*` Branches
- **Checked metaprogramming & conditional compilation** (`handoff/context/metaprogramming`, `handoff/mt/MT-584-car-mp-d1a-d1b`): build-choice conditional compilation, typed field reflection, closed compile-time functions, generated checked methods/impls/proof steps, module generation from files, and a verified serialization library with explicit round-trip laws.
- **Networking & Linux `epoll` reactor** (`handoff/context/networking-stdlib`, `handoff/mt/MT-590-std-net-blocking`): blocking IPv4/IPv6 TCP + UDP, standalone Linux `epoll` readiness driver (`std::async::reactor`), plus planned async TCP, duplex TCP, and async UDP adapters.
- **Type layout optimization** (`handoff/context/type-layout`, `handoff/mt/MT-542`, `MT-555`, `MT-556`, `MT-557`, `MT-593`): `@repr(C)`, alignment-based field reordering, narrow `i8`/`i16`/`i32` enum tags, and general non-null pointer / struct-invariant niche optimization (`Option<&T>`, `Option<Box<T>>`, `Option<Handle>` = 8 bytes via `@$nonNullField`).
- **Linear stdlib containers & mathematical proof collections** (`handoff/context/linear-containers`, `handoff/context/left-right-port`): typed conditional custom `Drop` (`List<Thread<Int>>` + `List::finish`) and mathematical collections for synchronization proofs.
- **Type-system completions:** higher-ranked trait bounds (`for<'a>`, `handoff/context/hrtb-trait-bounds`), static generics (fixed-size inherent/trait impls, generic functions as thin `fn` pointers, cross-package RPIT `impl Trait` in `handoff/context/trait-feature-gaps`), ordering traits (`PartialEq`/`Eq`/`ExactEq`/`PartialOrd`/`Ord` in `handoff/context/ordering-and-soundness`), trait contract refinement (`fn override` + constructive `D: I` in `handoff/context/dynamic-types`), `for x in iter` (`handoff/mt/MT-451-phase6c-for-in`), `Send`/`Sync` Phase 2c (`handoff/context/send-sync`), and `USize` migration (`handoff/context/numeric-types`).

Once these land, Tersus has near-complete parity with Rust's core type, ownership, lifetime, trait, pattern, layout, and memory model, and surpasses Rust on formal verification, linear async, `?Drop` containers, proof-gated lifetime rebinding, invariant-driven niches, region allocators, and variadic packs.

---

## 2. Remaining Gaps vs. Rust

### 2.1 Control Flow, Error Ergonomics & Syntax
- **`?` (`Try` / `FromResidual`) error propagation:** `let ... else` is statement-level; it cannot chain inside subexpressions (`read(open(path)?)?`) and does not apply automatic `From<E1> for E2` error conversion. `?` lowers cleanly to an early `return`, where `MirMoves` already enforces consumption of live `linear`/`?Drop` bindings; the design work is a `Try` trait whose postcondition preserves payload/error facts across `From`.
- **`loop`, value-yielding `break expr`, and labeled loops/blocks (`'a: loop`, `'a: { break 'a val; }`):** `break;` and `continue;` are currently unlabeled statements targeting only the innermost loop. Labeled `break 'outer val` avoids state flags in nested loops and lets search loops initialize `linear`/`?Drop` or non-`Default` locals without `Option` scaffolding.
- **Open & inclusive range expressions:** Only half-open `a..b` exists in expression position. `..b` (`RangeTo`), `a..` (`RangeFrom`), `..` (`RangeFull`), and expression-position `a..=b` (`RangeInclusive`) are still rejected.
- **Local mutability & syntactic friction:** Every `let` local is mutable by default (no `let` vs `let mut` guard); functions require explicit `return`; block constructs require trailing `;` (`if { };`, `fn { };`, `struct { };`); no block comments (`/* ... */`) or structured doc comments (`///` / `//!`).

### 2.2 Second-Order Type-System, Trait, Layout & Dynamic-Dispatch Gaps
- **Thread-safe & async dynamic dispatch:** `DynRef`, `DynRefMut`, and `DynBox` (`lib/std/dyn/dyn.tersus`) are hardcoded `@notSend`. There are no marker-trait sums (`DynBox<I + Send>`, `DynRef<I + Sync>`, `Arc<DynBox<I + Send + Sync>>`), blocking sending trait objects across channels or sharing them in thread pools. Still deferred: **by-value `self` methods** on `DynBox`, **generic methods** on dyn traits, **`async` dynamic dispatch** (for pluggable async I/O, middleware, and executors), and runtime **`Any`/`TypeId`** keys (concrete `is`/`as` downcasting covers static known types, not heterogeneous `TypeMap`s).
- **Operator overloading, `Deref` coercion & auto-deref method lookup:** Still no **`Index`/`IndexMut`** (`v[i]`, `&mut v[i]`, `v[a..b]`), no **arithmetic operator traits** (`Add`/`Sub`/`Mul`/`Div`/`Neg`), and no **`Default`** trait (`mem::take`, `unwrapOrDefault`). Passing `&String` where `Str` is expected or calling `T` methods on `Box<T>`, `Arc<T>`, `Ref<T>`, or `MutexGuard<T>` still requires explicit `.asStr()` or `(*g).method()`.
- **Top-level `type` aliases, `static` globals, `!`, default generic params & `union`:**
  - `type` is associated-type-only (no module-level `type Result<T> = CoreResult<T, MyError>;`).
  - No `static` global items supporting interior mutability (`AtomicU64`, `LazyLock<Config>`); `intrinsic::staticRef` forbids interior mutability, and `runtimeState` slots are internal to `std::sys`.
  - No **`!`** (never/bottom type): `std::process::exit` returns `Int` instead of `!`, and uninhabited `Result<T, !>` elimination is absent.
  - No **default generic type parameters** (`struct HashMap<K, V, S = RandomState>`), no **non-integer const generics** (`Bool`/enum const params), and no **`union`** (needed for C FFI unions like `epoll_data_t`/`sockaddr_storage` and manual bit-packing).
- **Formatting & Unicode text model:** `Format` is a single `{}`-only trait — no `Display` vs `Debug` split, no format specifiers (`{:x}`, `{:08b}`, `{:.3}`, `{:?}`), and no compile-time format-string validation (though the metaprogramming engine opens a path to checked formatting). No **`char`** Unicode scalar type (`U+0000..=U+D7FF, U+E000..=U+10FFFF`) and no **UTF-8 validity invariant** on `String`/`Str`.
- **Layout edge cases beyond Steps 1–10:**
  - No **nested or integer-range enum niches**: `Option<Bool>`, `Option<Ordering>`, and `Option<Option<Box<T>>>` do not fold niches yet — only 2-variant enums with a non-null pointer/`@$nonNullField` leaf.
  - No **`#[repr(packed)]`, `#[repr(align(N))]`, `#[repr(transparent)]`**, or **explicit enum discriminants** (`enum Errno { EPERM = 1 }`).
  - No **custom dynamically sized types (DSTs)** for single-allocation flexible-array structs (`struct Packet { hdr: Header, body: [U8] }`).

### 2.3 Metaprogramming Trade-Off (Deliberate Divergence)
- Tersus's 8-phase metaprogramming design builds **typed, verifiable compile-time reflection and code generation** (closer to Zig `comptime` + C++26 reflection + verified proofs) rather than Rust's **untyped token-stream macros** (`macro_rules!`, proc macros).
- Arbitrary surface-syntax DSLs (`vec![1, 2, 3]`, `matches!(x, Pat)`, inline custom-grammar macros) remain absent by design. This preserves compile-time typing and verification, at the cost of not supporting arbitrary token-rewriting libraries.

### 2.4 Async Runtime & Networking Beyond the 4-Phase Plan
- **Multi-task work-stealing async executor:** `Runtime::spawn(fut) -> JoinHandle<T>` (depends on `Send` `DynBox<Future>` or type-erased `Send` task frames), task-local storage, structured cancellation (`JoinSet` / cancellation tokens), **`AsyncIterator`/`Stream`**, and variadic N-way `join`/`select` over `..F: Future`.
- **Networking primitives:** **DNS resolution** (Phase 1 is numeric addresses only), **Unix domain sockets** (`UnixListener`/`UnixStream`), **TLS**, and **`io_uring` / `kqueue`** reactor backends.

### 2.5 Standard Library Depth
- **Core collections:** **`BTreeMap<K, V>` & `BTreeSet<T>`** (unblocked by `Ord`), **`VecDeque<T>`** (O(1) ring buffer), and **`BinaryHeap<T>`** (priority queue).
- **HashDoS resistance & entropy:** `HashMap` uses deterministic non-keyed `hashCombine`; no `Hasher`/`BuildHasher` split, no `SipHash`, and no OS CSPRNG wrapper (`getrandom(2)`).
- **Freestanding floating-point math (`libm`):** `F32`/`F64` have `+ - * / %` only — no `sqrt`, `sin`/`cos`/`tan`/`atan2`, `exp`/`ln`/`log2`/`pow`, `floor`/`ceil`/`round`, or `fma` (and freestanding binaries link zero `libm`).
- **OS stdlib:** wall-clock **`SystemTime`** (`CLOCK_REALTIME` / Unix epoch; `std::time` has monotonic `Instant` only), **`Path`/`PathBuf`**, **POSIX signal handling** (`SIGINT`/`SIGTERM`), and TTY/`termios`.

### 2.6 Portability, Hardware Primitives & Foreign C ABI
- **Single freestanding target (Linux x86-64 only):** `std::sys::linux` and `entry_fast.ll` hardcode Linux x86-64 syscalls and `_start`. No **ARM64/aarch64** (Apple Silicon, Graviton, mobile), **macOS**, **Windows**, **WASM/WASI**, bare-metal embedded (`riscv64`/`thumb`), or `--target <triple>` cross-compilation. *(Metaprogramming Phase 2's build-choice conditional compilation removes the source-gating blocker.)*
- **Inline assembly (`asm!`) & portable SIMD (`std::simd`):** Neither exists yet.
- **Foreign C ABI interop:** `@repr(C)` and Tersus-to-Tersus `lib-build` (`ET_REL`) are in place, but calling into/out of C still lacks System V AMD64 / AAPCS64 by-value struct/union register classification on `extern fn`, C variadics (`...`), `extern "C" fn` callback pointers, and producing `.so`/`.dylib`/`.a` libraries consumable by C/Python/Rust hosts.

### 2.7 Package Management, Visibility & IDE/Debugging Tooling
- **No Cargo equivalent:** Packages are wired manually via `--package-root name=dir`. No manifest (`tersus.toml`), SemVer dependency resolver, lockfile, git/registry fetching, workspaces, or custom build scripts.
- **Fine-grained visibility:** No **`pub(package)`** (`pub(crate)`), **`pub(super)`**, or **`pub(in path)`**; internal helpers shared across sibling modules must be globally `pub`.
- **Full DWARF variable & type debug info (`FullDebug`):** `lib/mir/emit/debug.tersus` emits `LineTablesOnly` (sufficient for `perf` flamegraphs and stack traces), not `!DILocalVariable` / `!DICompositeType` / `llvm.dbg.value` for interactive variable inspection in `gdb`/`lldb`.
- **No LSP (`rust-analyzer` equivalent):** No editor go-to-definition, hover types/contracts, completion, or refactorings. Wiring `tersus proof explain/suggest/probe` into an LSP is a major DX multiplier unique to Tersus.
- **No Linter (`clippy`), HTML API Doc Generator (`rustdoc`), Benchmark Harness (`cargo bench`), or Multi-Span Diagnostics:** `tersus fmt` and Markdown doctests closed two major tooling gaps; still missing are general lints, generated API docs, micro-benchmarking, and Rust-style multi-span source-annotated diagnostics (snippets, underlines, borrow-origin arrows, error codes, quick fixes).

---

## 3. Parity Summary

| Dimension | Post-In-Flight Parity | Key Remaining Walls |
|---|---|---|
| **Core types, lifetimes, traits** | **~96%** *(exceeds Rust on proofs, linear async, `?Drop` containers, invariant niches, variadics)* | `DynBox<I + Send>`/`async dyn`, `Deref` coercion + auto-deref, `static`, top-level `type`, `!`, default generic params, `union`, `char`+UTF-8, `Index`/`Add`/`Default`, nested enum niches, `repr(align/packed/transparent)`, `Format` specifiers |
| **Control flow & syntax** | **~90%** | `?` (`Try`), `loop`/`break expr`/labels, `..n`/`n..`/`a..=b` range exprs, `let` vs `let mut`, block/doc comments |
| **Metaprogramming & `#[cfg]`** | **~80%** *(typed checked reflection/codegen + verified serde; no untyped token macros by design)* | Arbitrary syntax/token-stream DSLs (`vec!`, `matches!`) |
| **Networking & async runtime** | **~70%** *(blocking + async TCP/UDP + `epoll`)* | Work-stealing `spawn` executor, `AsyncIterator`/`Stream`, DNS, Unix sockets, TLS, `io_uring`/`kqueue` |
| **Stdlib depth** | **~72%** *(ahead on `std::property`, verified containers)* | `BTreeMap`/`BTreeSet`/`VecDeque`/`BinaryHeap`, HashDoS-safe hashing + `getrandom`, freestanding `libm`, `SystemTime`, `Path`, signals |
| **Portability & low-level** | **~30%** *(now has `@repr(C)` + `#[cfg]` foundation)* | Linux x86-64 only (no ARM64/macOS/Windows/WASM/`--target`), no `asm!`/SIMD, C struct/variadic FFI & `.so`/`.a` output |
| **Tooling & ecosystem** | **~65%** *(inline tests, doctests, `tersus fmt`, DWARF line tables, coverage, mutation, `tersus proof`)* | No Cargo (manifest/SemVer/lockfile), no `pub(package)`, no `FullDebug` DWARF variables, no LSP, no `clippy`/`rustdoc`/`bench`, single-line diagnostics |

---

## 4. Highest-Leverage Next Priorities

1. **Async & networked services:** `Send`/`Sync` on `DynBox`/`DynRef` + `async` dyn → work-stealing `spawn` executor, `Stream`, DNS, Unix sockets.
2. **Everyday ergonomics & stdlib:** `?` (`Try`), `loop`/`break expr`/labels, `Deref` coercion + auto-deref methods, `static` items, top-level `type` aliases, `Default`, `BTreeMap`/`VecDeque`/`BinaryHeap`, `char`+UTF-8, keyed hashing + `getrandom`, freestanding `libm`.
3. **Multi-target & low-level systems:** ARM64/macOS target (using Metaprogramming Phase 2's conditional compilation), full C struct/variadic FFI + `.so`/`.a` output, SIMD/`asm!`.
4. **Adoption & IDE tooling:** `pub(package)`, package manifest/lockfile, `FullDebug` DWARF variables, multi-span diagnostics, and an LSP backed by `tersus proof`.
