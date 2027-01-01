# Tersus native ABI: adversarial review of Phase 2, revision 1

**Verdict: revise before implementation.** Keep checked static imports, optional source-free templates, hosted Linux x86-64 ELF first, and no general witness-table generic ABI. The plan needs to specify which evidence survives specialization and which changes an existing executable can accept. Versioned records are useful; parsing a record is not a proof of compatibility.

[Reviewed plan](phase2_full_abi_and_dynamic_linking-plan.md), SHA-256 `754e088104cad55c3fecefc2af10ebbfbc51eda29656522f3e810d7f14d0fc69`. Line numbers below refer to that revision. Source paths are relative to `tersus/` in D3 `8f8949767a16` (same tree as `4dc8872021f0`, based on merged MT-462); the explicitly marked D4b.2 references are from `1c1c046af582`, not master. Three independent reviews covered D1/D5, D2–D4, and D6–D7. No Phase 2 implementation exists to test. Only the two source controls below were executed for this review.

## What reproduced

1. **The generic body matters after substitution.** I ran `check` on three versions of the `ghost.tests:1630` fixture with the D3 compiler. With `ghost struct Snap<T> { pub v: T }; fn badCell<T>(x: T) -> T { ghost s = Snap<T> { v: x }; return x; };`, `badCell(7)` passed. `badCell(RefCell::new(7))` failed: `cannot move runtime resource x into erased ghost code` and `x was moved and cannot be used again`. Removing just the ghost snapshot made the same `RefCell<Int>` call pass. A proof-erased template without equivalent evidence loses the distinction. This was a source control, not a test of a template importer.
2. **A dynamic type test depends on address identity.** I ran `llvm` and `run` on `tests/corpus/trait_objects.tests:2752–2779` (cross-module `DynRef`/`DynBox`, `is` and `as`). The program printed `27`. LLVM contained two `private constant` tables for `Square` and three `icmp eq ptr` comparisons against those tables. The current compiler unifies them within one unit. Separate objects that each emit their own private copy would not preserve that identity. I did not run a split-object or shared-library version.

## Blocking findings

### 1. D5: specialization cannot be call-site-only (lines 37, 89–93)

The first control directly contradicts the proposed erasure order. There is a separate proof issue: `lib/mir/encode/program.tersus:303–334` deliberately rechecks some covered copies when concrete calls expose narrowed preconditions. `lib/mir/moves/moves.tersus:1093–1152` separately handles bounded copies, unbounded instantiations, spawn and coroutine checks. A successful generic proof does not discharge all of those checks.

**Change:** Keep a canonical typed template with the ownership, ghost, contract, provenance and binding information needed by the existing passes. Distinguish obligations proved universally from obligations deferred to each specialization. After resolving substitutions, implementations and generated calls, run the same applicable move, effect, termination, conversion, proof and verification checks as source imports before erasure. Initially recheck by default; optimize only where coverage is demonstrated. Refuse unsupported templates explicitly.

**Gate:** Delete provider source and internal MIR. Run the three controls above, bounded `CellWrap` (`ghost.tests:1645`), narrowed forwarding (`patterns.tests:1653`), and the terminating/diverging iterator pair (`iteration.tests:248–342`). Require the same result or specific refusal, cold and warm, including under `check` alone.

### 2. D1: version support is not proof compatibility (lines 39–43, 56–58)

Two compilers may parse precisely the same `define` clause while interpreting it before vs. after a mutation. A validator fix can also invalidate old verdicts without a format change. Phase 1 deliberately binds the active encoder and validator (`compiler/proofbatch/proofbatch.tersus:107–123`; D4b.2 `compiler/nativeabi/store.tersus:1701–1722` checks compiler, validator, verdict namespace, runtime and clang). Making exact matching opt-in without an alternative loses that guarantee. A manifest digest identifies bytes, not the policy under which the producer was trusted.

**Change:** Use the header as an early refusal, then verify actual features used, producer provenance, proof-policy compatibility, package coherence, target and runtime separately. Keep exact generation by default until tested compatibility rules explicitly permit a pair. Never silently upgrade a Phase 1 receipt. Unknown proof policy and missing required capabilities fail closed, including when only binary code remains.

**Gate:** A readable artifact from an incompatible encoder is refused even on a warm cache. Reuse `tests/corpus/borrow.tests:1939–1955` (8 is justified, 104 is not). Test a missing feature declaration, a valid same-generation control, a rebuild-required legacy artifact and, before relaxing the pin, an allowed different-generation producer.

### 3. D3: model the actual call boundary and check the composed graph (lines 71–74)

A thin pointer is not a boxed closure. The latter is currently one owning pointer, not a three-word value; the allocated header holds invoke, drop, reserved clone and padding before the payload. Consuming calls use a trampoline and the caller frees the block. See `lib/mir/emit/{operations.tersus:800–822,functions.tersus:252–281,types.tersus:208–211,helpers.tersus:96–113}`. Use `Closure`, `ClosureMut`, `ClosureOnce`, `SendClosureOnce` and both plain and contracted function types. `~` is not a blanket escape: thin pointers reject divergent conversions, while `ClosureOnce` has its own divergence rules (`LANGUAGE.md:276–344`, `tests/corpus/closure_once.tests:113–140`).

**Change:** Reuse the machine convention, or specify and test adapters. Bind the invoke/drop convention, payload alignment, ownership, contract conversion and capture checks. Compose indirect-call targets, private thunks, generated clone/drop edges and imported summaries into the existing termination check, not one assertion per library (`lib/mir/encode/checks.tersus:2369–2466`, `program.tersus:1062–1067`). Missing evidence means refusal.

**Gate:** A provider's `apply` calls a consumer callback that calls `apply` again through a private thunk. Reject the same cycle as source, accept an acyclic control, and preserve the distinct consuming-closure rule. Return a `ClosureOnce` capturing `I128` and a counted drop; exercise invoke and uncalled destruction separately. Check unused invalid function conversions too.

### 4. D4: opaque future storage hides ownership and thread properties (lines 79–84)

A future can hold an `Rc` or a borrow only in a suspended state, invisible in its output and byte layout. The body-free state stub is not the final state (`lib/elaborate/asyncfn.tersus:1456–1458`). Transfer and cancellation checks inspect structural facts (`lib/mir/moves/moves.tersus:480–517,754–784`). An opaque byte buffer cannot stand in for those facts.

**Change:** Derive checked facts from the final lowered states, covering captured loans and origins, regions, Send/Sync, NoRef, interior mutability, linear obligations and destruction. Use the same predicates at import; unknown cannot imply safe. Keep storage size, alignment, initialization, poll, move, drop and deallocation conventions distinct. Start with one concrete representation; a boxed representation is a separate capability, not an automatic consequence of hosted linking.

**Gate:** Compare a future live across suspension with an `Rc` to an integer-only control, and test a borrowed future whose input cannot outlive it. Match source outcomes for thread transfer and `NoRef`. Cancel before polling and at each pending state; check drop counts and order (`async_await.tests:917`).

### 5. D3/D5/D7: existing `dyn` values are not covered (lines 7–18, 68–93, 103)

Deferring general VWT/PWT generic dictionaries does not defer deciding what existing `DynRef`, `DynRefMut` and `DynBox` mean across objects. The second control shows why identical table contents are insufficient. `lib/mir/emit/values.tersus:661–681` deduplicates per unit, `operations.tersus:755–770` compares addresses, and `lib/mir/encode/checks.tersus:900–1002` ties logical tags to table targets. A second private copy can disagree with a proved `is T`.

**Change:** Give each canonical type/trait/table role one identity across the final linkage graph and bind runtime casts to the same identity as proofs. Preserve upcasts, witness state, loans and owned destructor dispatch. Until that is supported, reject these crossings, including nested cases, and remove the claim of full static coverage.

**Gate:** Move the `Square` factory into a separate `.o`, then `.so`; retain `27` with the consumer performing the casts. Add a different payload, a mutable reborrow and an upcast, and require one owned drop.

### 6. D6: one runtime requires a link-mode and lifecycle change (lines 102–105, 112–114)

Hosted mode currently follows `programHasExternFn`, not a Tersus shared import (`lib/mir/emit/assembly.tersus:803`). Emission can define its own `[2048 x i64]` state (`:165–170`). Existing links add runtime support in multiple paths (`compiler/bootstrap/materialize.tersus:685–695,745–756,869–887`); the hosted shim supplies TLS and initialization/teardown (`compiler/bootstrap/abi.tersus:25–38`). PIC alone changes none of that.

**Change:** Select hosted mode from the resolved dependencies before emission in both `build` and `run`. Require one runtime state and one lifecycle owner across the executable, provider DSOs and consumer specializations. Cover TLS, allocator, checked mode, threads, pool metadata and teardown in runtime compatibility. Keep libraries resident for the process lifetime initially.

**Gate:** A pure Tersus executable with no C declarations loads two libraries. One allocates or starts the pool, the other uses it, the executable releases and shuts down. Verify one state, one startup and one teardown on cached and fresh paths. Reject incompatible runtime generations and mixed freestanding/shared requests.

### 7. D7: exact artifacts and drop-in replacement need separate rules (lines 43, 110–116)

A concrete body edit changes the binary digest. Pinned selection will still name the old artifact; a stable library name does not by itself check the replacement. The system loader does not implement Tersus compatibility checks based on a custom ELF note. A consumer-specialized generic also remains compiled into the old executable.

**Change:** Ship exact, immutable artifact selection first. Separately define compatibility for an authorized replacement against the imports the executable actually uses, the dependency graph, proof assumptions, runtime and relevant embedded specializations. Specify who checks the selected libraries before any provider/user code runs; restrict initialization accordingly. A note is metadata, not enforcement. Initially reject changes to consumed templates until the consumer rebuilds. No live unloading or hot swap is required.

**Gate:** Keep the old executable and remove provider source. A compatible concrete replacement must visibly change the result without rebuilding the consumer. A changed contract with identical machine signature, changed transitive dependency generation or incompatible runtime must refuse before user code. A changed embedded template requires a consumer rebuild; show the new result only then.

## Scope and sequencing fixes

- **D2 before D5 (lines 63–66).** Compile explicit, provider-known allocator kinds first. `System` contributes no handle, non-System kinds do (`lib/mir/mono/functions.tersus:1582–1615`). Bind the ordered kinds and region-to-handle mapping; distinguish two live instances of the same kind. Never default a missing imported handle to `System`. Test `(System, Checked)`, the reverse order and two shadowed allocators (`allocators.tests:953`). A consumer-only allocator kind requires a template; move that case to D5.
- **D5 private dependencies and cache keys (lines 89–93).** `impl_headers.tests:7044–7092` uses private `const fn f()` inside the public `where const T::WIDTH = f()`. Record the normalized requirement and its dependency, not a public symbol for `f`. Include private template dependencies and generated support when needed; refuse unrepresentable calls. Key specialization on the selected body and dependency closure, substitutions, resolved impls, target and toolchain. Changing `f()` from 3 to 4 must flip the accepted type on a warm build; two consumers of one specialization must compose consistently.
- **Portability (lines 10, 35–37, 56, 123–125).** The overview requires `data_layout_digest` but D1 omits it, and `pointer_bits` and `pointer_bytes` disagree. Specify one canonical target, CPU-feature floor, object format, runtime/host mode and layout authority. Include observable nested offsets, enum tags and support conventions. Portable encoding need not imply portable proofs: `lib/data/codec/codec.tersus:323–328` fixes `ISize`/`USize` at 64 bits today. Make any width-dependent premises explicit. Test equal-size layouts with different field offsets, and reject unsupported targets before codegen.
- **Certification (lines 49, 127–132).** The seven items are workstreams, not single diffs. Split importer/writer from activation, generic specialization from reuse, shared runtime from loader integration, and pinned linking from replacement. Require parity for `check`, `assumptions`, `build` and `run` where applicable, fresh processes, no source or internal-MIR fallback, and exact refusal reasons. Measure specialization cost and size instead of promising zero overhead. Keep IR budgets and freestanding defaults unchanged.

**First implementation milestone:** a versioned reader that retains Phase 1 trust checks, then one source-free generic whose outcome depends on the actual type. Require both `Snap<Int>` and `Snap<RefCell<Int>>` to match source before freezing template v1. This exercises the hardest information-preservation requirement before encoding the rest of the language.
