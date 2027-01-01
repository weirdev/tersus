# Tersus native ABI: adversarial review of Phase 2, revision 2

December 29, 2026 · [Reviewed plan](./phase2_full_abi_and_dynamic_linking-plan.md) · [First review](./phase2-adversarial-review-1.md)

**Start the source-language inventory and regression tests. Hold enforcement of the new ghost rule, the external format freeze, proof-cache reuse and dynamic replacement.** The central decision still holds: validate the generic body against what its signature guarantees. A `Snapshot` trait would not solve the unresolved questions about who owns a value, which proof was used or which library supplies a call.

Four independent reviewers checked the same revision (`7c4e060e8999ac1e3046865f44cdaa51298aa2666df321c69a9e7afd51775cf5`). Their reviews were static. I ran the source controls below on the D3 candidate at `8f8949767a16`, compiler seed `c17c4f07cbd6…`. Source paths are relative to `tersus/` at that checkout. These are not Phase 2 test results. The remaining cases are proposed acceptance tests, not claims that an unimplemented importer fails today.

## What the source compiler actually did

| Control | Observed result | What it establishes |
|---|---|---|
| A printing `Clone` called by `ghost y = x.clone()` in runtime code | `C42` | A ghost destination does not erase an observable runtime call. |
| Same printing implementation, via `ghost fn cloneThrough<T: Clone>` | `42`, no `C` | The erased function does not execute the implementation. Runtime clone elimination and ghost-call admission are separate rules. |
| A custom `Clone` printing `C` and `Drop` printing `D`, direct `Snap<T> { v: x.clone() }` vs. `c = x.clone(); ghost s = View { v: &c };` | Both `CDD42` | This case already preserves one clone and two drops. It does not establish that all `Clone` types can move into erased storage. |
| `ghost s = View { v: &xs }; xs.push(3);` followed by `affirm size(*s.v) = 3` vs. a ghost `viewLen(&s)` call | Assertion passed, output `3`; call variant rejected the earlier push because `s` kept the loan live | A proof mention and a call argument have different effects on loan liveness. A view is not a historical snapshot. |
| Generic `async fn idPoly<T>(x: T) -> T` with `affirm return === x` on non-`Copy` `Opaque` | `77` | The compiler supports this today. A mechanical ban on all generated non-`Copy` ghost captures would risk a source regression. |
| `Select<List<Int>>` vs. `Select<Int>` on the same `W<Int>` | `100` and `7`; existing sum `107`; order-sensitive result `100007` | The sum cannot detect swapped implementations. Check each call separately or use a noncommutative comparison. |
| Proposed `Snap<T> { v: Sequence::atSpec(&xs, 0) }` using a non-`Clone` element | Rejected: `a ghost value cannot be stored in a runtime field` | This particular proposed shortcut does **not** reproduce. Keep the valid logical accessor, and test other operations separately. |

## 1. Define what ghost code owns before changing the checker

**Blocks enforcement in 2.1; affects 2.3 and 2.6.** Plan lines 21–74, 125–129.

The current plan separately lists borrowing, historical snapshots and clones. It still needs a rule for the lifetime of an owned runtime result used only by a proof. `Clone` promises value identity. It does not say who drops the result, whether the call performs IO or whether it owns permissions. `Waker` has both clone and drop callbacks (`lib/std/task/task.tersus:160–173`).

Specify three cases:

1. A proof term records a logical value. A `define`, an `old` value, a contract projection or compiler-generated entry fact cannot yield a second runtime owner or duplicate a linear permission. Define explicitly what projections of mutable cells record; logical identity need not freeze their contents.
2. A borrowed view preserves provenance and follows the actual use rules. Specify the difference between proof mentions and operations that keep loans live, including passing, returning and capturing. Test reads after update, assignment and move. `lib/mir/analysis/liveness.tersus:53–59` distinguishes these paths today.
3. An explicit clone in runtime code produces a runtime-owned result. Keep its owner alive through required uses and run its destructor exactly once, unless the compiler proves the whole operation unobservable. An explicit runtime local plus ghost borrow gives a reference semantics for local uses. Do not let that borrow escape. If a first-class ghost result would outlive the owner, require a separately justified representation or reject it at definition time. `Copy` does not override erasure or linearity rules.

Inside an erased `ghost fn`, do not treat a generic `Clone` bound as proof of purity. Specify whether an effectful bound implementation is refused or which purely logical interpretation is permitted. Prefer a checked effect requirement, with deferred implementation-conformance evidence if necessary. Keep pure and effectful controls. Apply rules to construction, projection, passing, returning, duplicating and capturing existing ghost values, not just `Snap` initializers. Preserve `Sequence::atSpec` for non-`Clone` elements (`lib/std/ops/ops.tersus:44–65`). Include `dupSnap<T>` and its linear-resource negatives from `tests/corpus/ghost.tests:1703–1744`.

### Generated async specifications are a prerequisite, not a later detail

`lib/elaborate/lowercoroutine.tersus:2221–2239` currently builds both a ghost `$Spec` and runtime `Start` using the same input operands. The spec can live across polls, so a temporary borrow of a moved constructor parameter cannot replace it. Define `$Spec` as a compiler-owned logical entry capture with no ownership extraction. Preserve the existing checks for mentioned versus unmentioned interior-mutable and linear inputs until a universal replacement exists. No public marker trait is needed.

**Gate:** preserve the `77` control, the non-`Copy` case in `async_postconditions.tests:67`, and the negative cases in `async_generics_traits.tests:2226–2314`. Compare zero and multiple suspensions and cancellation. Count clones and drops. Require the same accepted inputs, refusal stages and contract facts across source and template builds, except explicitly documented source changes.

## 2. State exactly what an imported proof covers

**Blocks freezing 2.2–2.3 and enabling proof reuse in 2.9.** Plan lines 68, 84–106, 153–166.

`compiler/nativeabi/obligations.tersus:454–462,499–507` can use an origin/base name as coverage evidence. That is too coarse for external reuse. `lib/mir/encode/program.tersus:303–334` already rechecks covered copies when substitution exposes additional variant requirements. A proof of a different specialization is not proof of this call.

- Extend the existing ledger, not a second proof system. Generate expected obligations from the instantiated program **before filtering**. For each, record whether an exact provider proof discharges it, a specialization must check it, or final composition must check it. Link it to the normalized proposition, definition and binding slots, relevant substitutions and selected implementation, support role, assumptions and proof policy. Process-local ordinals and matching names are not enough.
- Preserve the separate identities of a validation instance, emitted specialization and each resolved use. Regions may be erased for proof while allocator kinds affect codegen (`lib/mir/copies/keys.tersus:227–249`, `lib/mir/mono/mono.tersus:263–281`). Validate their correspondence rather than equating their internal keys.
- Discover private dependencies after substitution until no required item remains. A work limit must produce an explicit refusal when work remains. The bounded discovery loops in `lib/mir/validationmono/mono.tersus:1288–1325` and `lib/mir/mono/mono.tersus:1099–1149` are not themselves evidence of completeness.
- Classify each dependency as proof-only, externally linked support or implementation embedded in the consumer. The last includes inlined private bodies and inherited defaults. The same edit may require only relinking in one case and code regeneration in another.
- Separate the `assumptions` report, which also inventories unused declarations, from what each proof relied on. Bind the actual proposition, declaring context and trust provenance. Verify required features, policy and target premises over the consumed graph **before** accepting a cache hit. Today selected imports bypass those caches (`compiler/validate.tersus:1177–1189`). Keep that behavior until the new checks exist.

**Gates:** warm an integer instance, then present a narrowed variant missing its residual check. Swap two witnesses for the same function, swap same-signature dispatch bindings without changing the target set, or change only an inherited assumption without changing its location/count. Require the intended failure, not merely a file-digest mismatch. Test a dependency chain beyond the current discovery limit, an unsupported feature in a private dependency, and a compatible sibling proof that should remain reusable. Change a private helper from `+2` to `+3` in both linked and embedded forms and verify different rebuild decisions.

## 3. Preserve evidence before erasure and after lowering

**Blocks enabling affected capabilities in 2.4–2.6.** Plan lines 110–129.

| Gap | Required change | Discriminating gate |
|---|---|---|
| Two `Checked` allocators have one kind but different live owners. | Preserve per-occurrence region origins before normalization. Map each operation to its source, clone destination or drop handle. No nearest-same-kind or null fallback on imported calls. Keep live handles out of reusable specialization keys. | Reverse field and region order, partially move a value and cancel a future in the inner region. Check each allocator's counts separately. Swap bindings while preserving machine shape. |
| A closure can be discarded without being invoked. | Record typed installation and use of invoke, consuming trampoline and capture destruction separately. Propagate actual possible targets through moves and cancellation. Recompose these edges on replacement. | A creates a closure; B drops it without calling it. Only the destructor calls back into B. Reject the cycle; accept an unrelated same-signature closure. Repeat on cancellation. |
| Canonicalizing the root vtable alone does not canonicalize its supertables. | Check global tag ownership, trait arguments, nested method slots, destructor role and cast-only targets before choosing runtime identities. Preserve the shorter reborrow loan separately from identity. | Construct in A, upcast through a diamond in B, test `is` in the host. Include different nominal types with identical slots, and a conflicting nested table with the same outer layout. |
| Final coroutine facts can arrive after a positive bound or worker-box decision. | Make provisional capabilities unresolved. Reconcile every dependent `Send`, `Sync`, `NoRef`, packing and loan-origin decision against all lowered states and substitutions before publishing or caching. | Hold inputs and output fixed; add a suspended or drop-only `Rc`, then a valid incoming loan versus a nested local loan. Test generic calls and worker capture with warm caches. |

Evidence: `lib/mir/emit/types.tersus:536–565`, `values.tersus:193–214`, `operations.tersus:755–770,800–818`, `helpers.tersus:96–114`; `lib/mir/encode/checks.tersus:259–337`; `lib/elaborate/{dyn.tersus:1876–1949,traitresolve.tersus:2429–2444,lowercoroutine.tersus:5199–5238}`; `lib/mir/moves/moves.tersus:1093–1152`. These are source-grounded review cases, not cross-library measurements.

## 4. Define the deployable unit before promising pinning or replacement

**Blocks 2.7–2.9 sign-off.** Plan lines 93, 133–166.

The hosted execution path currently runs a temporary executable (`compiler/bootstrap/bootstrap.tersus:198–218`). An ordinary dynamic dependency may initialize before the executable's `main`. A check in `main` alone cannot meet the plan's pre-execution guarantee. A compiler cache path is also not a distribution format.

1. **Launch:** define a relocatable bundle and one launch contract for `run` and standalone `build`. One feasible design is a small pre-launch verifier plus a hosted payload using the system loader. Verify that the exact immutable selection is what executes. Prohibit provider-controlled initialization before acceptance; specify the supported host-library ABI separately from pinned Tersus artifacts. No custom dynamic loader is required.
2. **Replacement:** keep immutable per-edge requirements with the application and libraries, separate from an atomically selected complete set of exact artifacts. In 2.8 allow only the original selection. In 2.9 an explicit trusted selection step checks all requirements, assumptions and composition before replacing the set. Publishing a package must not silently change a running or installed application.
3. **Transitive consistency:** require one compatible generation per logical package in the process. If `app → A → B` and `app → B`, decide which references are external versus embedded. Never report replacement success while A silently retains an incompatible embedded copy of B. An embedded dependency that cannot be updated independently requires rebuilding its owner or refusing the replacement.
4. **Runtime:** specify the single startup and teardown owner. Define the shared-state ABI even for offsets read by ordinary std code outside the runtime binary (`lib/std/pool/pool.tersus:573–609`). Centralize those operations or include their layouts in the compatibility evidence. Require every shared participant to import the common state (`lib/mir/emit/assembly.tersus:165–170`). Separate machine ABI facts from the PIC/linkage profile so target-neutral proofs can be reused where valid.

**Gates:** move a built bundle to a fresh directory without compiler, source or build cache. Require successful launch, correct arguments and one runtime. A missing or incompatible provider must refuse before any provider output. In the diamond, change B's result from 1 to 2 and require both paths to change together; change a contract only A uses and require a diagnostic naming `A → B`. Interrupt a two-library update and require a wholly old or wholly new set. Verify unchanged executable bytes for a compatible concrete replacement. Vary the shared pool layout without changing exported signatures and require refusal.

## Suggested sequencing

Keep the nine workstreams but move the first tests to where their prerequisites exist:

- Start the 2.1 inventory, paired controls and migration experiments now. Settle logical captures, real ownership, effect rules and loan liveness before enforcing new errors.
- Before freezing 2.2, take one 2.3 generic through a source-deleted import, including an intentionally missing residual obligation. Do not relax generation matching or enable cache reuse prematurely.
- Design the hosted scalar path in parallel. The 2.7 exit currently needs two shared libraries that only 2.8 can build. Use a scalar producer and small host harness for 2.7, verify relocatable launch and transitive selection in 2.8, then run the combined ownership, closure, dynamic and async matrix. Only then test replacement.

Keep the reviewed plan unchanged until the design decisions are accepted. These changes require neither a new public ghost trait nor a Swift-style generic dictionary ABI.
