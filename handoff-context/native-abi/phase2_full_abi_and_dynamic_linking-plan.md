# Tersus native ABI: Phase 2 implementation plan

Revision 3 · December 29, 2026 · Design and acceptance criteria, not implementation status

**Validate generic implementations at their definitions.** A library author should discover a missing requirement even if nobody calls the function. A consumer should be able to specialize it without provider source, using the provider's proof for exactly the facts that proof establishes. The consumer still checks the chosen arguments, implementation conformance, generated code and the final combination of libraries.

This revision incorporates the [first review](./phase2-adversarial-review-1.md) and [second review](./phase2-adversarial-review-2.md). The second review changes three decisions: who owns a clone used by a proof, what a consumer must establish before reusing a proof, and how an installed executable selects compatible libraries. No new `Snapshot` trait or generic witness-table calling convention is required.

## Scope and implementation order

Linux x86-64 ELF is the first target. Whole-program freestanding compilation remains the default. Static objects and hosted shared libraries use the same checked declarations and specialization rules. Concrete exports need no executable MIR. General generics require a typed implementation template, not provider source. A provider that cannot distribute its implementation can offer a finite set of precompiled concrete exports.

Use `phase1_checked_static_imports-subplan.md` and `phase1-implementation-checkpoint.md` to establish which prerequisites have landed. Phase 1 supplies the trusted store, checked static imports, proof closure, composition checks, grouped scheduling and baseline measurements. Enable each Phase 2 path only after its prerequisites pass on the implementation base. A queued diff is not a landed dependency. An explicit native selection must fail with a reason rather than silently look for source.

The numbers below identify workstreams, not nine individual commits or a strictly serial schedule. Source paths are relative to `tersus/`.

| Start | First deliverable | What it unblocks |
|---|---|---|
| 2.1 | Inventory existing rechecks and generated ghost captures. Pin current behavior with paired controls. | Migrate programs before turning on new definition-time errors. |
| 2.2 and 2.3 | Prototype a bounded reader and take one generic through source deletion, successful specialization and a deliberately missing proof obligation. | Freeze the external template only after the positive and negative paths work. |
| 2.7, in parallel once the target and linkage contracts are drafted | Link one scalar PIC library to a small hosted test executable with one runtime. | Exercise the hosted design without waiting for the generic, closure or async features or a public shared-library CLI. |
| 2.4–2.6 | Add concrete allocator, callable, dynamic value and future boundaries, with source/static parity first. | Enable each in shared imports after the scalar launch path works. |
| 2.8, then 2.9 | Verify a relocatable pinned bundle, then its transitive dependencies. Only then allow an explicit between-launch replacement. | Reuse compatible implementations and prove invalidation with an unchanged executable. |

## 2.1. Universal generic validation and ghost ownership

### 2.1a. Separate a proof fact from an owner

Check unused definitions, generic bodies, default methods, ghost functions and compiler-generated implementations against their declared bounds, input contract and dependency guarantees. Apply the language's existing restrictions on admissible type arguments. A stronger implementation or an integer-only set of callers cannot justify an operation on an otherwise unconstrained `T`. Express value requirements in contracts and type requirements in bounds.

This definition must fail even without a caller:

```tersus
ghost struct Snap<T> { pub v: T };
fn snapshot<T>(x: T) -> T {
    ghost s = Snap<T> { v: x };
    return x;
};
```

It asks for a second independently held `T`. Erasure does not confer ownership. Apply the following rules to construction, assignment, rebinding, projection, passing, returning, duplication and capture, including values already in ghost storage and associated-type results.

| Intent | Representation | Rule |
|---|---|---|
| Remember a fact | `define before = x;` or `old(*x)` in a postcondition | A logical value at the specified point. No second owner, permission, destructor or runtime copy. Capturing a cell's identity does not freeze its mutable contents. Record the relevant modeled observation explicitly. |
| Observe a live value | `ghost s = View { v: &x };` | Preserve the loan's origin and lifetime. This is not a historical snapshot. |
| Duplicate an owned payload in first-class nonlinear ghost storage | `Snap<T> { v: x }` while retaining `x` | Require `T: Copy` and valid ghost storage. Duplicating an existing ghost aggregate must satisfy the same rule for its payload. |
| Obtain an independent value for a local observation | `c = x.clone(); ghost s = View { v: &c };` | Require `T: Clone`. A runtime owner holds `c` and drops it exactly once. The view cannot outlive `c`. |
| Transfer a linear permission | An explicit move | Consume exactly once on every required path. Neither `Copy` nor `Clone` overrides the permission rules. |

A move consumes its source. Do not erase a runtime resource's last owner or manufacture an owner from a proof term. For generic owned values, `Clone` alone does not prove that an arbitrary result may be moved into erased storage. Reject an unconstrained owned store at definition time unless existing bounds establish legal storage. Initially require `Copy` for independent generic by-value storage in ordinary nonlinear ghost fields. Retain concrete resource checks and the distinct rules for linear ghost values.

For local, nonescaping explicit clones, use the following ownership model:

```tersus
ghost struct View<'a, T> { pub v: &'a T };
fn inspectClone<T: Clone>(x: T) -> T {
    c = x.clone();
    ghost s = View { v: &c };
    affirm *s.v === x;
    return x;
};
```

An implementation may use an internal temporary for an equivalent local observation only if the source type, loan, evaluation order and drop point are preserved. Never silently change an owned field into a reference or extend a temporary to justify an escaping result. If the caller needs a second owned non-`Copy` value, return a real owner. If it needs only a relation, expose a postcondition instead. A borrowed local or `define` cannot replace an escaping ghost field by itself.

### 2.1b. Define when observation keeps a loan live

`lib/mir/analysis/liveness.tersus` distinguishes proof statements from call arguments. A proof mention alone does not extend the runtime loan. A valid proof read of a live view observes the current version of the original place. Passing a reference as a call argument, storing it for later use, returning it or capturing it must preserve the loan through its actual last use, including a ghost call. Reject reads through an invalidated origin after a move or replacement; do not silently retarget the view to a new owner at the same location. Preserve historical facts already captured as terms. An update through `&mut` must invalidate or re-establish the applicable facts under its `writes` and postconditions.

```tersus
xs = [1, 2];
define before = xs;
xs.push(3);
affirm size(before) = 2;
return size(&xs);
```

Keep `Sequence::atSpec` available for non-`Clone` elements. It provides a logical result for a contract, assertion or definition, not permission to extract a second runtime element. Enforce the same distinction through generic ghost helpers and projections. Test `getRef` on a non-`Clone` element, attempts to store the ghost result as a runtime field, and duplication of `Snap<T>` through two ghost return positions. Do not erase move checks just because a function is ghost-only.

### 2.1c. Migrate generated async contracts before enforcing the rule

`lib/elaborate/{asyncfn,lowercoroutine}.tersus` currently uses contract-mentioned parameters in the ghost `$Spec` and owned parameters in runtime `Start`. A borrow of the constructor's local cannot survive moving that argument into the future. Represent `$Spec` as compiler-owned logical entry bindings that persist across polls. Only the runtime state owns the parameter. Users cannot construct the binding, extract an independently owned `T` or duplicate a permission from it. Preserve `Future::spec` stability and `SpecPred::holds` through suspension, completion and cancellation.

Keep the distinction between mentioned and unmentioned inputs. Retain the existing post-substitution checks for interior mutation, update loans, linear contents and permissions until the definition and its published requirements cover them. Record unresolved checks as explicit specialization obligations. Do not require `Copy` on an async identity function merely because its postcondition mentions its input.

**Gate:** `async_generics_traits.tests` cases for `idPoly<T>`, mentioned versus unmentioned `Cell` and linear inputs, and cross-module defaults; `async_postconditions.tests`'s non-`Copy` `Boxed` case. Require the same results with zero and multiple suspensions and cancellation. Count runtime clones and drops. Reject attempts to recover an owner from the spec.

### 2.1d. Separate clone optimization from ghost-function admission

`lib/std/core/ownership.tersus` promises `return === self` for `Clone`, not purity. In a runtime body, preserve evaluation of the receiver, observable clone and drop effects, failures, termination and ownership even when the result is used only by proofs. Eliminate a clone and its cleanup only when the compiler establishes that all removed behavior is unobservable. Inspect emitted code and allocation counts before claiming elimination.

An erased `ghost fn` never executes its body. Do not turn a call with runtime effects into a silent proof primitive. Require proof-compatible purity and termination for calls made there, including through bounds. Record an implementation-conformance obligation if the bound alone cannot settle it. Refuse an effectful or unverified implementation before crediting the proof. A pure implementation must still pass without an emitted runtime call. This is a deliberate tightening of the old behavior, not a claim that an ordinary ghost binding invokes an erased function at runtime.

### 2.1e. Inventory, migrate, then enforce

Trace `lib/elaborate/{check,checkghost,traitimpls,asyncfn,lowercoroutine}.tersus`, `lib/mir/moves/{engine,engineassign,moves,types}.tersus`, `lib/mir/copies/{finish,worklist,termination}.tersus`, `lib/mir/validationmono/mono.tersus` and `lib/mir/encode/{program,calls,checks}.tersus`. For every existing recheck, record the trigger, information required, owner of the replacement check and a positive/negative pair.

| At definition | Still required at use or composition |
|---|---|
| Moves, ghost storage, explicit clone and declared structural capabilities | Concrete bounds, loan provenance, permission use and effect conformance. |
| Proofs using only the trait's declared guarantees | Chosen implementation, associated items, narrowed preconditions, size arithmetic and substitution-specific evidence. |
| Suspension and ownership requirements | Final state properties, worker admission, runtime support dispatch and cancellation. |
| Declared effects and termination | Concrete readers, divergences, conversion witnesses and cycles in the complete graph. |

Migrate the compiler, validator, standard library, generated code, examples and corpus with a compiler that still accepts the original syntax. Where an old fixture returned a snapshot beside a non-`Copy` original, use an explicit identity postcondition if that was its purpose and retain a separate resource-ownership test. Then enable diagnostics naming the operation and requirement. Unused, integer-only and mixed-caller versions of an illegal definition must fail at the definition. Document the source break in `LANGUAGE.md` and lowering in `MIR.md`; require old artifacts to rebuild under the new policy.

Keep `checkSpawns`, polymorphic ghost move checks, `narrowedCopyBoundary`, copy termination, conversion witnesses and physical bridge checks until replacements demonstrably cover them. If a requirement cannot be expressed or verified, carry the necessary proof input and obligation or refuse the export. Do not invent an implicit `Snapshot` bound or synthesize clones.

## 2.2. Versioned external records and compatibility

Keep internal `tersus-mir` pass formats independent of the external schema. Extend `compiler/nativeabi/{interfaces,store,consumer,obligations}.tersus` and `lib/mir/abi/{layout,nativecalls,selected}.tersus`. Use three semantic records:

| Record | Required content |
|---|---|
| `CheckedInterface` | Resolved declarations, admissible type arguments, bound and parameter slots, ownership, lifetimes, `from`, `writes`, contracts, entry bindings, effects, termination, finalized structural capabilities, proof dependencies and obligation coverage. |
| `NativeInterface` | Concrete symbols, target ABI, linkage profile, layouts and nested offsets, enum tags, argument and return conventions, allocator slot roles, generated support, runtime requirements. |
| `TemplateMir` (optional) | Canonical typed generic or inlineable bodies, internal dependency closure, substitutions and all residual ownership and proof information required by the consumer. |

Specify `artifact_format_version`, `contract_version`, `validation_version`, `template_mir_version`, `native_abi_version` and `runtime_abi_version` independently, with required features for each record. `tersus-abi-mir-v1` is a proposed external format, not a frozen wire contract. Land the bounded reader, canonical writer and refusal tests before enabling imports. Freeze the template only after the 2.3 source-free slice; freeze runtime and linkage fields only after the 2.7–2.8 scalar slice.

### Admission before reuse

1. Read a bounded header before parsing the body. Reject unsupported versions, features and combinations with package, dependency edge, record and reason. Verify actual feature use, canonical identity, reference bounds, acyclicity where required and total expanded work. Include repeated helper preconditions and rule applications, not just stored node counts or recursion depth.
2. Verify all selected artifact keys, records, native and template bytes, assumptions, provenance and exact build dependencies within the Phase 1 trust model. Preserve the producing generation even when later selecting a compatible external implementation. A digest identifies bytes, not authority to certify a proof.
3. Establish effective feature, proof-policy, runtime and target premises over the consumed dependency graph, including private proof dependencies, before accepting any cache hit. Keep the selected-import cache bypass in `compiler/validate.tersus` until this is enforced. Separate readable format from accepted proof policy. Keep exact compiler, active encoder, validator, toolchain and runtime generations by default; require an explicitly tested rule for any cross-generation pair. Never reuse a verdict under a changed policy solely because compiler binaries match. Missing legacy evidence requires a rebuild.
4. Use one canonical `TargetAbiDesc` for triple, architecture, OS, object format, named calling convention, pointer width in bits, endianness, data-layout digest and CPU feature floor. Use a separate `LinkageProfile` for hosted/freestanding mode, static/shared selection, PIC and runtime requirements. Both feed the native fingerprint and actual emission. Target-neutral checked facts need not change with PIC or linkage. Record target-dependent proof premises such as the width of `USize`; portable encoding does not make such a proof portable.

**Gate:** `native_abi_versioning` uses internally consistent records so a stale digest cannot mask the intended diagnostic. Test cold and warm imports with a compatible outer header and an incompatible private feature, policy or width premise. Test equal-size but different nested offsets or enum representations, an unknown feature used but not declared, legacy rebuild refusal and a changed policy with unchanged binaries. A synthetic AArch64 target must change the native identity, preserve unaffected checked facts and be refused before clang. Before relaxing generation checks, test an explicitly allowed different-generation producer and an incompatible neighbor.

## 2.3. Source-free generic functions and bounded traits

### 2.3a. Make proof reuse exact

Extend the existing ledger in `compiler/libbuild.tersus`, `compiler/nativeabi/obligations.tersus` and `lib/mir/encode/request.tersus`. The provider enumerates obligations before filtering and records what it proved. The consumer independently derives the obligations of the instantiated program before filtering. Assign each expected obligation one disposition:

| Disposition | Evidence required |
|---|---|
| Universally discharged | An exact producer proof and checked substitution showing that its premises and conclusion cover this obligation. |
| Required after substitution | A check for the concrete instance, including facts newly exposed by that substitution. |
| Required at composition | Evidence from the final selected graph, including support edges, conversions and cycles. |

Use stable declaration and operation identities, normalized propositions and binding slots, relevant substitutions, chosen implementation or default, support role, semantic assumptions and proof policy. One universal proof can justify several uses only through a checked mapping for each. A base name, sibling frame, local AST index, output position or an unverified coverage flag is insufficient. Reject incomplete, conflicting or unmatched evidence. Do not erase a required operation before its last check.

Keep the source-compatible `assumptions` inventory separate from proof dependencies. The report can include dead declarations and inherited defaults, with normal trusted-stdlib filtering. For reuse, attach the actual normalized assumption, declaring bindings and trust provenance to the obligation and resolved implementation. If exact attribution is unavailable, invalidate conservatively. A location or unchanged count cannot establish semantic identity.

### 2.3b. Complete each instance's dependencies

Import before consumer finishing. Resolve type, size, region, lifetime and trait arguments, associated types and constants, outlives and equality constraints. Run the ordinary copies, validation-monomorphization, moves, ownership and emission passes. Retain the relationship between the generic declaration, each validation instance and its emitted specialization. At each use record the exact trait arguments, selected impl/default, substitutions, proof origin and concrete support role. Proof erasure may remove regions that codegen still needs. Never reconstruct dispatch from a printed symbol or the unordered set of all callees.

After substitution, discover newly reachable templates, rewritten invariants, assumptions and ownership support until no work remains. Memoize by concrete identity, handle recursive groups once, and check their termination independently. A resource limit with pending work is a diagnostic, not success. Use the compiler's authoritative targets throughout traversal, including transitive proof references to generics. Keep one deterministic owner of duplicate machine instances without merging distinct validation obligations.

Carry forward the Phase 1 proof-closure checks. A generated destructor can call a private function whose only proof dependency is a termination helper. Retain that helper for auditing without making it public. Repeat discovery if generated calls reveal more roots, and require positive evidence of completion. Distinguish an audited leaf from a missing node. Resolve each generic proof edge to its applicable instance, even when two generic targets occur along one path. Test a two-target cycle, an acyclic control with one edge removed, and a clean destructor-to-measure chain. Account for the transitive work of rule inputs, outputs and helper preconditions at every application, with bounded, saturating arithmetic. Test a single chain and a fan-out exceeding the limit in both publication and reading.

Classify each consumed dependency by its use:

| Role | Example | What must change on an edit |
|---|---|---|
| Proof-only | A private `const fn` in `where const T::WIDTH = requiredWidth()` | Normalize the constraint and recheck affected proofs when its meaning changes. |
| Linked support | A concrete private helper behind a checked, linkable support entry | Verify the support contract and actual target. A compatible implementation change can relink or be selected at deployment. |
| Embedded implementation | A private template, inherited default or inlined body in consumer code | Fingerprint the consumed body and regenerate affected machine instances when it changes. |

A dependency may have several roles. Keep private types and helpers out of the public resolver. Refuse a template whose necessary private implementation or evidence cannot be supplied. Expand from plain functions to structs, enums, methods, multiple trait arguments, defaults, blanket impls, nested templates and region-polymorphic calls. No mandatory generic dictionaries.

### 2.3c. Prove the first import before freezing the format

Publish a generic, remove provider source and internal MIR, then use a fresh consumer and separate caches for `check`, `assumptions`, `build` and `run`. Compare the 2.1 controls and the ordinary source outcomes. Require all of the following in `native_generics` or the corresponding regression suite:

- Warm an integer instance, then introduce a narrowed enum instance. Omit only its residual obligation, substitute sibling evidence or remove one conversion witness while another for the same function remains. Reject at reconciliation. Keep the valid `patterns.tests` forwarding control.
- On the same `W<Int>`, `Select<List<Int>>::pick` must give 100 and `Select<Int>::pick` must give 7. Check both separately. Reverse discovery order, swap the bindings without changing the target set and repeat with a precompiled instance. A sum of 107 alone misses the swap.
- Exercise support discovered beyond the existing fixed-round loops, plus recursion through a selected clone. Require completion or a precise limit error, never an unfinished certificate. Cover valid measured recursion, diverging iterator implementations and input-reading helpers.
- Flip the private width from 3 to 4 on a warm build. Change only the deepest helper in linked and embedded forms. Change the proposition of an inherited assumption without changing its count or location; the overriding impl and an unrelated proof should retain reuse when independence is established. Compare reports including dead assumptions.

Source controls include `tests/corpus/{ghost,patterns,iteration,impl_headers,multi_impl,default_trait_impls,pointers,where_soundness_prereqs}.tests`. Record which obligations ran, which producer evidence was used and which code was regenerated.

## 2.4. Allocator regions and generated ownership support

Start with explicit provider-known allocator kinds, then support consumer-defined kinds through 2.3. Preserve the original region occurrence and its live owner **before** normalization in `lib/mir/mono/functions.tersus`. Code may specialize once per ordered allocator kind; two live `Checked` instances of that kind must not share a binding. Keep runtime handles out of global specialization keys. Resolve each call and generated support operation with its own checked map from original region to handle slot and lifetime. `System` needs no extra handle.

Distinguish a borrowed source, a clone destination and the owner responsible for later destruction. Preserve the mapping across field reordering, partial moves, reborrows, future movement and cancellation until the last required drop. Bind `BulkFree`, `Drop`, `Clone` and `Deref` conventions to the same `NativeCallShape` used for emission. Never guess a nearby local by kind, pass null for an unresolved required handle or silently choose `System` on an imported call.

**Gate:** split `allocators.tests`'s repeated and reversed field regions, reversed `Drop` parameters and partial moves across objects. Add a borrowed cross-region clone, a consumer-only allocator, a bulk-free arena, and an outer-region allocation cancelled inside an inner `with` once 2.6 lands. Swap same-kind origins without changing the signature. Check counts per allocator, correct lifetime refusal and exactly-once cleanup, not only the total.

## 2.5. Function values, closures and existing dynamic traits

### Calls and destruction are separate operations

Support plain and contracted thin pointers. Check positional input/output implication at conversion, including unused conversions. A call relies on its type's contract. Preserve restrictions on divergent thin-pointer conversions and the distinct divergence rules for consuming closures. `~` does not waive cycle checks.

Use `Closure`, `ClosureMut`, `ClosureOnce` and `SendClosureOnce`. On x86-64 the value is an owning pointer to a header with invoke, drop, reserved clone and padding slots; the payload starts at byte 32. Derive these details from `lib/mir/emit/{types,operations,functions,helpers}.tersus`, not portable template MIR. Bind alignment, capture provenance, borrowing, invocation, deallocation owner and transfer restrictions.

Record typed evidence at creation for the invoke target, consuming trampoline and capture destructor. Track its possible owners through moves, returned values and stored fields. At each call, discard or cancellation site, resolve the corresponding targets for the selected instances. An uncalled closure can still call a destructor in another library. Taking a function address, installing a pointer, invoking it and destroying a captured value are different facts. Do not treat every matching machine signature as a possible target or a recorded address as a validated direct call.

Compose these edges with direct calls, conversions, generated support, trait dispatch, proof, rewrite, invariant and termination dependencies. Use actual compiler decisions and concrete origins, including support discovered after ownership. Distinguish confirmed empty evidence from missing evidence. Reject unresolved required edges, preserve legitimate measured recursion and rerun composition on replacement. LLVM text is not the external evidence format.

### Dynamic type identity spans the complete graph

For `DynRef`, `DynRefMut` and `DynBox`, first verify one owner for each logical type tag and consistent trait arguments, slot meanings, targets, table role, destructor and recursive supertable fingerprints. Include types used only in casts. Reject conflicts before choosing a runtime representative. Bind each inherited table reference to its canonical representative, not only the outer table. Runtime `is`/`as` must agree with `witnessType`. Preserve the shorter reborrow lifetime separately from payload identity and witness state. Do not expose a crossing, even a nested one, until the checks exist.

**Gate:** test `I128` capture alignment, borrowed and consuming calls, uncalled destruction and moved captures. A produces a closure; B discards it. A cycle through the capture destructor alone must fail, while an unrelated same-signature closure passes. Repeat via pending-future cancellation and replacement. Split the `trait_objects.tests` `Square` factory and require 27, a negative type test, exactly one drop and correct mutable reborrow. Construct in A, upcast through a diamond in B, test in the host. Include equal slots on distinct nominal types, a conflicting nested table at unchanged outer layout, a cast-only target and an invalid lifetime extension. No general VWT/PWT ABI is needed.

## 2.6. Async functions and futures

Start with one movable opaque state of known size and alignment. Publish initialization, poll, move, cancellation, drop and deallocation conventions. Keep fields private. A boxed size-independent representation is a separate later capability, not a consequence of dynamic linking.

A `Start`/`Done` stub is provisional. Do not finalize a positive `Send`, `Sync`, `NoRef`, worker-box capture or suspension-safety decision from it. Track dependent decisions made during elaboration or packing. After lowering and substitution, derive facts from every state, including values retained solely for destruction. Reconcile each dependent use before accepting, caching or publishing it. Unknown remains unresolved, never implicitly safe. Keep the original capture evidence through erasure.

Carry input loans and origins, update loans, local cells, interior mutation, allocator handles, thread affinity, linear obligations, cancellation behavior and the checked output and `$Spec` guarantees from 2.1. A reference borrowed from a caller and one pointing into a movable coroutine local have different consequences even if both have the same type. Check nested loan origins, not just the presence of references.

**Gate:** compare `pollOnce` and `blockOn`, completion, cancellation at start and at every suspension point, and exact cleanup order. Keep signature and output fixed while adding a live `Rc`, a drop-only thread-affine local, a valid input loan or an invalid nested local loan. Exercise `T: Send`, `SendClosureOnce` packing, `NoRef` and warm reuse independently. Recheck with a changed body and the old cache. Use `async_await.tests`, `async_generics_traits.tests` and `transfer_markers.tests` as controls.

## 2.7. First hosted scalar library and one shared runtime

This workstream can start from the draft 2.2 descriptor. Build a **test-only** pure Tersus host and a scalar `add(Int, Int)` shared export using an internal harness. Do not depend on the public CLI in 2.8 or on closures, custom regions or futures. Test the target-specific PIC path separately from static `ET_REL` compilation. The existing static relocation policy is not the shared-object policy.

Select hosted mode from resolved dependencies, even without an `extern fn`. Propagate the linkage profile through `compiler/singlefile.tersus`, `compiler/bootstrap/{abi,materialize,toolchain}.tersus` and `lib/mir/emit/{assembly,emit}.tersus`. Emit PIC with hidden-by-default symbols. Check object kind, segment permissions, dynamic metadata, relocations, declared dependencies and the exact permitted exports and support symbols. Keep target classification and container checks separate for future backends. Use equal-size aggregates and `(Addr<Int>, Bool)` as follow-up layout controls.

`libtersus_rt.so` owns the sole runtime state, TLS services, system allocator and shared pool/timer services. All hosted participants, including specializations, import that state on both fresh and cached paths. The executable owns startup and shutdown: initialize checked mode and the POSIX backend once, enable provider calls only after initialization, drain workers and release shared services before teardown. Reject provider initializers and finalizers in the initial profile. Refuse premature runtime use. Keep freestanding entry code and duplicate runtime objects out of hosted providers.

Move shared-state operations behind runtime services where practical. Include any remaining directly accessed layouts, offsets, standard-library pool and timer metadata, TLS and lifecycle conventions in runtime compatibility. A runtime binary hash alone cannot detect a layout change in separately compiled std code. See `lib/std/pool/pool.tersus` and `lib/std/sys/{runtime,mem,exit}.tersus`.

**Exit:** the scalar harness calls the provider under fast and checked modes with correct arguments, one state identity, one initialization and one teardown. Verify the freestanding default without an installed shared runtime. Leave standalone bundle verification, runtime mismatch refusal and the two-library pool test to 2.8.

## 2.8. Pinned, relocatable hosted builds

### 2.8a. Define the deployable unit

Add experimental `tersus lib-build --shared` and extend `--native-package pkg=artifact-key`. A build-time package contains its manifest, checked and native records, optional templates and target-specific static objects or shared code. A deployment contains the executable entry, hosted payload, required runtime, libraries and selection evidence. Do not depend on the compiler cache, provider source or internal MIR for launching. Generic code already specialized into the consumer needs no template at runtime.

Use two deployment records from the first release. These reuse the semantic and native fingerprints from 2.2; they are not another compiler representation.

| Record | Ownership and contents |
|---|---|
| Immutable requirements | The application and every library bind the facts they consume on each dependency edge: declarations and proof premises, ABI and support roles, runtime and target constraints, embedded implementation identities and composition evidence. |
| Exact selection | A trusted build step binds one complete set of immutable artifact generations and payloads to the application requirements digest. Record the checked graph, not independent mutable per-library pointers. Phase 2.8 accepts only the build-time selection. |

### 2.8b. Verify before launch

Use a small pre-launch verifier and a hosted payload with the system loader. `run` and standalone `build` must use the same admission logic. The verifier has no dependency on the selected providers. Resolve the bundle relative to its installed location, validate the trusted selection, pin the verified immutable files for that launch and bind the loader's choices to that set. A check inside `main` is too late. A note, filename, search path or check of one file followed by loading a different one is insufficient. If the platform cannot guarantee the binding or initialization order, refuse that deployment mode.

Pin Tersus components and `libtersus_rt.so` by exact artifact identity. Specify allowed host dependencies by platform ABI, library name and required symbol versions. Keep the trust boundary explicit: the system loader and platform services are prerequisites, not proof-certified Tersus code. Keep providers resident for the process lifetime. No custom loader, mixed freestanding/shared executable or live unloading.

### 2.8c. Close the transitive graph

Use one active generation per logical Tersus package per process. Shared-to-shared calls are explicit external dependency edges. Identify any embedded private implementations separately, including support code and templates. Verify all edges, including those of unchanged providers. An embedded copy that conflicts with the chosen live generation requires rebuilding its owner or refusing the selection.

**Gates, in order:**

1. Use the scalar `add` fixture through `run` and standalone `build`. Relocate the bundle to a clean directory with no compiler, source or build cache. Require the same result. Refuse missing or incompatible providers before any provider or application output; reject unsupported initialization paths explicitly.
2. Test `host → A → B` and `host → B`. Reject two B generations, a missing B dependency and a mismatch on `A → B` even when the host's own requirements pass. Exercise the two-library pool: A initializes and allocates, B submits work and mutates, the host releases and drains. Compare state identity, fast/checked behavior and shutdown. Vary std pool layout while holding runtime bytes and public signatures fixed; require the intended incompatibility diagnostic.
3. As 2.3–2.6 become available, rerun their source/static controls through shared linking. Require parity for templates with concrete support calls, same-kind allocators, callback destruction, dynamic casts and cancellation. Do not infer coverage for these from the scalar test.

## 2.9. Compatible replacement and incremental proof reuse

### Between-launch replacement

Publishing a provider does not change installed programs. An explicit trusted selection command checks a proposed *complete* set against the immutable application and library requirements. Revalidate every affected edge, including dependencies of unchanged libraries, assumption and proof-policy compatibility, target and runtime facts, dispatch tables and the composed call graph. A concrete body edit that introduces a callback cycle is not a compatible replacement. Start with exact equality of relied-on guarantees, not a new logical-substitutability algorithm.

On success, atomically activate a new immutable selection bound to those requirements; retain the prior selection for rollback. Never rewrite an artifact key or patch the old executable. A failed or interrupted update leaves a complete old or new selection, never a mixture. Each launch pins one selection for its lifetime. The launcher verifies the authorized record and actual bytes; publishing arbitrary new files is not authorization.

**Gate:** hash the installed executable. Publish B returning 2 instead of 1; the old selection must still yield 1. After compatible selection both `host → B` and `host → A → B` yield 2 with unchanged application and A bytes when both edges are external. Change only a B guarantee A uses and require refusal naming `A → B`. Add a missing C dependency, a destructor callback cycle and an interrupted two-package update. Verify rollback. If A embedded the changed body, require rebuilding A or refuse replacement.

### Incremental compilation

Extend Phase 1's grouped scheduler. Consumers may work speculatively against provisional facts. Publish no reusable success, object, selection or executable until provider checks, deferred facts and graph composition all succeed. Cache by the evidence each result consumed. Verify transitive requirements before crediting hits. Keep proof policy and semantic dependencies distinct from machine and linker inputs.

| Change | Proof work | Code generation and deployment |
|---|---|---|
| No relevant change | Reuse admitted evidence. | Reuse objects and link result. |
| Concrete implementation only, linked externally, facts unchanged | Validate the provider and recompose. Reuse independent consumer proofs. | Relink static builds or explicitly select the new shared set. |
| Assumption, private proof dependency, contract, effect, transfer or termination fact changes | Recheck affected obligations, including consumers that inherited a default. | Rebuild as required. Reject any unverified replacement. |
| Consumed template, inlined function or embedded helper changes | Validate the new body and affected substitutions. Reuse independent caller proofs only. | Regenerate affected instances and relink. An installed executable still contains the old code. Refuse replacement until affected owners rebuild. |
| Native layout, support convention or fixed future storage changes | Recheck dependent premises. | Recompile affected consumers; no drop-in replacement. |
| Incompatible policy, target or runtime | No reuse across the mismatch. | Refuse with a specific diagnostic. |

**Gate:** change the deepest private implementation in both linked and embedded forms. Verify actual cache decisions, regenerated instances and output. Fail the provider after a consumer starts and confirm nothing provisional is reused. Test a policy change with unchanged binaries, a private feature mismatch and an assumption edit with the same count and location, cold and warm.

## Measured source controls, not Phase 2 results

The December 29 review used D3 candidate `8f8949767a16`, seed `c17c4f07cbd6…`. These observations motivate the gates above. None demonstrates a working external template or dynamic loader.

| Source control | Observed behavior |
|---|---|
| Generic ghost snapshot followed by reuse | `Int` passed. `RefCell<Int>` failed, then passed when the snapshot was removed. The new rule intentionally moves the unbounded-definition error earlier. |
| `define` vs a reference after a list push | The definition proved length 2 and rejected 3. A proof read of the view proved 3. Passing the view to a later ghost call kept the loan live and the earlier push failed. |
| Printing clone in runtime code vs through an erased `ghost fn` | `C42` versus `42`. The effectful erased call must be addressed by the admission rule in 2.1d. |
| Printing `Clone` and `Drop` with direct ghost initializer vs runtime local and ghost borrow | Both produced `CDD42`. This particular result does not justify unrestricted first-class ghost storage. |
| `Sequence::atSpec` result placed in the attempted runtime field | Already rejected as ghost-to-runtime flow. Do not report it as a confirmed bypass. |
| Unconstrained async identity on `Opaque` | `77`. Preserve the contract without duplicating an owner. |
| Two `Select` implementations for the same receiver | `100` and `7`, sum `107`, order-sensitive control `100007`. |
| Cross-module `Square` factory | `27`; current LLVM compares private table addresses. Repeat with separate compilation. |

## Certification, rollout and rollback

- Split each workstream into independently landable diffs with tests. Freeze each candidate on its real parent. Obtain two independent correctness and quality reviews, including a cross-family adversarial review. Recheck substantive changes. Submit through the merge train and distinguish local certification, queue acceptance, CI and landing.
- Follow repository bootstrap and train policy. Initial certification requires verified parent seeds, the exact fixpoint and correct compiler/runtime pins, `validate-self`, all 16 corpus shards and the applicable CI integrations. Register new suites in the runner and CI. Run strict-base lint, IR and allocation guards and matched A/B benchmarks. No increases to `bootstrap/perf_budgets.json` ceilings.
- For each feature compare source and static builds first, then hosted shared builds once enabled. Use separate caches, deleted source, specific diagnostics and positive controls that differ in one relevant fact. Verify assumptions, generated operations, selected objects and resource lifetime. Measure cold, warm, body-edit, template-edit and contract-edit builds under matched CPU, worker, optimization and linker settings. Record proof reuse, specialization count, actual overlap, wall time, peak memory and output size. No performance claim without measurements.
- Gate every new artifact capability independently. On regression revert the active selection or disable the affected path and invalidate incompatible records. Preserve ordinary language correctness checks and the default whole-program build.

## Deferred beyond Phase 2

General Swift-style VWT/PWT dictionary passing for binary-opaque generic execution, resilient public layouts, freestanding dynamic loading, hot swapping or unloading, additional backend implementations and unrestricted third-party binary trust. Existing `DynRef`, `DynRefMut` and `DynBox` remain in scope.
