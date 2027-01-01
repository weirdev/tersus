# Tersus trait contract refinement and forwarding implementation plan

**Revision 6 · December 31, 2026 · Alternative B · Design and implementation plan, not implemented**

**Goal:** Library authors can strengthen an inherited operation's contract without introducing a second operation. A caller can use that contract through ordinary, generic or erased calls. For any two valid dynamic views of the same kind, the existing interface bound `D: I` must suffice to upcast from `D` to `I`, even when the conversion forgets associated-type information.

**Decision:** Make the implementation honor interface implication. Do not narrow `D: I` to the vtable paths available today, require users to write `projects`, or have the compiler recognize `DynBoxInto`. This is **Alternative B from the interface semantics discussion**, not the earlier proposal for a strict `projects` predicate. A caller needs neither a path argument nor a list of possible concrete payloads.

**Implementation proposal:** Separate what a caller can see from where a method lives. Give methods and direct superinterfaces stable positions. Populate only the positions required by reachable views. Forgetting information changes the static view, not the table pointer. Parent steps still read parent pointers. Before committing to this representation, run one isolated end-to-end experiment with actual emitted code.

**Review and baseline:** Six independent source reviews of v5 at [6f113dd0b](https://github.com/weirdev/tersus/tree/6f113dd0b778746ee345b088b5860a72db8f4ee6/tersus) returned one scoped BLOCK and five REVISE verdicts. This revision incorporates the findings. [Planning pin e3795542b](https://github.com/weirdev/tersus/tree/e3795542bba811247079e0766fbc9875b67d79f1/tersus) has the same `lib/` and `compiler/` sources, updated guides and examples, and a new CI guide test. Paths below are relative to `tersus/`. [PR #726](https://github.com/weirdev/tersus/pull/726) shipped the existing dynamic wrappers and casts. The new counterexamples are test proposals, not observed failures. No implementation, measured feasibility result or independent review of v6 is claimed.

## First decisions to make from evidence

1. **Does implication select the right associated type?** Run 1a–1b before relying on any existing positive. Preserve the language rule, not a possible order-dependent result from the old lookup. If reproduced, correct the baseline separately and re-record it.
2. **Can weakening be implemented without compiling everything a stronger view might expose?** Run 2 → 10a → 10b → 10c.1. Only 10c.1 emits the candidate layout. Compare its actual table sizes, addresses, drops, calls and termination checks with the parent. A diagram or estimated size cannot pass this gate.
3. **Can the standard library adopt the new providers compatibly?** Check existing user converters and same-name erased methods early in 1a, then compare the actual selected callees in 10f–10h and 11b. A change to a previously legal user operation blocks the switch. Do not silently repair that conflict with a priority exception.

The language contract and representation rules below are the working spec. Named refinements, complete contracts and one executable method remain independent of the outcome of the table experiment.

## What changes for a programmer

```tersus
trait Producer {
    type Out;
    fn make(self: &Self) -> Self::Out [{}] [{}];
    fn count(self: &Self) -> Int [{}] [{ affirm return >= 0; }];
};

fn upcast<trait D, trait I>(x: DynBox<D>) -> DynBox<I>
[{}] [{
    affirm Payload::payloadType(return) = old(Payload::payloadType(x));
    affirm Payload::payloadState(return) = old(Payload::payloadState(x));
}]
where D: I
{
    return x.into();
};

fn forget(x: DynBox<Producer<Out = Int>>) -> DynBox<Producer> {
    return upcast(x);
};
```

This is target syntax. The caller of `forget` can still call `count()`. It cannot call `make()` with an inferred result of `Int`, restore the binding by reversing the conversion, or assume that every `Producer` produces an `Int`. The same conversion works for shared and exclusive wrappers, subject to their usual loan and lifetime rules. A separate proof about the actual hidden payload can still authorize the existing `as` operation. Static weakening is not a downcast.

| Existing bound or operation | Required behavior |
|---|---|
| `T: I` with value type `T` | Unchanged: `T` implements `I`. No dynamic allocation or erasure follows. |
| `D: I` with interface parameters | Unchanged logical implication, including equality, transitivity, same-receiver supertraits and entailed associated equalities. Now carries a derivation usable for dynamic conversion. |
| `Shape → Shape` | Identity, including a single abstract binder `I → I`. No field loads. |
| `Drawable → Shape` | Load the declared parent pointer. Preserve existing cost for the same route. |
| `Producer<Out = Int> → Producer` | Forget an equality. Same table address, no additional load, no new visible operation. |
| `Child → Producer<Out = Int> → Producer` | Compose the parent step and weakening. Direct and composed routes agree. |
| `Pipe<T = Int> → Sink<Int>` | Normalize associated projections using the bound environment. Preserve evidence of the actual declared edge. |
| `Producer → Producer<Out = Int>` without a proof, conflicting bindings, unrelated traits, blanket-only implications, or a bound on a different receiver | No automatic conversion. Existing independent user conversions are still checked as their own operations. |

**What counts as success:** Remove the “matching supertrait vtable layout” prerequisite in `LANGUAGE.md:3208` while preserving the semantics of `LANGUAGE.md:804–806`. An incorrect or ambiguous association with another instantiated trait is not a valid implication. Any change from the original compiler's verdict needs the separate 1b reproducer and explanation. The current physical representation is not the definition of a valid interface. Independently ineligible dynamic methods stay ineligible. Do not exclude a valid interface just to make the projection theorem pass.

## Review focus and scope

- Keep `Tag<I>` and other non-dynamic generic uses independent of physical layout. No tables for a purely logical use. Test with the existing identity and diamond cases in `dyn_phase2_interface_plumbing.tests:93–119`.
- Preserve the two-word runtime wrapper, ordinary one-word references, one owner or existing loan, zero upcast allocations, no runtime projection argument, no proof branches, no added indirect call or per-object metadata. Overrides consume no extra slot. Table storage and compiler cost must be measured separately from object size.
- A **static table layout migration is in scope**. This is not a promise of binary compatibility with the old compact tables. Version the representation and reject unsupported mixed inputs before use. No forced runtime representation change for programs that never use dynamic views.
- No language-level `projects` predicate, compiler-recognized refinement families, public witness constructor, unchecked function-pointer cast or `WitnessRelation` flags. No widening wrapper preconditions by forwarding. No new async overrides or inference of arbitrary wrapper summaries.
- The new representation must not change existing user-selected operations. Record any newly conflicting user impls before switching providers. Do not silently shadow them or relax a performance gate to complete migration.

### Why the representation changes

Today `checkConcreteTraitImpliesWithExtras` gathers same-receiver supers, normalizes projected arguments with all equalities in scope, and checks only what the destination demands (`lib/elaborate/traitresolve.tersus:350–515`). `dynFindSuperPath` accepts identity or an exact physical ancestor (`dynref.tersus:1085–1101`). The latter cannot implement every result of the former. Both `ensureDynVTableForTyDepth` and `dynBuildVTableNode` omit unavailable slots (`dynbase.tersus:1184–1232`, `dynref.tersus:734–818`). If `make` precedes `count`, dropping `Out` can move `count` into the position previously occupied by `make`. Reinterpreting the old pointer is therefore wrong.

Narrowing implication would change existing language semantics. Building a separate table and link for every possible subset of visible equalities can grow as `2^n` for `n` independent bindings. Runtime lookup or rebuilding a table per conversion defeats the allocation and dispatch goals. The proposed layout below avoids those costs at the price of potentially larger static tables. Validate that trade-off in 10c.1 and again in 10c.2–10d before adoption.

## Language contract

### One rule for every edge

For parent `(P, Q)` and override `(P′, Q′)`, check the same receiver, positional arguments, entry state, exit state and return value after substitution. Prove **`P ⇒ P′`** and **`P ∧ Q′ ⇒ Q`**. Apply that rule again from override to implementation. Check the implementation body separately against its own declared contract. Do not use facts that happen to follow from the body to repair an insufficient declaration. Do not append the parent's outputs unconditionally.

**Caller-visible definitions:** The two implications concern logical guarantees. A parent also exports names to callers (`LANGUAGE.md:2301`). Preserve that interface on the parent's domain. Match each public input/output `define` by name and substituted type; prove equal values under the original domain in the corresponding entry/exit environment. A private helper may be renamed. Reject an omitted or incompatible public export in the initial release. Do not assume a parent definition on a wider input where it is undefined, and do not conjoin the parent postcondition. Keep new sibling-local names separate from inherited exports.

**Definedness is a separate obligation.** The child's ordered inputs constrain entry only. Introduce a fresh result and fresh post-state for mutable locations. For each output, first prove it is safe to evaluate, then assume its meaning only for checking subsequent clauses. Use `old` for entry observations. The implementation must independently prove the truth of every clause in order. An unsafe output cannot shrink the accepted domain. For example, `x >= 0` cannot support an unconditional `10 / x` output, even if the parent required `x > 0`.

```tersus
trait Compute {
    fn compute(self: &Self, x: Int) -> Int [{
        affirm x > 0;
    }] [{
        affirm return > 0;
    }];
};

trait EvenCompute: Compute {
    fn override compute(self: &Self, x: Int) -> Int [{
        affirm x >= 0;
    }] [{
        affirm return >= 0;
        affirm return % 2 = 0;
        affirm x > 0 => return >= 2;
    }];
};

struct Signal { };
impl EvenCompute for Signal {
    fn compute(self: &Self, x: Int) -> Int [{
        affirm x >= 0;
    }] [{
        affirm x = 0 => return = 0;
        affirm x > 0 => return = 2;
    }] {
        return if x = 0 { 0 } else { 2 };
    };
};

fn probe<T: EvenCompute>(s: &T) -> Int {
    n = Compute::compute(s, 0);
    affirm n >= 0;
    affirm n % 2 = 0;
    return n;
};
```

This is proposed syntax. For positive inputs the child promises at least 2. At zero, the child permits zero. `probe` cannot prove the result is positive or exactly zero. A direct caller of `Signal` can prove the precise result. Moving the same body into `impl Compute for Signal` and adding `impl EvenCompute for Signal { };` must give the same behavior. Declaring both bodies is an error.

### What a caller can rely on

| Static evidence at the call | Allowed reasoning |
|---|---|
| `T: Compute` | Require `x > 0`. No evenness guarantee, regardless of observed instantiations. |
| `T: EvenCompute` | Dot, parent-qualified and child-qualified calls identify the same operation. All admit zero and establish evenness. |
| `DynRef<EvenCompute>` | Same child contract if certified for the exact erased slot. After a base-only boundary, use `Compute` alone unless independent evidence survives. |
| Siblings refining the same instantiated root | All statically eligible restrictions on effects and loans apply. Use each logical output under its own entry condition. A further override must satisfy all parent edges. Unrelated same-name operations stay distinct. |
| Wrapper with a base bound and empty outputs | No inferred forwarding. A body that converts and then replaces the result is legal if its own contract permits that. |
| Certified base-bound forwarder | Retain its own input requirement. A caller can recover stronger **outputs** for that invocation when it has the requisite evidence. Calling the base-bound `compute` wrapper at zero still fails. |

### The dynamic example

Assume `Drawable: Shape`, a `Square` with field `side` implementing the required traits, and an existing checked projection from the `Drawable` table to `Shape`. The following sketch uses a normal library ghost trait, `Payload`, with explicitly qualified observations. It illustrates the proof boundary, not a new cast operation.

```tersus
// Proposed library surface. The wrapper implementation connects these queries to its witness.
trait DynBoxInto<trait I>: Into<DynBox<I>> + Payload {
    fn override into(self: Self) -> DynBox<I> [{}] [{
        affirm Payload::payloadType(return) = old(Payload::payloadType(self));
        affirm Payload::payloadState(return) = old(Payload::payloadState(self));
    }];
};

impl<trait D, trait I> DynBoxInto<I> for DynBox<D> where D: I { };

fn lift<T: Into<DynBox<Shape>>>(x: T) -> DynBox<Shape>
[{}] [{ forward Into::into(x); }] {
    return x.into();
};

let b: DynBox<Drawable> = DynBox::new(Square { side: 10 });
y = lift(b);
affirm y is Square;
return (*(y as Square)).side;
```

`Payload` is an ordinary ghost trait. Qualified proof calls use values, not `&return`. The new entry binding on consumed parameters allows logical reads without recreating a moved object. A user implementation describes its own type, not another wrapper's witness. A replacing factory can satisfy ordinary `Into` but cannot prove that the original square survived. Verify the square through the base-bound forwarder and separately through a named-bound helper that uses the refined guarantee *inside* its body. The first test alone would not establish that the named trait works.

## Constructive implication: implementation contract

### 1. Carry a derivation, not just a yes/no answer

`proveInterface(D, I, environment)` returns a typed derivation, a proved contradiction or an unresolved obligation. These are design names. Every positive derivation is indexed by the exact normalized endpoints, arguments, equality evidence and interface binders. Preserve the distinction between a proof for the same receiver and equalities about a different type. Value membership `T: I` and implication `D: I` remain distinct questions. They must resolve inherited associated items through the same instantiated owner.

| Step | Evidence | Operation on a valid erased view |
|---|---|---|
| Identity | Same normalized interface, including abstract `I` | None. |
| Parent | Declaring interface and direct super declaration, including `where Self: Super`, with substitution and equality derivation | Read the stable parent field. |
| Re-expose or forget facts | Same declaration and equivalent positional arguments, with every destination binding justified by the source and its available premises | Restrict the logical view or expose an independently entailed fact. Do not change the pointer. Never infer a hidden fact from the bytes. |
| Composition | Endpoints and substitutions match. All supporting equalities are checked. | Compose steps. Eliminate no-op steps. Check diamond agreement. |
| Generic premise | An in-scope interface bound with stable binder identity | Retain a symbolic derivation in the proof program. Supply checked evidence at calls, substitute through exports and copies, lower only after specialization. |

Derive an associated item's owner **relative to the matched destination occurrence**. Then search the full source environment for evidence about precisely that receiver, canonical declaring trait, normalized positional arguments and associated item. For example, `B: Op<Bool>` cannot use `<Self as Op<Int>>::Out` to establish a fact about `B::Out`. An equality supplied through a different supertrait is still usable if it proves the same instantiated projection. Check all relevant paths, reject distinct unresolved owners, and deduplicate equal occurrences. Record the actual receiver route and supporting equality proofs separately. Never invent a pointer through a branch that only supplied a fact.

Compose only matching endpoints. Recheck every abstract premise after substitution using independent finite evidence, not a cycle of premises. Declaration cycle detection and instantiated-instance memoization are separate. Incomplete traversal and unresolved ownership are not contradictions and cannot establish non-overlap. Every valid implication between supported dynamic views must eventually have a realization. Failure to produce one is a release blocker.

### 2. Separate physical layout from visible operations

Use one versioned physical schema per declaring trait with stable ordinals for the drop operation, direct super declarations and potentially dispatchable method declarations. Derive ordinals from the defining unit's exported descriptor, never the list of currently usable methods or an importer traversal. Exclude permanently static-only declarations consistently. Do not merge two declared parent positions just because their instantiated types currently coincide. They may point to one checked target. Overrides reuse the root position.

```text
Example on the proposed physical layout            drop      make        count
Concrete Int producer, Out = Int visible           [0]       [1]         [2]
Same producer viewed without the Out equality      [0]       hidden      [2]
Direct erasure to the weaker view, same producer   [0]       hidden      [2]
```

**Hidden is not the same as unpopulated.** The static view determines whether a caller may use a position. One linked program may need `make` for a strong view and forbid the very same field to a weak caller. A weak-only program may instead have sealed padding at that position. There is no runtime tag or branch.

**Compute required slots to a fixed point before final code generation:**

1. Start from linked entry points, exports, retained constructors, dependency receipts and externally promised operations. Track `(physical table key, reachable typed view, access mode)` and the methods and drop actions that can be reached through them. Seed escaping views conservatively with every operation the boundary promises. A runtime `is` test retains a canonical address, not all method bodies.
2. Follow conversions, aliases, loans, reborrows, indirect calls, parent fields, providers, thunks and destruction. Union the demand for each physical table across all reaching views and modules. Enqueue newly reachable method bodies and any new constructors or conversions they contain until no facts change. Use an indexed worklist. Incomplete reachability must never justify padding or a termination proof.
3. Materialize only the union, with a checked implementation and exact signature at every required position. A reserved cell with no possible demand is non-callable padding, never a dummy function, guessed pointer or callable null. A hidden method that is supported in principle but unreachable here must not introduce a new specialization chain or external dependency. Verify final demand against emitted contents independently. Make a missing, mistyped or stale target a compilation error.
4. For separate compilation record required and supplied slot masks and the layout/provider fingerprints. Compute the final union before selecting the one canonical definition. If no object supplies the full compatible union, rebuild the owner with that demand or reject the link. A plain bitwise union of promises does not populate a physical table. Never pick the first definition or silently keep two different addresses. No per-subset table cache.

Use a sealed physical-table representation with checked typed reads. The proof for a visible load binds its ordinal, declaration, receiver mode, parameter/result ABI, effects, contract and hidden implementation. Verify the concrete function at construction and the destination view at use. Do not treat layout equality or LLVM `ptr` equality as type equality. Generic code cannot read the physical fields directly. Preserve a static `VTable<I>` view for the library and distinguish its logical type from the underlying storage. No raw reinterpretation of two nominal source-language records.

### 3. Preserve identity across all paths

Intern the physical table by layout version, concrete hidden type, selected implementation of the trait with normalized positional arguments and fully resolved associated environment, and original table flavor (owner or borrower). Include ABI-relevant specialization facts. Do **not** key it by the subset of equalities a caller happens to see. Same payload type and provider reached directly, by weakening, or by either arm of a diamond must resolve to the same address for the same physical head and flavor. Different payload types remain address-distinct even when all function bodies are identical. A base trait can have its own table. `asRef`/`asMut` do not turn an owned table into a borrowed one.

Runtime `is` currently uses one address comparison for `DynBox`, two for `DynRef`/`DynRefMut` (`LANGUAGE.md:3211`, `lib/mir/emit/operations.tersus:791–811`). Keep those counts. A direct weak constructor and a weakened strong constructor must agree for `is` to stay correct. `affirm x is T` and proof-gated `as` add no runtime comparison. Equal table addresses do not grant the erased caller stronger methods, a second owner or another loan. Validate separate packages, link ordering, canonical symbol resolution and cases with byte-identical tables. No runtime registry.

### 4. Make the generic body expressible in the library

Propose a sealed, compiler-verified `intrinsic::dynProjectTable` on static table references, available to the existing trusted dynamic implementation boundary. Its type is `&'static VTable<D> → &'static VTable<I>` under `D: I`. It specializes to the checked route above. It neither transfers ownership nor grants a method contract. Reuse the sealed witness operations for the actual transition; extend their checks to accept certified same-address weakening. A stricter view cannot be recovered by reversing a pointer conversion.

```tersus
// Proposed std::dyn code. Project exactly once; never implement this in terms of .into().
fn projectBox<trait D, trait I>(x: DynBox<D>) -> DynBox<I>
[{}] [{
    affirm Payload::payloadType(return) = old(Payload::payloadType(x));
    affirm Payload::payloadState(return) = old(Payload::payloadState(x));
}]
where D: I
{
    DynBox { data: d, table: src, owner: w } = x;
    let dst: &'static VTable<I> = intrinsic::dynProjectTable(src);
    next = intrinsic::dynUpcastOwned(w, src, dst);
    return DynBox { data: d, table: dst, owner: next };
};

impl<trait D, trait I> Into<DynBox<I>> for DynBox<D> where D: I {
    fn into(self: Self) -> DynBox<I> [{}] [{
        affirm Payload::payloadType(return) = old(Payload::payloadType(self));
        affirm Payload::payloadState(return) = old(Payload::payloadState(self));
    }] {
        return projectBox(self);
    };
};
```

This is planned syntax, not a claim that current source permits destructuring a `Drop` owner. Prove the exact consume/dissolve flow in 10e without generated-name privileges. If general destructuring is not legal, use a sealed consuming wrapper operation whose implementation checks the same data, table, witness and exactly-once transfer. Do not loosen ordinary move rules. Reuse the single helper for both directions. The library owns the public contracts and empty certifications; the compiler implements interface evidence and safe table/witness operations, not the family names.

### 5. Keep identity and coherence separate from projection

`D: I` remains reflexive. The proposed `Into` header covers identity and every weakening. For `From`, keep `impl<T: ?Drop> From<T> for T` for identical wrapper types. Use a disjoint nonidentity header, provisionally `impl<trait D, trait I> From<DynBox<D>> for DynBox<I> where D: I, D != I`. Here `!=` means **different normalized interface identities**, not different table addresses, not absence of mutual implication, and not a runtime comparison. Initially support it only for interface operands. This is a proposed coherence feature independent of Alternative B, not an additional requirement on the public `upcast` helper.

- Unify freshened headers first. Carry both sets of substituted predicates into overlap checking. Identical endpoints contradict `!=`. Fully closed unequal endpoints can establish inequality. Complete negative implication can disprove a concrete candidate. Otherwise conservatively retain possible overlap. Distinct parameter names, lack of a proof and depth limits never establish inequality.
- For generic `D: I` with unknown equality, prove exhaustive, disjoint coverage of identity and nonidentity branches under their own premises. Expose only their shared verified guarantees. At specialization, bind the selected branch, typed provider and substitutions **before** dropping lifetime or interface information. Runtime copies may share code only if the selected target and required physical lowering agree. Never infer type inequality from erased keys or let the copy pass select a different blanket by structural score. Require this without runtime dispatch before adopting the `From` milestone.
- The reflexive body must establish the needed entry-state and loan relation. `return === value` with a bare mutable holder and no `from` is not sufficient. Verify the identity move itself, declare and check its permitted flow for carrier instantiations, and export the result. Never rely on `?Drop` alone to infer no writes. Borrowed conversions must not acquire a lifetime extension through region erasure. Verify the same-lifetime family first and check shortening as a separate reborrow.
- Keep expression-level `From` fallback distinct from `Into` membership. Do not change an unrelated user conversion's target. Introducing a new generic provider can overlap a user impl previously reachable precisely because physical projection was absent. The test matrix includes this case. A conflict is a migration decision to report before activation, never permission to replace behavior silently.

## Engineering rules

1. **Keep operation identity separate from authority.** The table below is normative for every resolver, proof key, copy pass and import. Neither a rendered name nor an unremapped local ID suffices.

| Record | Key and meaning |
|---|---|
| `MethodRoot` | Declaring method, receiver identity and normalized positional trait arguments. Canonicalize again after substitution. An additional associated equality is not a different operation. |
| `QueryId` | Same declaring operation and normalized positional arguments plus method substitutions. Apply the query to a specific logical receiver state and typed arguments. The logical receiver is the hidden payload across compatible views, not the wrapper's static spelling. |
| `View` | Static interface, associated equalities, predicates, contract declaration and verified realization for this use. Check the instantiated parameter/result types and effects before carrying an observation across views. Removing an equality cannot make an unavailable query callable. |
| `Provider` | Exact selected implementation or checked generated operation, defining environment, branch and substitutions. Same target can have multiple proof obligations. |
| Physical table | Concrete payload, selected implementation, instantiated trait head, fully resolved physical associated environment, layout version and table flavor. Demanded slots determine contents, not a second table identity. |
| `ObligationId` | Proof kind, root, source and destination views, provider as applicable, substitutions, effects, origins, lifetimes and dependency identities. A shared code key or shared query key never proves a view. |

When roots coincide only after substitution, recompute equality and eligibility. One view supersedes another only via a verified edge for that exact root and substitution. Otherwise combine independently certified views as siblings. Never collapse unrelated declarations or gain a stronger premise in a generic body from one of its callers.

2. **Prove before use.** Record which facts each proof consumes. A checked generic theorem may be instantiated only with a valid substitution and discharged premises. Keep premise use inside that proof distinct from proving those premises for a concrete type. Unknown, missing, ambiguous, cyclic, omitted or budget-exhausted evidence cannot produce a success. Preserve existing justified recursion/termination rules; no new mutually assumed refinements.
3. **Separate logical evidence from physical checks.** Remap typed evidence through the final validation program. Erase logical proof terms after validation. For operations requiring a later check, retain a compact compile-time correspondence record through erasure and ownership, then discard it before backend emission. No runtime metadata. No successful command, verdict cache entry or object publication for an affected program until all its required checks agree.
4. **Protect old programs.** If explicit refinement or forwarding cannot be proved, reject it with the failing declaration, edge or missing condition. When a program requests no new feature, do not change its dispatch or silently weaken an existing check. Fix any independently reproduced baseline defect separately. No performance budget increases or unreviewed trusted assumptions.

## Delivery map

There are **28 review units**. Unit 1 splits into 1a (controls) and 1b (owner resolution), and 10c splits into 10c.1 (isolated experiment) and 10c.2 (generalization). Each ships with tests for its own boundary. Internal fixtures do not enable user syntax. The experiment must not leak a second production ABI or an alternate validation path.

| Order | What it enables |
|---|---|
| 1a → 1b → 2 | Pin the previous behavior, resolve any confirmed owner lookup defect separately, and establish typed roots. |
| 2 → 10a → 10b → 10c.1 | Early representation track. Exercise a fixed test program through real code generation. Stop for a measured go/no-go decision **before generalization**. No dependency on the new public refinement syntax, forwarding or library impls. |
| 2 → 3a → 3b → 4a → 4b → 5 → 6a → 6b → 6c | Independent language track. Gate affected native builds in 3a and evidence reuse until 4a. Serialize edits to shared codecs and recheck the combined tree. |
| After 6c: 7a → 7b and independently 8 → 9a → 9b → 9c | Erased dispatch on the current layout and actual-call forwarding. The 9b tests stay internal. |
| 10c.1 passed + 4a + 7b → 10c.2 → 10d → 10e | Generalize storage, verify reachability and termination, then lower symbolic table projection on the new ABI. |
| 10a + 5 + 6a → 10f | Shared predicate evaluation, overlap and executable selection. No adoption. |
| 10e + 10f + 9c → 10g → 10h | Check library bodies in isolation, then switch owned conversions and verify the mixed transition. |
| 10h → 11a → 11b | Verify generic carrier origins and both borrowed families; retire remaining interception. |

The native path stays closed for affected dependency closures until 4a's native checks are complete. Later evidence kinds default to unsupported on every path without a matching consumer. A new kind cannot silently inherit an older receipt format.

### 1a · Pin behavior before changing the resolver

**Files:** `tests/corpus/{traits,subtraits,convert,trait_objects}.tests`, `LANGUAGE.md`.

- [ ] Compare direct and generic `From`/`Into`, dot and qualified calls, a replacing factory, same-typed source pairs, mutable views and owned moves. Distinguish parser rejection, selection failure, move error and failed proof. Record the actual provider as well as the output. Test reflexive `From`, dynamic identity and strict upcast separately.
- [ ] Keep existing positive pure relations and base-only proof refusals. Add a second allocating implementation without editing the generic wrapper. Record any change in the outcome. Commit stable baseline controls, not permanent failures for features this plan intends to support.
- [ ] Record selected provider, input/output type, origin, entry-state facts and emitted operation for identity, proper upcast and unrelated wrapper conversions. Run standalone and packaged fixtures separately: their orphan checks can differ. Include an unrelated user conversion reached through a bound, same-pair `Into` and `From` with different results and a `From`-only bridge. Preserve each observed verdict rather than assuming all forms are legal.

- [ ] Add the `Producer` example in both method orders, with two payloads whose implementations agree on `count` but differ on `Out`. Pin the current `Tag` implication and physical failure separately. Compare direct weak construction, stronger construction and visible slots, including existing legal identity/parent upcasts. Do not commit a permanent negative for the intended new conversion.
- [ ] Include `d.into(7)` on a payload declaring `fn into(self: &Self, n: Int) -> Int`, and a user conversion replacing a payload when forgetting `Out = Int`. Compare standalone and package orphan decisions, expected-result dot calls, qualified `From` and generic bounds. Record actual acceptance, target identity and results rather than labeling a source prediction a regression.

### 1b · Resolve the exact owner of an inherited associated type

**Files:** `lib/elaborate/{traitresolve,traits,statenorm,dyn,dynbase,dynref}.tersus`, `tests/corpus/{multi_impl,dyn_phase2_interface_plumbing,trait_objects,lib_modules}.tests`.

```tersus
trait Op<X> { type Out; };
trait B: Op<Bool> { };
trait D: Op<Int, Out = Int> + B { };
```

- [ ] Start with a payload implementing both `Op<Int, Out = Int>` and `Op<Bool, Out = Bool>` and the required supertraits. Test both supertrait orders, both impl orders, a concrete hierarchy, abstract `K: Op<Int, Out = Int>, K: B` and a separate client. If syntax or ambiguity rejects the fixture earlier, record that stage and isolate the owner query internally. Do not claim a reproduced false positive from an unrelated rejection.
- [ ] `D` implies `B`, not `B<Out = Int>`. The latter would require the `Bool` instantiation's `Out` to be `Int`. The concrete payload satisfies `B<Out = Bool>` and not `B<Out = Int>`. Do not assume `D` alone knows the `Bool` result. Direct and composed derivations must agree. Repeat for membership, construction and `is`/`as` target eligibility. Keep independent cross-branch support for the same exact projection positive.
- [ ] Inspect `traitresolve.tersus:329–332,492–502,693–703,4367`. Replace first-name and empty-argument lookups for inherited projections with the destination-relative owner rule. Use the same resolution for `T: I`, `D: I`, dynamic construction, casts and later projection. If the pinned compiler already rejects the bad case correctly, keep the controls and document why, without speculative behavior changes. Isolate any confirmed correction in this unit and re-establish the differential baseline. Unresolved or genuinely conflicting owners must be diagnosed, never chosen by order.

### 2 · Parse overrides and identify roots

**Files:** `lib/parser/syntax/decls.tersus`, `lib/parser/format/headers.tersus`, `lib/data/{ast/ast,arena/arena,reader/reader}.tersus`, `lib/elaborate/{rewrite,traits,exports,lower/loweriface}.tersus`, `lib/mir/full/{equality,records,write}.tersus`, `lib/mir/link/merge.tersus`, `tests/integration/{hrtb_ast_codec,native_interfaces}.tersus`, `AST_DATA.md`.

- [ ] Parse `fn override compute` contextually. Preserve `fn override(` as an ordinary name. Store `AstTraitFn.isOverride` outside ordinary required-method and slot collections after parsing. No body on a trait-level override. Allow the body in an impl subject to 5. Reject unknown roots, incompatible substitutions and genuinely ambiguous roots. Keep marked declarations disabled outside internal checks until 3b.
- [ ] Retain declaration-level cycle checking (`traits.tersus:1633–1651,2148–2170`): `A<T> → B<List<T>> → A<List<List<T>>>` never repeats an instantiated key. Separately deduplicate instantiated paths with associated type/constant equalities. Traverse explicit and `where Self:` supers without the 16-level truncation of `collectSuperFns`.
- [ ] Keep equality constraints in the view, not in the root key. Round-trip a bound and unbound spelling of the same `Producer::count`, and distinguish `Op<Int>` from `Op<Bool>`. Preserve enough substitutions to regroup roots later; do not infer overriding from matching after specialization.
- [ ] Round-trip text, binary, formatter, relocation, compaction and duplicate equality. Flip only the override bit, then the ghost/default bits; inspect values directly. Reject malformed/truncated records and conflicting remapped relationships. Test a deep chain, a diamond, unrelated same-name methods and two packages with colliding local IDs. Apply these checks to every new proof-bearing record.

### 3a · Account for every proof, including the bodies

**Files:** `lib/data/defs/defs.tersus`, `lib/mir/copies/{worklist,calls,finish,ghostelision,termination}.tersus`, `lib/mir/encode/{program,calls,contracts}.tersus`, `tests/integration/mir_passes_and_cli.tersus`, `compiler/{validate,libbuild,nativeabi/obligations}.tersus`, `tests/integration/native_lib_build.tersus`.

- [ ] Build the required set independently of the emitted proof list, before use-driven pruning. Include implementation and default bodies, generic theorems and bound discharge, declaration implications, implementation certificates and later forwarding/table obligations. Keep the ordinary companion index separate. The single-check index and ghost elision are not sufficient (`defs.tersus:1407–1419`, `copies/ghostelision.tersus:525–560,706–709`).
- [ ] Track pending, proven and rejected states. Record dependencies when facts are used, including via helper bodies, aliases, ghost definitions and elided wrappers. Reject self-supporting cycles through pending evidence. Reconcile the required IDs with validated results, including precise theorem/substitution coverage, on fresh and cached paths. Reject a missing, conflicting or mismatched result before success. Do not classify an unused declaration as proven because it has no runtime call.
- [ ] A validated frame or successful batch is a local result, never proof of its dependency closure. Rebuild and check that closure even after partial cache hits (`compiler/validate.tersus:1007–1015,1387–1390`). Split a mutually supporting body and certificate across batches, fail a third batch, then retry warm with that third failure fixed. Reject the cycle. Accept independently justified decreasing recursion.
- [ ] Until 4a, explicitly refuse `lib-build` if any exported or private dependency uses new evidence or if the closure cannot be determined. Check before pruning, including generic providers behind scalar exports. Leave unaffected native builds unchanged. Remove one of two required sibling results without changing the export name; a native object must not be published.
- [ ] Use an **internal** fixture now: reverse two checks of one target, drop one, change one key and create a body → generic helper → bound certificate → body cycle. Require identical rejection in either order and acceptance of an independent acyclic chain. Exercise source syntax in 4b, not here.

### 3b · Verify each declaration edge, effects and entry observations

**Files:** `lib/elaborate/{traits,implchecking,traitimplhead,traitimpls,checkfn,core,proofs,checkghost,refs,expcalls,templates}.tersus`, `lib/mir/encode/{program,contracts,analysis,calls}.tersus`, `tests/corpus/{traits,subtraits,ghost_trait_methods,drop_capability,stdlib_nondrop}.tests`, `lib/mir/encode/references.tersus`.

- [ ] Use a proof-only edge check, not a runtime wrapper that reborrows every argument wholesale. Under parent static and ordered input obligations, prove the child's inputs, introduce only the child's declared outputs about one result/post-state, and prove the parent's outputs. Validate well-definedness in declaration order. Preserve binder hygiene. Check even unused declarations. Do not let an impl body supply a missing output clause.
- [ ] Check caller-visible `define` exports as part of substitution. Under the parent domain prove the original type and value survive. Use `define lim = 10` vs `define lim = 5` with correspondingly narrower output bounds: the logical implication can pass while the export changes. Reject the changed and missing export, accept a provably equal definition. Test with an older caller binding of `lim` so omission cannot silently reveal it. Apply to child and implementation edges being certified for the new feature, not retroactively to unrelated programs. Guarded sibling exports follow 6b–6c. If two views preserve the same inherited export with provably equal values, expose it once on the original domain; an unrelated collision cannot silently hide it. Reject an irreconcilable inherited export.
- [ ] Independently verify the child's full-domain definedness, including output helpers, arithmetic and dependent definitions. Do not use a skipped trait stub or an assumption-mode `define` as proof (`encode/program.tersus:486`, `encode/contracts.tersus:1490–1497`). Test an unused `x >= 0` override of `x > 0` with `10 / x >= 0` in its outputs. Reject it and accept the guarded `x > 0 => 10 / x >= 0`. Use a synthetic implementation edge for the exact `Signal` split and modulo proof before adopting the source form in 5.
- [ ] Compare receiver, signature, normalized type/lifetime bounds, method `where`, `?Drop`, default requirements, associated equalities, ghost/async parity and termination. Map write footprints by argument position, field path and held pointee at the edge and at the actual call. Omitted `writes` includes mutable holders as appropriate. A whole `&mut p` argument is not automatically a write of all `p`; absence of a field from `writes` is not a proof of frame equality.
- [ ] Input facts constrain only entry. Accept `return > 0; 100 / return >= 0` and the ordered `Sequence::getMut` contract (`lib/std/ops/ops.tersus:38–40`); reject the reversed order when the prerequisite is absent. From input `*p > 0` with mutable `p`, permit division by `old(*p)` but not an unconstrained exit `*p`. Do not use assumption mode to skip a definedness check.
- [ ] Compare effective result origins after parent instantiation. Distinguish unknown, inferred and restricted sets. Require carrier evidence for new `from self` or `from value` restrictions. Give every consumed parameter observed by a ghost query (`self`, `value`, `x`) an immutable entry binding in declaration, body and call encoding. Use explicit `old` for preservation on any possibly mutable holder. Reject a bare post-state observation as entry evidence. Keep ordinary post-state references unchanged; no usable copy or borrow of moved data.
- [ ] Accept the `EvenCompute` declaration and equal `writes(p.x)` on both sides. Reject stronger inputs, missing/weaker outputs, `p.y`, unrestricted writes, new origins and a linear receiver relying on a default that needs `Self: Drop`. Include renamed binders and the `Ticket` controls. Keep impl and call use gated.

### 4a · Bind the importer to the provider before evidence can be reused

**Files:** `lib/elaborate/{elaborate,exports,lower/loweriface,lower/lowerout}.tersus`, `lib/mir/moves/{moves,domain}.tersus`, `lib/mir/link/{merge,fused,link}.tersus`, `compiler/{pipeline,validate,proof/proof}.tersus`, `tests/integration/proof_program_cache.py`, `tests/corpus/lib_modules.tests`, `compiler/{stdcache,receipt/receipt,libbuild,nativeabi/obligations,nativeabi/store}.tersus`, `lib/mir/nativeabi/driver.tersus`, `tests/integration/{cache_and_seed_refusal,native_lib_build}.tersus`.

- [ ] Before removing imported stubs, record the exact provider identity and normalized signature, static bounds, `writes`, `from`/through-origins, default/ghost dependencies, declared contracts and effect summaries that each client relied on. An imported stub with empty contract payloads is not a provider proof (`lower/loweriface.tersus:651–663`). The move pass has already used this metadata before linking (`moves.tersus:413–431`).
- [ ] Compare consumer requirements to the defining provider before copies, pruning and every early verdict hit. Reject mismatches or invalidate and rerun dependent elaboration and moves. Verify linked obligations against the full provider, including transitive defaults. Store dependencies in hashed proof inputs, not just a trailer removed by `compiler/proof/proof.tersus:375–382`. Include typed and framed paths, whole-program and individual verdicts. Use a new cache namespace; disable reuse where completeness cannot be established. Preserve runtime copy sharing separately.
- [ ] Link an old client relying on `pick(a,b) from a` against a valid new provider returning `from b`. Reject even if both providers verify separately. Repeat with only a helper body, effect or default changed; delete a proof, swap package order and reuse a code copy with different lifetimes. Check cold/warm verdicts and cache traces. This prerequisite does not require new trait syntax.
- [ ] Bind the worker's standard-library unit key and the expected link receipt to the finished unit's proof-relevant content and generation, not just interface bytes (`compiler/stdcache.tersus:289–320`, `pipeline.tersus:1063–1088`). Reuse one worker with identical interfaces and changed private helper MIR. With verdict caching off, require the new body or rejection; repeat with caching on.
- [ ] **Native certification:** operation 12 currently receives source units for exports, a validation view for proofs and a linked program for emission (`lib/mir/nativeabi/driver.tersus:77–116`). Derive the validation view from the exact linked program being emitted. Check export projections, including contracts and private dependency identities, against that same input. Reconcile 3a's exact IDs, not frame names or origin strings. Version the ledger, digest and manifest; bind the checked program, proof receipt and emitted bytes together before atomic publication. A matching object digest alone cannot prove what program was checked.
- [ ] Exercise operation 12 internally with A's source/proofs and B's linked program (same names and signatures; a private provider returns 2 vs 3). Reject before publication, including warm builds, missing certificates and older ledgers. A matched program must pass. This tests an input invariant, not a claim that the normal CLI currently mixes units. Keep 3a's refusal until the native suite passes.

### 4b · Certify an existing implementation

**Files:** `lib/elaborate/{traitimplhead,traitimpls,implchecking,traits,traitresolve,exports}.tersus`, `lib/mir/copies/finish.tersus`, `tests/corpus/{traits,default_trait_impls,blanket_impls,impl_headers,lib_modules}.tests`, `lib/elaborate/{dyn,dynref,lower/lower,lower/lowerout}.tersus`.

- [ ] Empty impls and impls with **only child-owned items** certify. Resolve a real parent independently, including defaults, and check its own declared contract over the wider domain. A default without a parent impl does not suffice. Preserve all original parent obligations. For blanket claims prove the theorem under its declared bounds, not just the observed instances. A bounded refinement with no new methods is not an ordinary marker: handle it separately at `traitimpls.tersus:1463` without relaxing unrelated markers.
- [ ] Require typed provenance for any generated provider, including transitional owned and borrowed adapters. At creation register the defining root, implementation, wrapper kind, source/destination, owner, substitutions and operation kind. Export, remap and recheck it after lowering. Never accept a symbol hit alone (`dyn.tersus:902,1016–1019`; `dynref.tersus:1402,1517–1520`). Test a same-name user conversion producing a circle under both declaration orders and package forms. New library impls use ordinary provider records. No compiler-issued family membership.
- [ ] Check a method returning 2 against siblings promising evenness and divisibility by 3. The second must fail even unused. Reject a body trying to prove contradictory promises via a helper requiring those same pending certifications. Test an imported default, a child-only ghost query, a bounded `Box<T>` certification for `T: Show`, and `Box<NoShow>` without that evidence. Repeat both declaration orders. Keep refined calls unavailable until 6.

### 5 · Supply a direct parent implementation without competing providers

**Files:** `lib/elaborate/{rewrite,check,elaborate,traitimplhead,traitimplassoc,traitimpls,implchecking,exports,lower/loweriface}.tersus`, `lib/mir/link/{link,merge}.tersus`, `tests/corpus/{subtraits,multi_impl,blanket_impls,impl_headers,lib_modules,convert}.tests`.

- [ ] Any **inherited** method body, associated type or associated constant in the child impl signals supply. Require one unambiguous direct parent owning those items. Check the entire projected header under the parent's own signature, defaults, arity, equalities, bounds and `where` clauses. No partial merge with an existing parent, implicit grandparent supply or synthesis of unrelated parents. Require other supers independently. Ambiguous ownership requires writing an explicit parent impl.
- [ ] Collect prospective headers separately. They can participate in conflict detection, never in discharging their own prerequisites. Recheck typed orphan/locality and coverage as for a written parent, unify overlaps (`traitimplhead.tersus:1207–1321`), and reject unconstrained parameters. Publish one canonical root provider only after verification. Export origin-bearing trait headers. At both import paths (`elaborate.tersus:931,1396`) and linking, distinguish one provider reached twice from two providers with the same key.
- [ ] **Selection boundary:** ordinary traits support supply. For the initial release, require independently selected conversion providers (explicit impls or existing checked adapters): do not project a new `Into` or `From` impl from child syntax. Use resolved protocol identity, not spelling. Certification remains available. This symmetric restriction prevents both bridge replacement and creation of a new implicit bridge. It is narrower than banning user conversions and does not apply to an unrelated trait named `Into`. Reconsider only with a separate coherence design that accounts for all providers independent of order.
- [ ] Test both `Signal` forms, parent item conflicting with an existing associated type, defaults plus non-overridden inherited item, sibling suppliers, `Parent where Self: Q` with `impl<T: Child> Q for T`, foreign roots, blanket overlap, transitive supply and a legal import diamond. Reverse sibling package order, `From` declaration order and identity cases. Test projected conversion refusal with **no** competing bridge too. Inspect the one emitted root symbol; exercise refined method syntax in 6a.

### 6a · Use one verified contract view for static and generic calls

**Files:** `lib/elaborate/{exprmethods,expcalls,traitresolve,templates,traits}.tersus`, `lib/mir/copies/{calls,transform,finish}.tersus`, `lib/mir/encode/{analysis,types,proofs,loops,calls,contracts}.tersus`, `lib/mir/validationmono/mono.tersus`, `tests/corpus/{traits,subtraits,generics,assoc_phase2,lib_modules,implication_proofs}.tests`.

- [ ] Resolve the executable once. `ResolvedContractView` binds the method root, selected provider or abstract premise, verified views and applicable substitutions. Use it for dot, qualified, eager/deferred bound, proof, ghost, loop and termination calls, including blanket remaps. Do not let a later name or argument-type match select a new proof. `4b0f9ee28` improved argument matching; it did not establish proof identity.
- [ ] Re-key operation groups after substitution without re-resolving the provider. `Zero: Conv<Int>` admits `n = 0`; `Fix<A>: Conv<A> + Zero` has a view for `Conv<A>` requiring `n > 0` and promising `return = n`. At `A = Int` the roots coincide. Unless a verified edge orders them, retain both as siblings. Stage the grouping test here; enable combined reasoning in 6b–6c. For `A = Bool`, keep the `Bool` operation distinct and reject zero on it.
- [ ] Use only static evidence available to that body. Preserve effects and termination provenance of the actual operation. No observed targets is not evidence of purity (`copies/finish.tersus:782–788`, `encode/analysis.tersus:1913–1923`). Use checked ghost constraints or a justified completeness proof; otherwise refuse the extra proof use. Include these dependencies in 4a's cache checks.
- [ ] Enable single applicable views first. Keep incomparable combinations gated. Test `probe`, all three call spellings, renamed binders, delayed inference, abstract vs concrete results, a ghost call at zero and two world-reading calls that must not be equal. Add a reader downstream of a previously unused generic. A pure control must still verify. Confirm one runtime target and no new call.

### 6b · Use ordinary proofs for siblings with established inputs

**Files:** `lib/elaborate/{traits,implchecking,refs}.tersus`, `lib/mir/encode/{contracts,calls,analysis,references}.tersus`, `lib/mir/moves/domain.tersus`, `tests/corpus/{traits,subtraits,implication_proofs}.tests`.

- [ ] First filter by static method bounds, associated types and constants. Deduplicate repeated instantiated paths. If all remaining input contracts can be discharged directly under the caller's facts, use their checked outputs together for the one invocation. No Boolean translation is needed. Preserve ordinary ordered well-definedness checks, scoped definitions, query helpers and supported quantified clauses. Never use one sibling's output to prove another's inputs.
- [ ] Static restrictions apply independently of logical guards. Expand omitted writes to all eligible update roots, resolve inferred origins and compare normalized places positionally. Intersect restrictions; an empty list must never accidentally mean unrestricted. In this release accept empty writes only when there is no update-capable argument. Reject disjoint `p.x`/`p.y` writes on mutable `p`, unsupported nested paths and incompatible `from a`/`from b`. `FnSig.writes` cannot encode explicit empty yet (`elabstate.tersus:281`, `refs.tersus:637–664`). Missing `~` is not a totality proof (`LANGUAGE.md:928`). Do not infer a frame equality from a write restriction.
- [ ] Alpha-rename each view's definitions. Export only unambiguous unconditional names; on collision keep each private, preserve the caller's binding, and diagnose attempts to use an ambiguous export. Reverse the order of `define prev = 1` and `define prev = 2`. Do not change single-contract export behavior. Test common `Sequence::getRef` preconditions and `from self`, one valid field subset, the refusals above, and both bound orders. Conditional combinations remain gated.
- [ ] Combine `EvenP: Producer<Out = Int>` and `PosP: Producer` for the same receiver. A single `Producer::count` must yield evenness and positivity, regardless of bound order. Keep the associated equality available to the checked view, not as a condition for recognizing the method. Repeat for a generic instantiation that merges roots, and reject a distinct positional argument as evidence for this call.

### 6c · Prove coverage for conditional siblings

**Files:** `lib/mir/encode/{contracts,calls,quantifiers,scalarblocks}.tersus`, `lib/validation/execution.tersus`, `tests/corpus/{subtraits,validation,define_snapshots,default_trait_impls}.tests`.

- [ ] Directly discharge as many views as possible. For the rest translate ordered scalar safety tests, comparisons, Boolean logic, checked arithmetic and nonrecursive scalar input definitions into total guards over a frozen entry. Evaluate partial expressions only under their prerequisites. Unsupported guards cause an explicit refusal of that combination, even if another view covers the call. Do not silently omit a requested view. Keep rewrites, quantified guards and conditional definitions out of this first subset, not out of ordinary contracts. Within a guarded output, substitute private pure scalar definitions capture-free and check safety in that branch. Reject other conditional output definitions. Export none into the caller.
- [ ] When no single view is proved, require the validator to establish exhaustive coverage `G₁ ∨ … ∨ Gₙ` by case splits. This is proof notation, not new source `||` syntax. For the same actual result and post-state expose `∧ᵢ (Gᵢ(entry) ⇒ Qᵢ)`. Keep checks, aliases and snapshot exports private to their branch. An omitted template, exhausted budget or scoped execution without a proof is not coverage. Do not enable this step if it needs an unreviewed validator operation.
- [ ] Make true coverage unavoidable: parent accepts exactly zero, A accepts `x >= 0`, B accepts `x <= 0`. With unconstrained `x`, allow the call, require both outputs at zero and only the relevant one otherwise. Then add `affirm x != -1;` to B. Both children still satisfy the parent at zero, but the unconstrained call must now fail because neither covers `-1`. Confirm static restrictions do not depend on which guard held.
- [ ] Parent accepts positive `x`, promises 1. A defines `1 / x`, promises 1. B accepts nonnegative `x`, promises 0 at zero and 1 otherwise. Test symbolic `x >= 0`, mutate zero to one, and give both siblings and the caller a definition named `prev`. The result at entry zero cannot be proven 1; the caller's ghost `&prev` is unchanged. Include overlapping and disjoint extensions, both orders, method-level `Show` present/absent, bad unused definitions, unsupported guard rejection and a child that fails just one parent edge.
- [ ] In the `Fix<Int>` case, zero is admitted through `Zero` but must not yield the other view's `return = n`. Repeat after import and reverse bound order. A sibling-only export must not shadow an inherited public definition on its original domain.

### 7a · Certify every reachable table and the actual target

**Files:** `lib/elaborate/{dynbase,dynref,dyn}.tersus`, `lib/mir/link/merge.tersus`, `lib/mir/encode/{program,checks,calls,specs}.tersus`, `tests/corpus/{trait_objects,dyn_phase1_representation}.tests`, `MIR.md`.

- [ ] Independently enumerate obligations from **linked table trees**, including intermediate supertables, imports and diamonds. Track concrete payload, instantiated source and projected interface, table identity and flavor (owned/borrowed), ordered path, root, slot, permitted access (shared/mutable), target and view. Do this before physical conversion deduplication. Check evidence against the final retained target after synthetic-function merging. A client without local constructors still needs valid dispatch evidence. Preserve table flavor through `asRef`, `asMut`, reborrow and upcast. Restrict visible proof views on erasure.
- [ ] For a direct monomorphic target, check its declared contract and body validity. For synthesized, default and blanket forwarding thunks, re-encode the retained **actual MIR blocks** under each alternate entry/exit contract. Check the inner call. Do not call a thunk requiring `x > 0` to prove it accepts zero. Do not add a ghost indirect wrapper or another executable function. Keep the parent field type unchanged (`dynref.tersus:203–353`; `encode/calls.tersus:2658–2701`).
- [ ] Intern the typed query key used by 7b here. For every logical query an override refers to, prove that the selected target realizes the logical observation, even if the query method itself is inherited unchanged. A `QueryId` is not that proof. Import a parent with a pure `size` operation and no contract connecting its result to a query, then introduce that dependency in a downstream child. Prove the direct and default targets separately, without rebuilding the parent or changing its ABI. Reject if the relation cannot be verified (`dynbase.tersus:539–564,1118–1138`, `dynref.tersus:301–333`).
- [ ] Use internal fixtures before activation. Construct only `DynBox<Grand>` in one module, lend a projected `DynRef<Child>` to another and remove only the intermediate certificate. Reject in both orders. Repeat with borrowed tables, `asMut` and reborrow. Swap only a thunk's inner callee for one requiring positive input. Reject even with a matching slot and signature. Test two siblings with one invalid certificate and one physical target.
- [ ] At the query's own invocation attach a proof-only observation view keyed by that realization. Check its purity and bind its return to the typed query at the receiver state. Do not encode downstream discovery in the physical parent signature. Verify `n = x.size()` permits `x.get(n - 1)` when `n > 0` through the child, including a direct target and an imported default. A missing realization must block the equality.

### 7b · Validate the erased call through writeback and returned loans

**Files:** `lib/elaborate/{dynbase,dynref,dyn,proofs}.tersus`, `lib/mir/copies/transform.tersus`, `lib/mir/encode/{calls,checks,proofs,references}.tersus`, `lib/mir/moves/{enginecalls,engineassign}.tersus`, `lib/mir/verify/{verify,intrinsics}.tersus`, `lib/mir/erase/erase.tersus`, `tests/corpus/trait_objects.tests`, `lib/mir/moves/{engine,domain}.tersus`.

- [ ] Use the `QueryId` rule in Engineering rules. Keep equalities in typing and realization evidence, not the identity of the same well-typed observation. Verify the concrete target, logical receiver, typed arguments, result, entry/exit state and method substitution. A child discovered downstream does not change a physical parent signature.
- [ ] Prove `P::val(y) = old(P::val(x))` after `P<Int, Out = Int> → P<Int>` without mutation. Repeat on plain `Producer`, directly, through a named helper and through `lift`. Use an internal equivalent in 7b; repeat on actual weakening at 10d and 10h. Keep `P<Int>` and `P<Bool>` distinct. Refuse use of a hidden method or mismatched result type even when the root matches.
- [ ] Verify the complete chain: source witness and place → immutable typed projections → checked data pointer and exact slot → invocation and destination → writeback or result-loan attachment. Use the selected view **instead of** the parent logical contract, retaining physical signature, ownership, effect and loan checks. Remap on copies and revalidate against linked proof MIR. Moves must independently check the relevant origin before granting an exception, not await a later pass. Erase proof records only after success.
- [ ] For mutable calls require a unique writeback place including field path, reborrow limit and source witness. Reject inconclusive tracing, not just mismatched roots. Write fresh state once, invalidate stale owner facts and preserve only justified identities. For `from self`, match both operands of `dynAttachSharedLoan`: actual result and same proven receiver origin with a compatible lifetime. Different projected locals can share an origin. No result support until this check is active (`moves/enginecalls.tersus:689–713`, `engineassign.tersus:493–524`).
- [ ] **No raw-result gap.** Propagate the validated receiver loan to the indirect call destination immediately. Every alias, copy, branch and downstream attachment must retain it. If immediate modeling is impossible, keep this form disabled until the checker establishes a sole consuming attachment before any observation or escape on all paths. Do not accept a matching instruction somewhere in the successor. Insert `leak = copy raw` before a correct attachment, let the attached result die, mutate the owner and read `leak`. Reject the mutation or earlier escape. Repeat with a second predecessor, and keep valid direct and projected attachments positive.
- [ ] Carry a distinct originating parameter/place, invocation and reborrow identity along both transfer paths. A shared `incomingRoot()` sentinel or an unordered set of loans is insufficient. At joins retain path correlation or reject ambiguous attachments. Test two incoming views and branches `(rawA, loanB)` / `(rawB, loanA)`, whose unioned origin sets match although each pairing is wrong. Preserve the legal cases in `trait_objects.tests:4059–4072,4418–4429`.
- [ ] Test same-signature slot swaps, projected paths, a loan attached to a different same-typed owner, `Measure<Int>` vs `Measure<Bool>`, two mutable calls whose guards flip, stale owner assertions and too-deep/ambiguous traces. Run `probe` through two implementations, then erase to base and reject zero. Compare `mir --ghost-data`, `owned` and `llvm` at equal hierarchy depth: no extra table traversal, slot, thunk, allocation, branch or call.

### 8 · Preserve ordinary relational proofs without replaying effects

**Files:** `lib/elaborate/{templates,checkghost,checkfn}.tersus`, `lib/mir/encode/{calls,proofs,contracts,program}.tersus`, `tests/corpus/{traits,convert,generics}.tests`.

- [ ] Retain `affirm return = M::m(x);` for independently repeatable, nonallocating pure calls. Check the relation through the same view as the call. Test non-dynamic arithmetic and ghost query facts, an opaque wrapper, an unrelated allocating impl, and a nonmatching blanket instantiation. Existing relational syntax must not become automatic forwarding.
- [ ] Control: a wrapper requiring positive input may expose evenness at 1 but must reject 0. A helper checked under the refined bound can explicitly allow zero. Do not rely on proof inlining depth to transmit contract evidence.

### 9a · Identify the invocation before lowering loses it

**Files:** `lib/parser/syntax/proofs.tersus`, `lib/data/{ast/ast,arena/arena,reader/reader}.tersus`, `lib/elaborate/{expr,expcalls,checkghost,templates,dyn,dynref,lower/lower,lower/lowerout,lower/loweriface}.tersus`, `tests/corpus/{convert,trait_objects}.tests`.

- [ ] Adopt the explicit postcondition `forward Into::into(x);` as the planned syntax. Resolve it as a reference to the operation actually executed, not as another call on a moved value. Capture typed provider, substitutions, argument positions and original places before inlining. Handle an ordinary call, a verified identity move and the existing inline projection block as distinct lowering forms. Verify their correspondence after specialization. A missing or changed binding is an error.
- [ ] Initial scope: one syntactic operation site on every normal return, whole result unchanged, including a whole tuple or `Option`. Permit exact moves, ordinary copies of `Copy` values and checked same-origin argument reborrows with no lifetime extension. Reject branch-specific sites, wrapping in `Some`, unproved coercions, partial replacement, arbitrary computation and ambiguous aliases. Caller loops or branches get fresh snapshots per invocation. Round-trip the descriptor internally; keep public consumption gated through 9b.

### 9b · Reconcile forwarding with ownership before publishing success

**Files:** `lib/mir/{moves/engine,moves/enginecalls,erase/erase,ownership/drops,ownership/rewrite,ownership/fused}.tersus`, `compiler/{validate,pipeline,singlefile,corpus,libbuild}.tersus`, `tests/integration/{proof_program_cache.py,mir_passes_cli_subproc.tersus}`, `compiler/{backend/erase,proofreplay}.tersus`, `lib/mir/{mono/mono,emit/fused}.tersus`, `compiler/{proofassist,nativetests}.tersus`, `tests/integration/{proof_helper.py,proofedit_overlay.tersus}`.

- [ ] Land a shared finalizer with internal fixtures. Use the emitting path's checked erasure, specialized full program, root selection and pruning policy. Carry the physical correspondence record explicitly across erasure and runtime monomorphization, not in a discarded trailer. Reconcile in `finishOwnedProgram` before an early check-only return. Run it for proof replay, `check`, corpus, package, native and emitting paths, or refuse the affected path. The current check-only helper and replay are not sufficient (`compiler/pipeline.tersus:1880–1900`, `proofreplay.tersus:51–57,211–213`, `lib/mir/emit/fused.tersus:133–177`).
- [ ] At each composed binding check **entry → invocation and invocation → return**. Predict effects conservatively before proof, then reconcile final moves, aliases, ownership drops, destination overwrites, result and origin mapping on every path. Include `scopeend` cleanup and any stronger observations available only after specialization. Unknown live generic leftovers may drop. Do not reject an owner proved transferred into the call or result. Drop the correspondence record only after reconciliation and before emission.
- [ ] **Publication boundary:** a validator result is provisional for affected programs. Run the same ownership reconciliation on `check`, corpus check-only, package, native and emitting paths, or explicitly refuse the unsupported path. No dependent success marker, reusable certificate, successful exit or object publication before reconciliation. Cache the completed receipt against the exact specialization, code, ownership policy and proof inputs. On a partial hit rerun missing checks. Current `compiler/validate.tersus:1569,1597` publishes before ownership, while `singlefile.tersus:112–128` and `corpus.tersus:220–229` can stop after erasure.
- [ ] Inject a specialization-only guard drop before the invocation, another at return, and an overwritten destination in two nested imported forwarders. Repeat with an explicit proof overlay. Require `proof`, `check`, cold and warm `llvm` and a native export to agree or explicitly refuse unsupported inputs, in both orders, without publishing stale success. Keep unrelated writes and fully transferred owners as controls.
- [ ] Audit success paths independently: `proofassist.tersus:417–439` can report `no_failure`, `nativetests.tersus:228–241` returns `nativePass`, and `singlefile.tersus:131–135` can return `mir --ghost-data` after validation. Include ordinary proof queries and replay, source proof tests, diagnostic JSON, CLI success and reusable markers. For affected programs require finalization or explicit unsupported status without a success claim. Run the same drop discrepancy cold and warm on each path. Use a scalar export with a private generic dependency for native ABI tests, not an unsupported public wrapper parameter.

### 9c · Activate actual-call forwarding

**Files:** `lib/mir/copies/{finish,transform}.tersus`, `lib/mir/encode/{calls,contracts,program}.tersus`, `lib/mir/moves/{engine,enginecalls}.tersus`, `lib/mir/ownership/{drops,rewrite,fused}.tersus`, `tests/corpus/{convert,borrow,trait_objects,stdlib_nondrop}.tests`, `DROPS.md`.

- [ ] **Before the call:** every forwarded argument and every logical observation used by forwarded inputs, guards, results or `old` terms must still denote its wrapper-entry value at invocation. Match values and relevant state, not just local IDs. Include aliases and reborrows. If the read set is abstract, preserve the full potentially observed state or reject. Permit a provably unrelated write if the wrapper's own effects allow it.
- [ ] Test `forward Echo::echo(s, x)` with a provider promising `return = x`. Reassign `x = 2` before the call; `bad(s, 1)` must not certify a result of 1. Mutate `*p` before a call referring to `old(*p)` and reject that too. Preserve a positive control that writes only to an unrelated, unobservable place.
- [ ] Bind the invocation's actual result, entry snapshots, post-state and loan mapping. Check the wrapper body under only its declared bounds. A caller substitutes the verified binding with its own eligible evidence. Compose nested bindings by capture-free substitution, with cycle detection and explicit budget errors. Check specialization-only obligations even on covered copies. No widening the wrapper domain.
- [ ] **After the call:** bind the unchanged whole result and affected outputs through the 9b checks. Do not expose any forwarded facts before both intervals and the provider proof succeed. Recheck composition through a base-only generic, a caller with a stronger bound and two independently compiled wrappers.
- [ ] Test exactly one owned move and drop, a linear `Ticket`, a three-deep forwarder, wrong argument, post-call mutation, self/mutual cycles, identity and strict inline upcasts. Give a second generic argument a destructor affecting an observed value. Reject unresolved cleanup even if another specialization is harmless. Check cached and uncached cross-package results.
- [ ] Returning the same local is not enough: reject `r = x.into(); r.inc(); return r;` when forwarding would export pre-mutation state. Check relevant pointee observations through reborrows and nested calls, not just the wrapper's address and table. Test a direct unchanged return as the positive control.

### 10a · Return a constructive derivation for every interface implication

**Files:** `lib/elaborate/{traitresolve,traits,statenorm,elabstate,templates,exports,lower/loweriface}.tersus`, `lib/parser/syntax/{decls,types}.tersus`, `lib/parser/format/headers.tersus`, `lib/data/{ast/ast,arena/arena,reader/reader}.tersus`, `tests/corpus/dyn_phase2_interface_plumbing.tests`, `tests/integration/native_interfaces.tersus`.

- [ ] Start with a differential fixture. Preserve correct `I: J` verdicts on the recorded 1b baseline, including explicit and inferred arguments, chains, diamonds, equality propagation, `where Self:`, ambiguous owners, unrelated blanket impls and imports. Add `Producer<Out = Int> → Producer` as a required logical positive and the reverse as a negative. Use no runtime tables in these tests.
- [ ] Refactor `checkInterfaceImplies`, `checkConcreteTraitImpliesWithExtras` and abstract reachability to record the derivations specified above. Check normalized identity before requiring concrete endpoints. Carry the same proof across method, function, trait and impl binders. Retain derivations for support facts from the full bound context. Recompute or check after remapping, specialization and substitution. Test reordered equalities, two distinct `Sink<X>` ancestors, transitive bounds, a depth over 16 and cycles. Never use a first-name match as a proof.
- [ ] Support interface-kinded parameters on trait declarations, preserving kind through codecs and imports. Exercise an unrelated `Tag<trait I>` implementation first. Keep new physical uses and bound-aware impls gated. Compare old and new verdicts on the baseline; an unexplained difference blocks adoption.

### 10b · Reject structurally impossible layouts before writing an emitter

**Files:** `lib/elaborate/{dynbase,dynref}.tersus`, `lib/mir/encode/checks.tersus`, `tests/corpus/{dyn_phase1_representation,dyn_phase2_interface_plumbing,trait_objects}.tests`, `tests/integration/mir_passes_cli_subproc.tersus`, `MIR.md`.

- [ ] Use an internal fixture to compare current compact layout and the proposed physical schema. Generate both maps for the same trait. Keep table emission on the old path. Put an associated-dependent method before, between and after two independent methods. Include a currently unavailable method, a marker, a parent depending on `Self::Out`, implied equalities, duplicate normalized parent declarations, diamonds and a `where Self:` parent.
- [ ] Compare ordinals, visibility, required signatures and declared parent positions for 1, 2, 4, 8 and 16 independent bindings, without constructing the powerset. Require growth by physical head and declared positions, not subsets or diamond routes. Check the same payload acquired through multiple typed views. Confirm the weak view cannot select a reserved position. Include a hidden but otherwise supported method, not just a permanently unsupported one.
- [ ] **Structural decision only:** reject an inconsistent map, a missing ABI, an ambiguous target or an unsupported weak-only construction. Record modeled positions and bounds as estimates. The existing emitter still compacts tables; no estimate from this step is a measurement of the new code. Move concrete cost, termination and address tests to 10c.1.

### 10c.1 · Run an isolated end-to-end experiment before generalizing

**Files:** `lib/elaborate/{dynbase,dynref,dyn}.tersus`, `lib/mir/{encode/checks,verify/verify,emit/values,emit/operations}.tersus`, `tests/integration/mir_passes_cli_subproc.tersus`, `tests/corpus/trait_objects.tests`, `scripts/{perf_guard,test_perf_guard}.py`.

- [ ] Implement a test-only route from one `Producer` family through typed construction, weakening, slot verification, checked erasure, actual static emission and runtime dispatch. Use the same frontend and backend as the candidate, not a mock emitter. Select the experiment only in an isolated fixture/build. Supply typed internal inputs for not-yet-public projection and use existing calls rather than 9c or 10g syntax. Do not publish production objects, issue reusable verdicts for the main compiler, or claim support for general programs.
- [ ] Compare direct weak-only, strong-only, mixed, reordered, parent/diamond and address-only `is` cases for at least two payloads. Use a hidden `make` that reaches an external dependency under a private scalar native export and another whose use could expand `Phantom<T>` into `Phantom<Phantom<T>>`. Record whether the parent accepts each. A weak-only case must not acquire that specialization solely from layout. A reachable strong use must trigger the target's normal checks. Repeat with two modules in reversed link order. Include the small `Leaf`/`Node` cycle probes from 10d in the isolated path, not just positive calls.
- [ ] Measure actual table count, filled/padded bytes, thunk and copy counts, table loads, calls, drops, allocations, IR size, compile time and peak RSS. Use the 10b scaling matrix. For a newly legal operation with no old executable, use direct construction as a cost control and label the absent before result. Compare phase inventories and counts before ratios: `perf_guard.py:884–889` skips missing phases. Add a regression where one lane loses a phase; require a failed comparison, not a green result. Keep new phases separately identified and measure their cost.
- [ ] **Go/no-go before 10c.2:** require correct execution and refusal controls, one canonical address per physical key, no eager hidden specialization, no lost termination edge, unchanged runtime wrapper size and identity-test comparison counts, no extra load/branch for pure forgetting, and unchanged repository budgets. Report static storage growth and review it explicitly. Missing measurements are not passes. If any gate fails, retain the counterexample, stop generalization and revisit the representation without narrowing `D: I`. The general non-dynamic work is independent.

### 10c.2 · Generalize canonical storage and linked slot demand

**Files:** `lib/elaborate/{dynbase,dynref,dyn,exports,lower/lowerout}.tersus`, `lib/mir/full/{equality,records,write}.tersus`, `lib/mir/{link/merge,copies/transform,emit/values,emit/operations}.tersus`, `compiler/backend/backend.tersus`, `tests/integration/{native_interfaces,mir_passes_cli_subproc}.tersus`, `lib/mir/{copies/worklist,link/fused,encode/program}.tersus`, `compiler/nativeabi/{obligations,store}.tersus`.

- [ ] Split `dynCollectSlots`'s visibility decision from layout assignment. Partition by permanently static-only, potentially dispatchable and visible. Emit a descriptor keyed by canonical declaration IDs. Keep the creator's hidden implementation facts separate from public signature information. Preserve direct super declaration ordinals despite filtering or deduplication. Resolve complete physical associated bindings from the actual implementation before selecting a target or default.
- [ ] Replace view-keyed table construction and nested duplication with a memoized graph of canonical nodes and typed static references. Keep original drop behavior and owned/borrowed distinction. Use an identity-preserving intern key, not a digest of bytes alone. Carry relocations, address significance and the schema version through separate compilation and native linking. Emit new fixtures under an isolated format version. Do not mix unversioned compact tables and new descriptors.
- [ ] Verify one canonical address for the same physical implementation across direct erasure, partial views and diamonds. Distinguish equal-byte tables of different payloads, different trait arguments and both ownership flavors. Keep `DynBox` at two runtime words and references at one; no runtime allocation or registry. Test runtime `is` positive and negative across packages in both link orders. Block cross-object use if canonical relocation or uniqueness cannot be proven.
- [ ] Generalize the slice's fixed-point worklist to the full linked program, including generated thunks, private helpers, implicit destruction and exported uses. Seed it independently of the candidate's filled fields. Key demanded positions by physical table and ordinal; keep evidence per reaching view. When a view arrives later, revisit all affected demands. Check the result against the emitted descriptors before releasing any native or cached result. Do not conflate an address-only reference with a call.
- [ ] Test modules that request different masks for the same physical key. Reverse order and try missing entries, stale masks, conflicting bodies and an address-only dependency. Prove one canonical owner supplies the complete union, or fail the link and request regeneration. Do not assume the current `private constant` in `emit/values.tersus:712–731` shares an address across objects. Re-run the 10c.1 measurements for the general implementation and remove the isolated alternate route.

### 10d · Validate each typed view, including same-address changes

**Files:** `lib/mir/encode/{checks,calls,specs,program,references}.tersus`, `lib/mir/verify/{verify,intrinsics}.tersus`, `lib/mir/{moves/enginecalls,link/merge,erase/erase,emit/operations}.tersus`, `compiler/{libbuild,nativeabi/obligations,nativeabi/store}.tersus`, `tests/corpus/trait_objects.tests`, `tests/integration/native_lib_build.tersus`, `lib/mir/{copies/termination,encode/analysis}.tersus`.

- [ ] Extend 7a's required set from physical trees to the canonical graph and reachable typed views. Independently derive required view transitions from constructors, conversion instructions and dependencies, not submitted certificates. Check each reachable physical entry once per full proof key. Share graph structure, not logical permissions. Recheck the final selected thunk, query realization, drop target and cross-unit layout identity. Bind both view descriptor and physical key into 4a receipts.
- [ ] Replace the physical `super_`-only proof in `traceDynUpcastChainInBlock` with the typed derivation and concrete realization. Check both same-pointer weakening and parent loads. No granting hidden slots through retyping, field access, forged MIR, stale view IDs or equal offsets. A `witnessTable` match checks pairing, not a subtype or stronger contract. Validate every visible call under the destination signature and static interface, including returned loans and state changes.
- [ ] **Termination and effects:** index potential slot targets by declaring operation, normalized positional arguments, physical ordinal, compatible ABI and access. Gather every concrete provider that can reach the caller's view, including same-address weakening and aliases. Include drop targets by physical flavor. A nonempty view-specific hit cannot suppress a reachable target. Incomplete sets require conservative fallback or rejection. Do not copy proof guarantees between the targets of this conservative runtime graph. Recheck cycles, divergence and world-read summaries after reachability closes (`encode/checks.tersus:1657–1672,1724–1739,2379–2388`).
- [ ] Construct `Leaf` at `Rec` and `Node` at `Rec<Out = Int>`. `Leaf.step` returns zero; `Node.step` calls `again.step(again)`. Weaken the node and invoke `weak.step(weak)`. The unproved cycle must fail with **and without** the unrelated `Leaf` entry; repeat with recursive `Drop` and both registration orders. Keep an acyclic control. Verify the parameterized and plain query preservation tests from 7b.
- [ ] Mutation tests: feed `count` the earlier `make` slot, reverse a forget step, expose an unbound result, swap a same-layout payload or a parent pointer, reuse an owned drop target in a borrowed table, and link an old descriptor with a new body. Reject each before emission. For legal conversion, confirm runtime `is` still works and proof-only `as` inserts no test. Compare direct erasure vs multi-step weakening on both branches of a diamond.

### 10e · Lower the library projection operation from `D: I`

**Files:** `lib/data/{ast/ast,intrinsics/intrinsics}.tersus`, `lib/elaborate/{builtintable,proofs,expr,dynbase,dynref,dyn,templates}.tersus`, `lib/mir/{copies/transform,mono/mono,mono/functions,encode/checks,encode/specs,verify/intrinsics,erase/erase,emit/operations}.tersus`, `tests/corpus/{trait_objects,stdlib_nondrop}.tests`.

- [ ] Add the typed primitive and wire form in a compiler-only change. Prove its generic rule by identity, checked edge, equality re-exposure/forgetting and composition. It requires the existing implication premise. Explicitly discharge each abstract premise at specialization. No path or table materialization for a bare unresolved parameter. Check the physical instruction sequence against the proof after mono; no surviving abstract path in native output.
- [ ] Verify identity, `Producer` weakening, a parent followed by forgetting, repeated weakening, and reborrow. A proof of type implication alone must not allow retagging a witness with an unrelated table. Test exactly one transfer of an owned witness via checked destructuring or the sealed consuming operation. Reject double drops, unproven origin, wrong source table and stale aliases. Preserve `?Drop` and existing `dynUpcast*` protections.
- [ ] Validate the new ABI as one versioned producer/consumer set. Certify a compiler seed able to build the adopting standard library before switching clients. Use shadow fixtures for earlier stages, not two runtime paths. Withhold user-facing conversions until their library declarations are installed.

### 10f · Resolve conditional impls without changing what implication means

**Files:** `lib/parser/syntax/{decls,types}.tersus`, `lib/parser/format/headers.tersus`, `lib/data/{ast/ast,arena/arena,reader/reader}.tersus`, `lib/elaborate/{traitimplhead,traitimpls,traitresolve,templates,elabstate,exports,lower/loweriface}.tersus`, `lib/mir/copies/{worklist,transform}.tersus`, `tests/corpus/{impl_headers,blanket_impls,convert,dyn_phase2_interface_plumbing}.tests`, `lib/mir/copies/{calls,keys,finish}.tersus`.

- [ ] Implement and round-trip the limited interface inequality constraint. Preserve it through substitution, imported headers and candidate indexing. Run overlap refutation on the actual unifier, before undoing trial state (`traitimplhead.tersus:1207–1243,1301–1318`). Normalize equality independent of source order; `D` and `I` being differently named does not establish inequality. Distinct weaker views may legitimately share a physical table.
- [ ] Use one tri-state substituted predicate evaluator in call-bound checking, impl candidate applicability, parent certification, coverage and overlap. Distinguish proved, refuted and unknown. `boundsMetOne` must not treat an interface implication as value-trait lookup (`traitresolve.tersus:782–809,4436–4447,4481–4489`). Unknown cannot grant applicability or prove disjointness. Add `Tag<D> → Tag<I>` through an empty child certification, a generic caller and an imported concrete instantiation. Reverse the implication as a negative.
- [ ] Prove the two-case partition first on non-dynamic `Tag` types. Identity and unequal but implied views must each select exactly one provider. Unrelated fully closed pairs must select no automatic provider and must still allow an independently legal user provider. Treat uncertain overlap, unresolved projections, conflicting associated equalities and incomplete searches conservatively. Test cross-package reversal, duplicate imports, canonicalized equalities, contradictory bounds and a user impl competing on an implied pair.
- [ ] Resolve abstract coverage once under complementary branch premises. Prove each branch as an ordinary provider with its own obligations. Keep `From` identity facts branch-local. Check no captured implementation depends on the certificate it establishes. Ensure no runtime dispatch for the case split. Keep this change independent of dynamic provider names and actual standard library adoption.
- [ ] Carry the proved branch into executable copying before `mir/copies/calls.tersus:1141,1192–1208,1530–1553` can erase regions or prefer a structurally matching generic over the blanket. Check the emitted callee and branch ID on identity, reordered-equivalent bindings, weakening, and nested lifetime-distinct arguments. Where only erased lifetimes differ, forbid a runtime choice that cannot be determined or shared safely. Reject a proof/target mismatch even if both return the same sample value.

### 10g · Verify ordinary library contracts on a staged standard library

**Files:** `lib/std/{dyn/dyn,core/convert}.tersus`, `lib/elaborate/{checkghost,proofs,implchecking,traitresolve,exports}.tersus`, `lib/mir/encode/{contracts,references,calls}.tersus`, `tests/corpus/{traits,convert,trait_objects,ghost_trait_methods,stdlib_nondrop}.tests`.

- [ ] Use a non-shipping test library with the candidate declarations and only one provider set enabled in the fixture. Prove `projectBox`, the generic `Into` impl, nonidentity `From`, the ordinary `DynBoxInto` and destination-side `From` certifications with zero observed instantiations. For the destination contract explicitly bind the source observation capability. Check the reflexive branch against its actual declaration and verified identity flow. Keep a non-dynamic identity negative for replacement. Do not route the helper through `.into()` recursively.
- [ ] Select qualified `Payload` methods by declaration identity before dynamic-query fallback. A provider cannot forge another type's observations. Bind entry snapshots on both `self` and `value`. Correctly emit exact provider metadata for imported impls and defaults. Require named-bound generic proofs independent of the fully specialized `lift` test.
- [ ] Implement `Payload` as an ordinary ghost trait first. The `DynBox` implementation must prove its observations equal `witnessType(self.owner)` and `witnessState(self.owner)` using existing access in `std::dyn`. Bind the destination-side family to the input's qualified observations as well. Verify the concrete equality downstream across imports. A counterfeit implementation for a local type or a same-name query on the hidden payload cannot prove a fact about a different wrapper. If that test cannot pass without extra privilege, retain the reproducer and review the missing proof rule separately. Do not add a trusted postcondition.
- [ ] Test the square example by direct conversion, a named bound and a certified base forwarder, both directions, equal interfaces and strict upcast. Check one final destruction, no upcast allocation and no runtime `is`. Preserve `?Drop` at every level. Keep same-pair explicit `Into` and fallback `From` with differing outputs as a control outside the built-in family.

### 10h · Switch owned conversions and retire the competing selector

**Files:** `lib/std/{dyn/dyn,core/convert}.tersus`, `lib/elaborate/{expr,expcalls,traitresolve,dyn,dynref,templates}.tersus`, `lib/mir/{copies/calls,opt/inline,encode/calls}.tersus`, `tests/corpus/{convert,trait_objects,lib_modules}.tests`, `LANGUAGE.md`, `MIR.md`, `lib/elaborate/exprmethods.tersus`.

- [ ] Compare the staged providers with 1a's recorded selections, accounting separately for any confirmed 1b correction. Exercise ordinary and qualified calls, `From` fallback, inferred return types, reflexive pairs, unrelated user conversions and custom converters for logically related pairs that formerly lacked physical projection. Never allow the base-bound forwarder to claim a square for a replacing factory. If a previously legal impl would conflict or select a different user body, stop before shipping, document the actual fixture and seek a compatibility decision. Do not use a silent priority exception.
- [ ] Switch owned resolution in one change: retire `dynEnsureBoxFromImpl`, the bound lookup special case, `tryDynBoxInto` and the separately called `tryDynBoxFrom` for both `DynBox::from` and `From::from` (`expr.tersus:601–615,765–773`, `dyn.tersus:831–871`). Preserve `DynBox::fromBox`, construction, casts and receiver dispatch. Require the same root provider across spellings of the same operation; `Into` and `From` retain distinct identities. Confirm identity, declared parent and equality forgetting reach the expected provider before any inline optimization.
- [ ] Suppress erased dispatch only for an applicable wrapper candidate, not a name hit (`exprmethods.tersus:429–463`). Test an erased payload method `into(self: &Self, n: Int)` through `d.into(7)` alongside zero-argument conversion. Keep its original slot, receiver mode and result. During the owned-only switch, exercise still-legacy borrowed conversions from `asRef` and `asMut` over duplicate and diamond parents. Map their paths to the versioned ordinals in the same change; if they cannot coexist, do not ship a mixed layout.
- [ ] Run `forget`, `upcast`, `lift` and a named-bound helper from another package. Assert an explicit weak result cannot call `make()` or recover `Out = Int` without a new premise, but can call `count()` and cast with a separately proven payload. Check the dynamic cast matrix and emitted addresses. No forwarding implementation or invariant may infer an extra permission from physical identity.

### 11a · Establish carrier and snapshot evidence for borrowed families

**Files:** `lib/elaborate/{checkfn,core,proofs,implchecking,dynref,refs,traitresolve,lower/loweriface}.tersus`, `lib/mir/encode/{calls,contracts,references}.tersus`, `lib/mir/moves/{enginecalls,engineassign}.tersus`, `tests/corpus/{borrow,lifetimes,lifetime_rebind,trait_objects}.tests`, `lib/std/core/convert.tersus`, `lib/mir/moves/domain.tersus`.

- [ ] Supply 3b's abstract carrier premise for `DynRef` and `DynRefMut`. Prove the permitted input place, loan path and lifetime for `from self` or `from value` in each direction. Retain them through imports, helper normalization, identity and reborrow. Do not declare all generic values reference holders. A lifetime alone cannot identify a loan. If the instantiated parent permits no such flow, reject the override.
- [ ] Verify the generic reflexive `From` body as an exact value transfer with positional origin and entry snapshot. Where the result carries the input loan, explicitly encode and verify that dependency; for noncarriers it adds no loan. Prove preservation for mutable holders from the actual identity move, not unconstrained parametricity, a bare post-state name or an unproven annotation. If this requires a contract change to the existing identity impl, revalidate all consumers and preserve `T: ?Drop` and `return === value`. Do not register a second identity provider.
- [ ] For `DynRefMut` compare both type and state to the explicit entry observation of `self` or `value` at declaration, call, import and specialized code. Test a mutating converter against both abstract and concrete inputs, short reborrows, wrong same-lifetime origin and local escape. Preserve the no-`writes` negative. Charge all pre-call cleanup to 9b. Reject a mutable cast that would widen a reborrow to the original loan.
- [ ] Propagate a certified carrier through generic helpers. For `fn keep<'a, T: DynRefMutInto<'a, Shape>>(x: T) -> DynRefMut<'a, Shape> from x`, substitute the selected bound's verified `from self` onto the actual `x` and its loan limit. Repeat for shared views and destination `from value`. Require that exact origin at every return and across imported wrappers. Reject `from y` for a second same-lifetime argument, and mutation of the original owner while the result lives. A bare `Into` bound plus `forward` alone cannot justify a generic `from x`; explicitly reject that declaration unless independent static carrier evidence establishes the flow for every admitted implementation. A specialized caller cannot retroactively supply that missing premise. This restriction does not affect owned `lift` or `D: I` conversions between known wrapper shapes.

### 11b · Adopt borrowed refinements and verify the complete feature

**Files:** `lib/std/dyn/dyn.tersus`, `lib/elaborate/{dynref,dyn,refs}.tersus`, `tests/corpus/{trait_objects,borrow,lifetimes,lifetime_rebind,lib_modules}.tests`, `tests/integration/{native_interfaces,mir_passes_cli_subproc}.tersus`, `LANGUAGE.md`, `MIR.md`, `lib/elaborate/{expr,expcalls,traitresolve}.tersus`, `lib/elaborate/{expr,exprmethods,expcalls,traitresolve}.tersus`.

- [ ] Apply the ordinary `D: I` library scheme to `DynRef` and `DynRefMut` in both directions with the original lifetime and explicit checked origin. Retire residual `dynEnsureRefUpcastImpl` synthesis and borrowed interception together with library adoption. No new layout or family-specific compiler permissions. Recheck eligible lifetime shortening separately. Through `U: From<T>` prove the identity case preserves the original loan, type and entry state. After an actual mutation retain only justified type knowledge, not the pre-mutation state.
- [ ] Remove `tryDynRefFrom`, `tryDynRefMutFrom`, `tryDynRefInto`, `tryDynRefMutInto` and legacy bound selection in sync with the corresponding providers. Preserve borrow constructors, `asRef`, `asMut` and reborrow. Repeat 10h's provider-ID and `d.into(7)` controls for both wrapper families. Recheck ownership and alias exclusions after inlining and specialization.
- [ ] Repeat the weak `Producer` example for borrowed storage, views lent from an owner and exclusive reborrows. Verify that a method returning a shared loan still prevents mutation through every alias and conversion, and that a dropped or moved owner is not accessible. Repeat comparisons and artifact-identity checks under separate compilation.
- [ ] Test diamonds, named and scoped returns, borrowed mutable upcast refusal, local escape, mutation during a returned loan, a fresh reborrow after mutation and forwarded views across packages. Repeat provider-only edits warm and cold. Keep the earlier successive-view table-proof failure and mutable-to-shared cast as baseline probes, not claimed fixes. Document the accepted and rejected forms and check full certification below.

## Verification, release and rollback

Each unit ships with its tests. Use internal fixtures on inert steps so the rejection exercises the intended invariant, not a missing parser feature. Run the affected suites on the unmodified parent and rebuilt candidate; record counts and exact failed conditions. A baseline failure is not a pass. Check code generation at equal hierarchy depth and count calls, table loads, drops and allocations, not just output values.

Run from `tersus/` on Linux, using Bash, verified pins, the assigned `BASE`, its matched `BASE_BIN` and the four IR files from one checked generation. Use the current integration runner, not an obsolete CI bucket list.

```bash
set -euo pipefail
./tersus test tests/corpus/{traits,subtraits,convert,trait_objects}.tests
./tersus validate-self
./tersus test -j 4 WRITING_TERSUS.md LANGUAGE.md PROOF_HELPER.md TESTING.md examples/README.md compiler/fixtures/README.md
python3 scripts/run_integration.py --compiler ./tersus
for k in {1..16}; do ./tersus test --shard "$k/16" tests/corpus; done
python3 scripts/perf_guard.py lint --base "$BASE" --strict-base
python3 scripts/perf_guard.py check-alloc ./tersus
TERSUS_VAL_WORKERS=4 python3 scripts/perf_guard.py ab --base-bin "$BASE_BIN" --head-bin ./tersus
TERSUS_VAL_WORKERS=4 python3 scripts/perf_guard.py ab --bootstrap --base-bin "$BASE_BIN" --head-bin ./tersus
profile_dir=$(mktemp -d)
for unit in compiler frontend emitter; do
    log="$profile_dir/$unit.log"
    mkdir -p "$profile_dir/cache-$unit"
    # Prime only validator certification. Unit verdicts must still be cold.
    env -u TERSUS_PROFILE TERSUS_CACHE_DIR="$profile_dir/cache-$unit" TERSUS_VAL_WORKERS=4 \
        ./tersus validate-self >"$profile_dir/$unit-validator.log" 2>&1
    TERSUS_CACHE_DIR="$profile_dir/cache-$unit" TERSUS_PROFILE=1 TERSUS_VAL_WORKERS=4 \
        /usr/bin/time -v ./tersus bootstrap --emit-unit "$unit" "$profile_dir/$unit.ll" 2>"$log"
    python3 scripts/perf_guard.py summarize-unit "$unit" "$log"
    python3 - "$log" <<'PY'
from pathlib import Path
from scripts.perf_guard import parse_prof_output
import sys
phases, rss = parse_prof_output(Path(sys.argv[1]).read_text())
counts = {p: phases.get(p, {}).get('count', 0) for p in ('val_encode', 'val_run')}
if set(counts.values()) != {1} or rss is None:
    raise SystemExit(f'Incomplete or aggregated unit profile: {counts}, rss={rss}')
PY
done
python3 scripts/perf_guard.py check-ir "$C_LL" "$F_LL" "$E_LL" "$COMBINED_LL"
```

- [ ] Enforce the 10c.1 A/B inventory check for each workload before interpreting regressions. Compare phase names, counts, worker lane and metric availability. Unexpected differences or unmeasured phases block a pass; record intentional differences separately with their cost and require explicit review. Run the guide examples from the current CI job alongside the focused tests. Do not use draft syntax as a runnable positive before its enabling compiler ships.
- [ ] Report fully cold startup separately from cold-unit compilation. `parse_prof_output` sums repeated phase names, so require one measured `val_encode` and `val_run` per isolated unit and recorded peak RSS. Check the `validate-self` marker, seed, worker count and absence of unit verdict reuse. Missing or repeated phases invalidate the measurement. Do not count validator self-certification as unit encoding. At this pin, `val_encode` ceilings are **60/150/120 seconds** for compiler/frontend/emitter (`bootstrap/perf_budgets.json:41–45`). Enforce the current budgets including validation run time, allocations, IR and peak RSS. No headroom is assumed.
- [ ] For 10e, 10h and 11b certify the predecessor compiler can consume all new syntax and wire forms. Cold-build the full matching standard-library cache and repeat warm. Keep CI's pinned `T1 == T0` and `R1 == R0` distinct from local convergence. Include many views of the same provider, specialization fan-out and deep diamonds. Report table count/bytes, layout padding, retained code and net change in dispatch loads separately from compile time.
- [ ] Initial certification: bootstrap successive generations, link each with its matching seed and check the pinned fixpoint including `T2 == T3`. Verify runtime convergence if runtime changes. Match hardware, affinity and worker count. No raised IR, allocation, RSS or timing limits and no structural clone helpers. Keep protocol data compact; measure rather than assuming headroom.
- [ ] Gate 3b/4b, 7b, 9c, 1b's baseline correction, 10c.1's measured decision, 10d's representation and termination proofs and both provider cutovers on independent correctness review. Before promotion require two independent correctness and code-quality reviews including a cross-family diff-only review. Re-review soundness fixes and nontrivial conflict resolutions. Follow the current Merge Train requirements for certification, rebases, matching bundles and pins; keep local verification, staging, CI and merge distinct.
- [ ] Roll back clients and provider sets in reverse order. Restore the matching table producer/consumer set, compiler, seed, layout version, native objects, standard library and verdict namespace together. Remove consumers before parser support. Cold-build the predecessor. Never let old objects masquerade as new ones, bypass verification for the transition or narrow `D: I` as a fallback.

## Completion criteria

An unrelated library can define, implement, certify, erase and forward arbitrary supported refinements. The compiler does not recognize `DynBoxInto`, `Payload` or application properties. For every accepted same-receiver interface implication between valid dynamic views, the generic conversion works through ordinary syntax with no extra public projection bound. Identity, pure forgetting, nominal paths and combinations all preserve the correct witness, permissions and runtime identity. The `Producer` and `Square` positive cases and the corresponding rejected methods, replacements, forged paths and wrong loans pass across packages and caches. No new object word, runtime search, allocation or proof check; measured static storage and compiler performance must meet the release gates. A working concrete `lift` alone does not complete this plan.
