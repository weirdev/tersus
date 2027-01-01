# Tersus Checked Metaprogramming and Conditional Compilation Master Plan

Revision 3 · December 30, 2026 · [Reviewed compiler base `a6d8dcea73`](https://github.com/weirdev/tersus/tree/a6d8dcea731c5b01bcf5eae2a4fac2ff72dd4dad) · All eight phases target `weirdev/tersus`. No compiler work is marked complete.

**Build a way to write a library that generates both an implementation and the proof steps it needs. Never give that library the authority to declare the result correct.** Start with two independently useful changes: reliable checked constants and build selection before import resolution. The first demonstration of metaprogramming is a heterogeneous record traversal whose selected code type-checks, whose expansion can be inspected, and whose wrong-but-well-typed version fails an independently written contract.

This is the governing plan. It incorporates the [original design and literature review](./metaprogramming.md), [four worked examples](./by-example.md), [second syntax review](./syntax-review.md), the workflow fixture, Revision 1 adversarial reviews, and Revision 2 adversarial reviews. Where earlier drafts disagree, use this document. All new syntax, APIs, commands and file names marked `+` are proposals. No compiler tests, performance measurements or implementation diffs are claimed here.

**What changed in Revision 3 after the five Revision 2 adversarial reviews.**
1. Added a compiler totality and trap-free certification gate (`D5c2`) before generated recipes (`D5d`/`D5f`) and codec law capabilities (`D7a1`), closing the `intrinsic::trap`/`~`/trapping-`Drop` normal-return hole.
2. Grounded Phase 7 laws in Tersus's real proof and allocator boundaries: pure ghost models bridged by executable postconditions, authoritative monotonic `Budget` accounting, pre-reserved or fallible storage for the Boolean byte law, independent suffix-rejection contracts, parse-time duplicate-key handling, total scope-then-selector specificity, and durable closed-schema baselines.
3. Closed Phase 2–3 compiler seams: forbade `cfg if` in `std`/`core` in Phase 2, pinned Phase 2's target set to `{host}`, added corpus `OPT` flags, fixed forward-reference AST arena walkers, replaced "structural dependence" with a fixed-point binder-dependence rule, routed all six async pre-registration sites through a dedicated pre-check expansion pass (`D3f`, outside the first release), and made `hashFullProgram` exhaustive.
4. Specified D5a's compiler-owned static elimination rule (rigid `V`, scoped provider evidence, fresh construction-instance and arm IDs, `?Drop` handles, ghost/runtime slot separation) and required a concrete D5f conformance witness.
5. Packaged for the Merge Train: added an explicit `Schema` column binding two-step seed splits to schema-changing diffs, split the five oversized/schema-crossing slices into landable units (`D3a1`/`D3a2`, `D3c1`–`D3c3`, `D4b1`/`D4b2`, `D5c1`/`D5c2`, `D7a1`/`D7a2`), budgeted the 5.02 MB (9.2%) `frontend.ll` IR headroom explicitly, reserved the `mp_*` corpus prefix, and required `scripts/run_integration.py` registration on every `+I/*` diff.

There are **47 proposed slices** across 8 phases. Original IDs stay stable; split slices carry numeric suffixes (`D3a1`/`D3a2`, `D3c1`–`D3c3`, `D4b1`/`D4b2`, `D5c1`/`D5c2`, `D7a1`/`D7a2`). Use `MP-D…` in cross-project tracking (e.g. `MP-D1a`); pre-existing corpora `d1b_selector.tests`, `d2a_partition.tests`, `phase5a_iter_foundation.tests`, and `phase6_prep.tests` belong to unrelated efforts and are out of scope.

## What ships, in what order

| Phase | User-visible result | Requires |
|---|---|---|
| 1. Checked constants | One ground computation with retained evidence in values, sizes, bounds and proofs | Current compiler; start with `D1a` array-length refusal |
| 2. Conditional compilation | A build can omit an optional dependency; the tool can check every legal configuration for `{host}` | Independent of Phase 1; share request and cache work |
| 3. Local reflection and expansion | `type(T)`, typed fields, `const for`, closed `const if`, `meta::reject`, inspectable expansions | Scalar gate from Phase 1 and build identity from Phase 2 (`D3a1` has no data dep on Phases 1–2; `D3f` async staging is optional) |
| 4. Reusable compile-time code | `meta fn`, bounded static data, private evaluation closures and imported recipes | Phases 1 and 3 |
| 5. Checked generation | `by`, totality/trap certification, typed construction and proof builders, and an independently authored product and sum library | Phases 3 and 4; `D5c2` and `D5f` gate the public API |
| 6. File-driven modules | The same checked module in memory or as reviewable formatted source | `D6a` after `D2c` and `D4d`; `D6b` uses `D5f`; saving (`D6c`) uses `D2d` |
| 7. Serialization | Fallible directional codecs, ghost-model laws, composed profiles and durable closed schemas | `D5f` (including `D5c2`) before `D7a1`; no module generator or quotation required |
| 8. Adoption and generalization | Compiler `nodeRefs`/`remapNode` visitors, typed SQL demonstration, optional scoped quotation, safe migration | Specific dependencies below; no global cutover |

**First release boundary:** Phases 1–2 and `D3a1`–`D3e` (`D3f` async staging is optional/deferred). No public AST API, arbitrary generator execution, schema parser or runtime ABI change required. **Library boundary:** Phase 5 (`D5c2` + `D5f`). **Application boundary:** Phases 6–8. These boundaries are stopping points, not permission to skip prerequisites or label later work shipped.

## Language contract

### What the programmer writes

```tersus
// package.tersus
feature accelerated: Bool = false;
input orderFlow = "spec/order.flow";
module order by flow::compile(orderFlow);
```

```tersus
// The import prefix of an application file
cfg if accelerated {
    import fast::bits { popcount };
} else {
    import app::portable { popcount };
};
```

```tersus
struct Checks { authorized: Bool, attempts: Int };

fn ready(c: &Checks) -> Bool
    [{}]
    [{
        affirm return = true => c.authorized = true;
        affirm return = true => c.attempts > 0;
        affirm c.authorized = true && c.attempts > 0 => return = true;
    }]
{
    const for field in type(Checks).fields() {
        const if field.ty = type(Bool) {
            if !field.get(c) { return false; };
        } else if field.ty = type(Int) {
            if field.get(c) <= 0 { return false; };
        } else {
            meta::reject(field, "ready supports Bool and Int");
        };
    };
    return true;
};
```

The expected body is `if !c.authorized { return false; }; if c.attempts <= 0 { return false; }; return true;`. Two runtime tests, no runtime type test. Changing `<= 0` to `< 0` must fail at `(true, 0)`. Dropping the first test must fail at `(false, 1)`. Adding a visible `note: String` must give the recipe's error at `Checks.note` and the expansion site, not a comparison error. Adding a third required Boolean must break the old sufficient condition. In the recipe-generated form (`by checks::allReady(type(Checks).product());`), replacing either `return false` with `intrinsic::trap(1)` must fail `D5c2`; the handwritten Phase 3 body is not totality-certified.

| Spelling | Binding and timing | What it does not mean |
|---|---|---|
| `cfg if p { … } else { … };` | Select whole import groups or whole declarations before name discovery. Bare names are package features. `target::arch` reads the selected target (`{host}` in Phase 2). Forbidden in `std`/`core` during Phase 2. | No program constants, host probes, mixed import/declaration arms, hidden expression fragments or skipped proof clauses. |
| `if p` / `for x in xs` | Ordinary Tersus. Both arms of an ordinary `if` are checked. Existing pack loops keep their shared-bound semantics. | A later optimizer decision never changes which operations must type-check. |
| `const if p` | Require a closed decision at expansion. Check independent code in both arms under the fixed-point dependence rule, then elaborate selected dependent operations. Expressions need a final `else`. | No runtime fallback. Ordinary `if n = 0` handles a symbolic size. |
| `const for f in xs` | Expand a bounded, finite, statically known sequence in order: record fields, then variants and checked constant ranges. Fresh iteration scopes, shared outer bindings; locals and `define`s do not escape. | Not an unrolling hint. An ordinary `for` inside a generator runs the generator loop. |
| `const fn` / `meta fn` | The former remains usable at runtime. The latter has no runtime entry, even when its inputs and result are scalars. Both use the existing evaluator. | No second programming language, native plugin or ghost-to-executable channel. |
| `affirm P;` | One existing static assertion, proved at its program point. For a required calculation, bind `const WIDTH: Int = twice(4);` and then `affirm WIDTH = 8;` in a body. | No `const affirm`. A failed proof never selects an arm. A duplicate key in an input file is a reported input error, not a failed universal proof about all files. |
| `type(T)` | Parse `T` as a type. `type(Pair<Int>).first` is an owner-specific field handle. `type(T).fields()` is a shape query. Handle `=` is resolved intrinsically as canonical identity; handle types are sealed against all impls (including `@lang("eq")`). | Do not infer whether `<` starts type arguments from a callee resolved later. Bare `Order.updated` remains value syntax. |
| `field.get(x)` | Lowered via a shared receiver loan and non-consuming projection of the original stable place, even for an owned receiver. Never triggers nominal linear discharge. Permits reads, shared reborrows, `Copy` and explicit clones; boundary captures/calls convert only via shared reborrow. | No ownership extraction, transfer of `&mut` update authority, assignment destination, implicit copy or special treatment of arbitrary `get` methods. |
| `meta::reject(anchor, message)` | A selected structural error with an authorized source location and a bounded message. It stops expansion. | No proof fact, solver feedback, arbitrary location or runtime trap. |
| `by recipe(…)` | Replaces one function/method body or a complete impl. In the marker, supplies declarations for one named module. | No hybrid impl with both `by` and a block. No invisible fallback when a handwritten method is deleted. |
| `meta::quote(expr)` / `splice(expr)` | Optional (`D8d`): construct and insert one typed expression with explicit evaluation multiplicity and order, plus an evaluate-once `let`-binding builder. Resolve by intrinsic identity. | Not string interpolation, implicit staging, a general statement macro, or a way to smuggle runtime AST into proofs. |

`cfg if` and `const if` take one final semicolon as statements. An `else if` chain inherits the original stage; conditions after a taken arm need not execute but obey that stage's syntax and lookup rules. An omitted final statement arm does nothing. A `cfg if` group belongs to a file's import prefix **if and only if every arm (including an omitted `else`) contains only imports**; a group with a declaration in any arm ends the import prefix. Reject mixed import/declaration arms and any import after a declaration group. `const for` permits `return` from the enclosing runtime function; initially reject `break`/`continue` targeting a static repetition while ordinary nested loops keep their targets.

Keep `cfg`, `meta`, `by`, `input`, `module` and `to` contextual at their grammar sites (never globally reserved in `A/keywords/keywords`). Retain existing `meta` locals, `quote(name)`, `if quote { … }`, `const` declarations, `const fn`, empty marker impls and empty built-in derives. No alternate attribute grammar. In a type handle, `.fields()` is a query, `.fields` can denote a declared field. For a variant use `type(Expr).Case.payload` with a tagged owner; require an ordinary variant check before projection. Refuse ambiguous selectors rather than depending on declaration order or capitalization.

### Exactly what a discarded branch must satisfy

| Situation | Still checked | Not performed |
|---|---|---|
| Inactive `cfg if` region in a scanned file | Guard syntax, declared feature names even in nested guards, balanced lexical structure, import-prefix purity | Resolving an absent import, parsing skipped bodies using unavailable declarations, or checking skipped proof clauses |
| Ordinary `if` in a `const fn` or `meta fn` | Both arms type-check; every statically reachable call must be eligible, applying this matrix recursively to nested `const if`/`const for` inside either arm | Evaluation of the untaken arm; proofs continue to respect ordinary path conditions |
| Discarded `const if` arm or zero-iteration `const for` | Syntax, independent lookup and typing, and known forbidden effects in static code. Check every independent subexpression, including independent arguments of a dependent call. | Instantiate a missing dependent member, evaluate its precondition, run an unselected rejection, or mint a fact from it |
| Selected static arm or iteration | Its original guard, actual operations, transitive effects, scope and access, resource limits, totality policy and residual obligations | No omission because the surrounding runtime path happens to be unreachable |

**Fixed-point binder dependence (replaces informal "structural" dependence).** Dependence is computed as a fixed point over resolved binders before dependent elaboration:
- A static expansion binder (`field`, variant witness, `const for` item) and any refinement introduced by a `const if` guard are dependent.
- Dependence propagates to any local initialized from a dependent right-hand side (`x = field.get(c); x.foo();` marks `x` and `x.foo()` dependent) and upward through enclosing calls, method invocations, and operators.
- Independent subexpressions — including independent arguments of a dependent call — remain independent and are always resolved, type-checked, and effect-audited even in a discarded arm (`const if false` still rejects `missing()`, a known I/O call, or `true + 1`).
- An independent declaration whose type is left unresolved (e.g. `let acc = [];`) and would be fixed only by a dependent use inside `const if`/`const for` requires an explicit type annotation; reject unannotated cases rather than silently defaulting via `wireDefaulted` at zero iterations.
- Locals, pattern bindings, and exported `define`s introduced inside a static arm or repetition never escape it.
- If the classifier cannot establish that an unresolved operation is dependent and discarded, reject it. Check every guard that actually decides selection (including false guards) outside assumptions introduced by its chosen arm; do not execute a later skipped guard. Repeat the matrix from an imported evaluation unit.

`meta::reject` is the surface of a typed error result, not a second assertion form. The frontend owns source positions, expansion traces and disclosure checks. A selected rejection fires even in a function with a contradictory runtime precondition; the same rejection in an omitted arm does not fire. It is not legal as a conditional runtime statement. A diagnostic from a foreign recipe cannot name a private field or reveal private paths. Missing proofs, evaluation failures, unsupported shapes and malformed inputs remain distinct errors.

### A reusable recipe is data, not a reverse lookup on an impl

```tersus
struct CartJson { };
impl Codec<Cart> for CartJson by json::record();

struct LegacyCart { };
impl Codec<Cart> for LegacyCart {
    fn encode(self: &Self, cart: &Cart, budget: &mut Budget)
        -> Result<Json, EncodeError> writes(budget) by json::encodeRecord();
    fn decode(self: &Self, input: &Json, budget: &mut Budget)
        -> Result<Cart, DecodeError> writes(budget) {
        return readLegacyCart(input, budget);
    };
};
```

```tersus
meta fn publicV1() -> json::RecordRecipe<Order> {
    order = type(Order);
    return json::record(
        on(type(vendor::OrderId)).using(IdText { }),
        on(type(Instant)).using(EpochSeconds { }),
        on(order.updated).rename("updated_at").using(UtcText { }),
        on(type(Line).quantity).rename("qty").decodeWith(IntOrLegacyDigits { }),
        on(order.rush).missing(false)
    );
};

struct PublicV1 { };
impl Codec<Order> for PublicV1 by publicV1();
```

A single adapter can implement `Codec<Order>` and `Codec<Shipment>`, and either can be handwritten. Select a member from `publicV1()`, not the adapter type. In Phase 7 use a closed plan at a declared destination, e.g. `impl Codec<Instant> for UpdatedValue by json::field(publicV1(), type(Order).updated);` with a local `UpdatedValue` adapter. A separate object-member plan owns the wire key and missing-value rules. Neither plan constructs a partial `Order`. Require a typed root when no destination establishes it. `type(Line).quantity` alone cannot identify its enclosing order. No expression quotation is needed for this use.

## Architecture and proof obligations

```text
CLI + target ({host}) + canonical package inventory + declared marker domains
  -> choose configuration, discover active inputs and project tokens
  -> reserve logical outputs before core checks; resolve producer dependency graph
  -> capture immutable bytes, run closed producers, provisionally install module declarations + producer proof roots
  -> seed importer parsing, resolve nominal headers and freeze authorized shapes
  -> dependency-ordered const/static pass: check decisions, expand bodies/proof slots, renumber arena, verify correspondence
  -> finalize body-dependent captures, async specs (D3f) and interfaces from selected bodies
  -> ordinary elaboration, unit lowering, linking and bounded copies
  -> moves/loans, validation specialization, encoding, totality gate (D5c2) and proof gates
  -> commit caches/receipts/generated files only after full validation passes
  -> erase ghosts, native specialization, ownership, optimization and emission
```

This is dependency order. Preserve the existing placement of checks performed at multiple boundaries. Because host-side validation runs after `F0` returns the package (`C/pipeline:1275–1395`), early module producers in `D6b` install declarations provisionally, attach all producer computation obligations to the consumer program as `D1c` retained proof roots, and commit no verdict, cache entry, or generated file until final host-side validation passes.

Early module producers have a separate, acyclic dependency closure and cannot inspect their consumers. Late recipes cannot introduce imports, types, impl headers, undeclared helper names, additional preconditions or replacements for declared contracts. A recipe may declare additional implementation postconditions in a typed refinement slot: freeze them before checking dependent bodies, prove them alongside every original obligation, reject circular support, and **keep refinements out of `mergeImplEnsures` (`F/traitimpls:746–747`)** so trait callers see only the trait's promised contract (unless explicitly part of interface and cache identity). New generated definitions, including internal helpers, require a reserved identity and a checked source location. Reject expansion cycles with a dependency chain.

### Three checks, with different failure modes

1. **Computation.** Retain the original typed computation and its dependency obligations, not just the answer. A shared `StaticQuery` adapter returns `Known(value, dependencies, obligations)`, `Residual(term, definedness)` or `Error(cause, span, call stack)`. Only explicitly supported symbolic contexts accept residual terms. A known value is provisional until verified. Prove the actual callee's preconditions, termination and definedness, including false guards. Prove identity of observed data, not user `Eq`. For generator control flow whose output (`BodyPlan`/`ModulePlan`) has no scalar witness, cross-check the generator on validated MIR via the reference interpreter `eval` (or verify a complete step transcript of bindings, branch conditions, and primitive results) so `consteval` control-flow bugs cannot silently misroute handles under empty destination contracts.
2. **Correspondence.** A small independent checker compares each primitive decision with original syntax, frozen declarations and actual output: selected arms and imports, ordered field identities, substitutions, scoped references, declared slots and reified literals. Check real input and residual trees modulo binder renaming, not just a log asserted by the expander. For imported types (where the importer only has `st.ctors` from the serialized interface), the provider runs the checker against its own AST and exports a generation-bound digest of ordered field identities that the importer verifies against `st.ctors`.
3. **Residual program and totality.** Re-elaborate output in the destination context and derive normal obligations from the original interface. Proof builders may propose `affirm`, lemma calls, invariants and decreasing measures; they cannot assert that a check passed. Enforce trait conformance, effects, ownership, `from` provenance, lifetime and allocator-instance identity, `Drop`, no implicit clones, permission use, ghost erasure, termination, and **totality/trap-freedom (`D5c2`)** on generated bodies and certified provider closures. The emitter consumes the checked expansion and never re-evaluates the recipe.

### Evidence must follow the value the compiler actually uses

| Boundary | Required invariant | Mutation that must fail |
|---|---|---|
| Compute → reify | A typed value has one canonical identity. Prove the original expression equals the actual reified value. Decode the use-side literal, projection or fast-path integer and compare it to that same value. | Change only `ConstInfo.valNode`, only `intVal`, swap equal-typed aggregate members, or change the repeat count while leaving its proof intact. |
| Fold → link → cache | Record a proof-only edge from every semantic use before replacing a name by a literal. Preserve it separately from executable reachability, std trimming and exports. Destructure `FullProgram` exhaustively in `hashFullProgram` (`C/pipeline:292–331`). | Keep the folded size but remove its initializer, drop a std lemma needed only by that initializer, or differ only in one retained proof root on the typed pre-encode cache. |
| Shape → expansion | Recompute expected identities and order from frozen pre-erasure declarations (and provider AST digests for imported types) in a checker independent of the expansion iterator. Compare actual arm, slots and binding tree. | Omit a field in the common derive query, reverse the iterator, or swap two same-type fields in a serialized interface. An empty contract or self-consistent preview must not hide it. |
| Generator control flow | Cross-check `BodyPlan`/`ModulePlan` generation against validated MIR `eval` (or verify a full step transcript). | Inject a `consteval` shadowing bug that swaps two equal-typed slots under an empty contract. |
| Generic proof → copy | Verify substitution, concrete callee identities, bindings and decisions before `markCovered` (and audit `M/link/merge` `isCovered` OR-ing). Reconcile before encoding. | Change a lifted target, branch or guard under a legal substitution. Revalidating the wrong but well-typed body is not a repair. |
| Normal return → totality | In generated code and certified provider closures (`D5c2`), prove every `intrinsic::trap` unreachable unless partiality is declared; refuse generated `~` and trapping `Drop` in certified cleanup paths. | Generated `Eq` or Boolean codec that satisfies all postconditions by calling `intrinsic::trap` on unequal/false inputs, or a trapping destructor during certified partial-decode cleanup. |

**Obligation lifecycle.** At each use, register a dependency edge and a required evidence ID in the owning unit before committing a substituted value. Keep the required set independent of generated initializer reachability. Carry the roots through interface import, merging, pruning, copy selection, validation specialization, encoding, pre-encode caching and verdict reuse. Compare expected IDs, actual original expressions and validated results before accepting any unit or dependent output. Missing, duplicate-with-different-data, dropped, cyclic, opaque, stale or inconclusive evidence fails. A guard cannot be proved using its selected arm, an impl it enabled, a caller assumption absent from its definition, or a self-referential postcondition. Identity includes the exact lexical equality environment; do not reuse an inner fact outside its scope. If the proof path cannot represent an obligation, refuse the new use rather than treating it as a constant.

**Generic rule.** `Pair<T>` has a known pair of fields; expand once, retain `T`, and check against declared bounds even if uncalled. Arbitrary `T` does not have a record shape. Every static decision in a generic definition must be invariant under every legal substitution (`type(Pair<T>) = type(Pair<Int>)` is unknown, not false). An unknown projected field type cannot decide a closed type guard. `D3c1`–`D3c2` and `D5c1` must carry this evidence into parent and lifted copies before coverage, audit `M/link/merge` `isCovered` merging, and reject a decision changed by substitution even when the wrong arm itself validates. Do not assume an absent trait from search failure. Expansion that depends on a concrete instantiation cannot inherit a generic coverage mark. Initially disallow late generation. Keep proof and native instance selection in agreement.

**Trust, totality, and access.** Stable inputs are the captured graph, selected target and checked interfaces. Static code cannot perform user I/O, FFI, ambient reads, raw memory, atomic or async work, or solver queries. Apply the fixed-point discarded-code matrix when establishing the transitive eligible graph. No recipe can manufacture `assume`, `axiom`, `extern`, privileged attributes, unchecked casts, validator verdicts, internal IDs, unproved `intrinsic::trap`/`unreachable`, or generated `~`. Default to no added assumptions. Check actual providers, imported helpers, ghost dependencies and concrete dispatch against the enclosing source's authorized set. Reject unknown closure. Preserve origins through erasure and report authorized assumptions **and trap sites** per configuration in `tersus assumptions` and `expand` JSON.

**Access is distinct from shape completeness.** `fields()` returns the complete authorized shape or a refusal, never just the visible prefix. The provider checks a versioned schema against every field and variant, recursively. A consumer may use a checked completeness result bound to the provider generation, durable closed-schema descriptor, and selected public view — never a list of hidden names. Adding a private field invalidates stale structural approval. A public view proves only that view. A provider theorem establishing full identity can justify an exact adapter for an opaque type without disclosing its representation. Enforce read, construct and export rights separately.

**Resource and failure policy.** Reuse current per-evaluation limits initially: 100,000 steps, depth 128, 8,192 words (`F/consteval:81–83`). Do not silently expand those limits for file inputs. Stream immutable bytes through bounded views; charge inspection, nested aggregates and compressed repetition accurately. Add deterministic counters for total work, generated nodes, nesting, instantiated bodies, input bytes, diagnostics and configuration count. Check remaining capacity with checked arithmetic *before* growing or copying. Size them from small and adversarial fixtures in each enabling diff, record hard limits and test at/over boundaries. Budget exhaustion is a named failure or incomplete family result, never false, fallback or partial output. Bound traces themselves. Prefer request-local side tables with explicit lifetime and rollback over growing copied `St`.

## Implementation map, verified on `a6d8dcea73`

Paths below are under repository root `tersus/`; `.tersus` is implicit for compiler source paths in tables. A `+` denotes a proposed new file or directory. `C` = `compiler`, `P` = `lib/parser`, `A` = `lib/data`, `F` = `lib/elaborate`, `M` = `lib/mir`, `S` = `lib/std`, `T` = `tests/corpus` (`.tests`), `I` = `tests/integration`. Test basenames with extensions under `I` are literal.

| Area | Existing anchors (`a6d8dcea73`) and implications |
|---|---|
| Ground values | `F/consteval:46–104,144–165,697–735,974–1059,1159,1404–1411`; `F/checkfn:195–329`. `Let` and `Assign` both call `ceBind` without block frames; `consteval` skips validation statements; `emitConstValProof` only witnesses scalars; `constFnDefs` needs a real body. |
| Sizes and bounds | `F/expcalls:1366–1420`, `F/proofs:1833–1865`, `F/statenorm:1037–1074,1204–1212`, `F/traits:2835–2845,3333–3338`, `F/traitimpls:763,1370–1389`, `F/exports:898`, `P/syntax/types:154–235`. Separate folding paths exist; a non-strict bound can omit an unsupported constraint. |
| Array evidence | `M/encode/composites:211–227,1174–1200`, `M/verify/intrinsics:757–764`, `M/abi/layout:351–389`, `M/emit/operations:1210–1225`. `fromList` has an unchecked `kind = 0` fallback; MIR verifier checks element compatibility only; emitter copies actual list count. |
| Capture, roots & targets | `C/capture/capture:12,105–113,652,739–759,784`, `C/cliargs:100–123,200–230`, `C/bootstrap/materialize:20–26,654–659`, `F/snapshot:14,174–178`, `F/sourceprovider:33`, `F/load:212–275,390,568,779,938–945,1243–1253,1512–1551`, `F/units:562–611`, `P/marker/marker:4–38`, `P/syntax/syntax:3841–3885`. First-match root lookup and importer-relative sibling lookup (`load:938–945`) cannot be canonical. No `--target` option exists yet. Eager `core` edges are outside `dependenciesOf`. |
| Grammar, AST & walkers | `P/syntax/{decls,stmts,syntax,proofs,types}`, `P/format/{marker,imports:209–219,headers,conditionals,statements,formatter:21–87}`, `A/keywords/keywords:4`, `C/proofedit:66–70`, `A/ast/ast:55–73,350–355,482`, `A/arena/arena:471–488`, `A/reader/reader:169–170,2395–2405`, `A/codec/codec:5352` (`proofMirVersion = "4"`), `A/defs/defs`, `F/out:73–78`, `F/closures:169,428`, `F/asyncfn:428,602`, `F/records:854`. Four arena walkers silently skip forward child refs (`r >= n`); `P/format` is a multi-pass text pipeline, not an AST printer; `A/keywords` must keep new keywords contextual. |
| Typed generation & async | `F/derive:179–260,282–472,757,850–904,1017,1084,1320`, `F/statenorm:79–126`, `F/elaborate:1112,1144,2263,2679,2813–2852,3140`, `F/check:384`, `F/traits:2504,3768`, `F/traitimpls:746–750,3662,4482`, `F/asyncfn:633,940,1052–1069`, `F/asyncspecs:708–727`, `F/asyncblocks:697,923`. `substDeriveTy` omits `RegionParam`/`LifetimeParam`; 6 async pre-registration sites scan bodies during `gatherSignatures` before local `const`s exist; `mergeImplEnsures` flows impl ensures onto `TraitCheck`. |
| Proof roots, copies & totality | `C/pipeline:292–331,384–387,1102–1255`, `C/clioutput:57–60`, `M/link/{merge:609,720–737,fused:109–135,247}`, `M/reachability/prune:1264,1420`, `M/copies/{worklist:1719,finish:383,827–886,1003}`, `M/validationmono/mono:465–478,1095`, `M/encode/{program:475–482,scalarblocks:1596–1618,calls:3388–3390}`. `hashFullProgram` hand-lists fields; `scalarblocks` accepts `trap` + `unreachable` as `ExecutionEnd::Done` without checking postconditions; `merge` ORs `isCovered`. |
| Caches, workers & runners | `C/stdcache:290–332,393–412,557–597,663`, `C/stddeps/{stddeps:169–207,index:137–163}`, `C/pipeline:824,1059,1082,1188,1284–1294`, `C/selectedcheck:401,454–469`, `C/proofbatch/proofbatch:250–267`, `C/validate:888,1453,1525–1535`, `C/corpus:185–188,263–279`, `C/proofreplay:165–180`, `C/testrunner/testrunner:8–21,179–199`, `F/load:1375–1451`, `F/units:111–121,600`, `F/libraries:111–122`, `M/link/link:140–166`, `scripts/run_integration.py`, `tests/FORMAT.md`. Three `std` caches ignore config/inputs; stateful workers are `corpus` and `proofreplay`, not one-shot `selectedcheck`; `testrunner` lacks config `OPT` fields. |
| Ownership transport & stdlib | `A/reader/reader:993–1034`, `F/wire:166,526–535,924–1009`, `F/lowerout:582–586`, `S/core/{types:225–228,ownership:9–14,33–36,55–69}`, `S/sys/{alloc:784–791,1083–1105,console:469–482}`, `S/sync/ordered:212–220`, `S/iter/iter:41–51`, `S/eq/eq:4–24,476`, `S/ops/ops:151–156`, `P/syntax/proofs:963–1033,1414–1438`. `roleFactAt` already rejects half-pairs, while stripping both names/the row falls back silently; `Result<T, E>` requires `Drop`; `alloc` exits on OOM; `Drop::drop` can trap. |

## Implementation phases

Every row is an independently reviewable Merge Train slice with unit tests and documentation updates in the same change.
- **`Schema` column** binds the mandatory two-step migration rule (`README.md:88–100`, `AGENTS.md`) to exact diffs: `none`, `AST (2-step)`, `proof-MIR (2-step)`, or `wire (2-step)`. Any non-`none` diff must either split reader-first (+seed re-pin) → writer-second or enforce an append-only tag invariant verified against the pinned seed.
- **Integration runner rule:** every diff introducing an `+I/*` file must register it in `scripts/run_integration.py` (stating manifest `.tersus` vs standalone `.py` runner) and its CI bucket in the same diff.
- **Corpus naming rule:** all new corpus files in this plan use the `mp_` prefix (`+T/mp_*`) to stay disjoint from unrelated `d1b_selector.tests`, `d2a_partition.tests`, `phase5*`, and `phase6_prep.tests`.

**Activation rule:** readers and internal builders can land behind an explicit refusal. `D1d`/`D3c1` admit only audited local scalar computations with `D1c` evidence; aggregate dependencies need `D1e` and generic/imported execution needs Phase 4. `D2a`–`D2b` stay inert until `D2c`. `D3c1`–`D3c3` reject staged async bodies until `D3f`. `D4d` enables imported execution and `meta fn` calls. `D5b` parses slots; `D5c1`–`D5c2` enforce residual checks and totality; `D5f` is the public library gate. `D6a` admits declared inputs to late recipes once `D5f` is met; `D6b` enables early virtual modules; `D6c` writes only after producer-closure invariance and candidate-overlay parity pass.

### Phase 1: Close existing evidence gaps and unify ground const evaluation

**Outcome:** a checked ground `const fn` call has the same value, refusal and dependencies in every supported context. Keep new syntax out of the first fix.

| Diff | Depends on | Schema | Main files and tests | Change and discriminating test |
|---|---|---|---|---|
| D1a | Base | none | `M/{encode/composites,verify/intrinsics,abi/layout,emit/operations}`; `T/{arrays,assoc_consts,gat}`, `I/mir_passes_and_cli.tersus` | Reproduce `F::LEN = 3` versus a two-element list. Reject malformed fixed sizes at MIR verification. Normalize a fixed size, prove exact length at the use or refuse (`kind = 0` refuses, never `ok: true`). Element compatibility alone is insufficient. Test equal and wrong lengths for literal, named const, parameter, projection and normalized GAT, plus missing binder, genuine unsized control and false proof. Audit all `arraySizeInfo` callers; compare layout and emitted length on safe positives only. |
| D1b | D1a | none | `F/{consteval,checkfn,traitimpls,elabstate}`, `+F/staticquery`; `T/{assoc_consts,assoc_phase1}` | Wrap, do not replace, `evalConstExpr`. Fix `ceBind`/block-frame shadowing (Gate 1). Return classified results and typed dependencies. Preserve actual expression, substitutions and call site for top-level, inherent and trait constants. Run current callers in parity mode. Prove a `true`-returning function called outside its input contract still fails. |
| D1c | D1b | none | `F/{checkfn,lowerout,exports}`, `M/{link/merge,link/fused,reachability/prune,copies/finish,encode/program}`, `C/{pipeline,validate,proofbatch/proofbatch,stddeps/stddeps,stddeps/index,stdcache}`; `T/assoc_consts`, `+I/static_evidence.py`, `I/mir_passes_and_cli_p2.tersus` | Register scalar evidence ID and typed provider edges before folding, including imported and unused initializers. Bind actual reification (`valNode`) and integer fast paths (`intVal`). Add explicitly retained proof roots alongside pack roots in direct and framed links, never by public export. Destructure `FullProgram` exhaustively in `hashFullProgram` (`C/pipeline:292–331`). Register `+I/static_evidence.py` (standalone `.py`) in `scripts/run_integration.py`. Exercise every evidence mutation on typed and framed paths. |
| D1d | D1c | none | `F/{expcalls,proofs,statenorm,traits,traitimpls,exports}`, `P/syntax/types`; `T/{arrays,impl_headers,assoc_consts}` | Route names, projections, array constructors, proof sizes and bound RHSs through the same typed query. Refuse unsupported non-strict equalities instead of omitting them. Add closed arithmetic and same-module calls in type sizes; canonicalize before coherence and layout. Test lexical shadowing, equal normalized headers, negative sizes, overflow, division by zero and `twice(1025)` outside its contract. |
| D1e | D1c | proof-MIR (2-step) | `F/{consteval,checkfn,proofs,traitimpls}`, `M/encode/{composites,contracts}`, `A/codec/codec`; `T/{assoc_consts,proofs,eq}` | Extend witnesses incrementally: tag and payload, each product field, length and elements/bytes, compressed repeats. Use identity where defined; if `proofMirVersion` changes, split reader-first (+seed) → writer-second. Reject new semantic uses with an unsupported transitive component. Change one byte, element or field ignored by `Eq`; every mutation must fail. |

**Three gates before widening any use:**

1. `D1b` audits `F/consteval:144–165,706–735` against elaborated bindings. Both `Let` and `Assign` currently call `ceBind`, and `AstStatement::Block` pushes no frame. Compare nested `let x = 2` shadowing `x = 1` (outer result 1) with nested assignment (outer result 2), including patterns, loops, break, continue and returns. Use resolved binder identity and restore local frames on every exit. Require const/runtime parity.
2. `D1b` checks the full eligible local call graph, including both sides of ordinary control flow. From `D3c1` onward apply the fixed-point binder-dependence matrix recursively, including inside either ordinary arm: a discarded dependent call contributes no callee edge, while its independent arguments still undergo lookup, typing and eligibility checks. Test `let acc = [];` at 0/1/2 fields (reject unannotated), `x = field.get(c); x.foo()` in a discarded arm (accept), independent `y.missing()` and forbidden I/O arguments in a discarded arm (reject), and non-escaping `define`s; repeat via an imported helper. In `D1c` reconcile each resolved provider against the selected `std` unit set (an unresolved local proof binder is not a missing provider); rebuild the untrimmed closure on incomplete evidence or refuse.
3. `D1c` and `D1e` preserve existing weak-contract calls (`T/assoc_consts:426–435` `mk()`). If modular proof is insufficient, build a bounded proof-only ground instance from the original checked body and actual arguments, retain call and termination obligations, verify the substitution against the source body, and prove its exact result with the normal validator. Keep `mk()` positive; mutate the second element and require rejection.

Tie `D1a`–`D1e` to neighboring static-generics size work, not a competing implementation. Do not add symbolic arithmetic, general symbolic `const fn` or implicit guard solving. Imported execution waits for Phase 4.

**Exit:** `./tersus test tests/corpus/arrays.tests tests/corpus/assoc_consts.tests tests/corpus/impl_headers.tests tests/corpus/proofs.tests` plus `python3 tests/integration/static_evidence.py ./tersus` on cold and warm, typed and framed paths. `D1a` may ship on its own.

### Phase 2: Make build choice part of the captured program

**Outcome:** an inactive optional module is not resolved. Every compiler entry point sees the same selected source. This phase does not call the ordinary const evaluator to discover dependencies.

| Diff | Depends on | Schema | Main files and tests | Change and discriminating test |
|---|---|---|---|---|
| D2a | Base | none | `P/{marker/marker,format/marker}`, `C/{cliargs,capture/capture,corpus,testrunner/testrunner,bootstrap/materialize}`, `F/{snapshot,wire,load}`, `tests/FORMAT.md`; `I/formatter_marker.tersus`, `+T/mp_configuration` | Separate root inventory, domain discovery and active loading. Build one canonical logical-package → root relation for CLI, generator, family enumeration and lookup; remove importer-relative sibling discovery (`F/load:938–945`) or include all reachable siblings in the inventory. Read `feature`, `require`, finite choices and `{host}` target facts; refuse `feature` in `std`/`core` markers and non-host `target::*` claims. Add `OPT feature`, `OPT package-root` (allowing missing dirs) and `OPT target` to `testrunner` and `tests/FORMAT.md`. Reject unknown assignments and competing active mappings in either argument order. |
| D2b | D2a | none | `+P/syntax/config`, `P/{lexer/lexer,syntax/syntax,format/imports,format/conditionals,format/formatter}`, `F/{load,sourceprovider,resolve,libraries}`, `C/{stddeps/index,stddeps/stddeps,singlefile}`; `T/{mp_configuration,nested_modules,lib_modules}`, `I/formatter_cli.py` | Produce one position-preserving active token view for import prefixes, probes, seeded declaration rounds, full files, re-exports, std selection and standalone/stdin. Refuse `cfg if` in `std`/`core` during Phase 2. Enforce exact import-prefix purity (all-import arms only; reject mixed import/decl arms and post-decl imports). Check guard names in skipped nested groups. Balance strings, comments and delimiters; preserve inactive tokens in formatting and verify formatter idempotence under both guard values. |
| D2c | D2b | none | `C/{compiler,pipeline,selectedcheck,validate,stdcache,proofassist,proofreplay,proofbatch/proofbatch,corpus}`, `F/{elaborate,snapshot,libraries}`, `M/{link/link,abi/selected,full/selected}`; `+I/config_matrix.py`, `I/{proof_program_cache.py,cache_and_seed_refusal.tersus,mir_passes_cli_subproc.tersus}` | Enable `--feature app::accelerated=true` and `cfg if` only with the three cache identities below. Commit F0 `data-put` (`F/libraries:111–122`), F0 std-loaded flags (`C/pipeline:1286–1289`), and E0 unit keys (`C/pipeline:1082`, `M/link/link:154–164`) only after successful status. Bind provider generation and configuration before selected-unit substitution or refuse. Register `+I/config_matrix.py` (standalone `.py`) in `scripts/run_integration.py`. Run stateful worker control through multi-case `corpus` and `proofreplay` overlays plus worker crash. |
| D2d | D2c | none | `C/{cliargs,compiler,pipeline,validate}`, `+C/configfamily`; `I/config_matrix.py`, `T/mp_configuration` | Add `check --all-configs` over `{host}` using a decision tree over actually evaluated guards (unread features do not multiply configurations; non-host `target::*` never reports green). Record exclusions, status, resolved interfaces, assumptions and failing assignment. Missing required inputs, cap exhaustion or unknown verdict mean incomplete or failed. Test two independent guarded moves that fail only together, plus 16 unread features running once. |
| D2e | D2d | none | `C/configfamily`, `F/{exports,loweriface}`; `I/config_matrix.py` | Optional stable-interface comparison: canonical signatures, effects, bounds, exported impls, contracts and promised layout, plus a separate assumptions delta. A changed private spec helper defeats identical-text equivalence. |

**One assignment, one graph.** Collapse repeated aliases only when they designate the same canonical package. Never choose a root by argv order or importer-relative directory probing. Inventory may record an unavailable optional root; do not load its body or fail on its absent marker when inactive in a single check. Because `F/load:1375–1451`, `F/units:111–121,600`, and `C/stdcache:294–304,393–412,663` ignore configuration today, Phase 2 explicitly forbids `feature`/`cfg if` in `std` and `core`; making `std` configurable later requires keying all three caches on configuration, target, and inputs. Phase 2's supported target set is `{host}` derived from `C/bootstrap/materialize:654–659`; non-host `target::*` assertions refuse or report unsupported until a target-registry diff lands.

**Three cache identities & stateful worker control.** Key (1) parsed declarations/interfaces by projected inputs and resolution environment, (2) finished executable MIR by actual unit bytes, configuration, target and dependency generations, and (3) validation evidence by resolved obligations, contracts and proof policy. A `data-use` hit is not authority for `unit-use` or a verdict. Exercise `A → failed B (nonzero exit + plausible stdout, plus crash variant) → C → A` (where A and C share interface text but differ in return values and proof deps) through the actually stateful paths: multi-case `tersus test` (`C/corpus:263–279`) and `proof edit` overlays (`C/proofreplay:165–180`), alongside disk reload and cold-run parity.

**Exit:** `./tersus test tests/corpus/mp_configuration.tests tests/corpus/nested_modules.tests tests/corpus/lib_modules.tests`; `python3 tests/integration/config_matrix.py ./tersus`. A normal `check` certifies one assignment only.

### Phase 3: Expand typed fields and closed branches before checking bodies

**Outcome:** compile `Checks` above and show precisely which field produced each operation. No user-authored code objects yet. First release ends at `D3e`; `D3f` is optional/deferred for async bodies.

| Diff | Depends on | Schema | Main files and tests | Change and discriminating test |
|---|---|---|---|---|
| D3a1 | Base (ordering-only vs Phase 1–2 seeds) | AST (2-step) | `A/{ast/ast,arena/arena,reader/reader,codec/codec}`, `F/{out,closures,asyncfn,records}`; `T/{data,patterns}` | Append-only staged AST node tags (never renumber existing node kinds), readers, arena renumbering restoring child-before-parent, and fail-closed forward-reference checks in `F/{closures:169,asyncfn:428,602,records:854}` replacing silent `r < n` skips. Converge and pin seed. Force a forward reference and require an error, not a smaller capture/spec set. |
| D3a2 | D3a1, D1c, D2c | none | `P/syntax/{syntax,stmts,types}`, `P/format/{conditionals,statements}`, `A/keywords/keywords`, `C/proofedit`; `T/{data,patterns}`, `I/{formatter_cli.py,proofedit_overlay.tersus}` | Add parser, formatter and `proofedit` handling for `type(T)`, `const if`, `const for`, and `meta::reject` behind explicit refusal. Keep new keywords out of global `A/keywords`. Round-trip nested `type(Pair<Int>)`, conditionals and loops. Protect ordinary comparisons, contextual names in proof edits and existing calls. |
| D3b | D3a2 | none | `F/{derive,records,resolve,statenorm,traits}`, `+F/reflection`, `M/validationmono/mono`; `+T/mp_reflection`, `T/{eq,generics,allocators,assoc_phase2,gat,lending_gat,drop_capability}` | Production shape query with kind-aware, capture-avoiding substitution before erasure. Require GAT/projection well-formedness (`'a: 'b`) *before* comparing normalized handles. Resolve handle `=` intrinsically and seal handle types against all impls (blocking `noPrelude` `@lang("eq")` overrides). Relax non-owning handles (`Field<Owner, V: ?Drop>`) and separate executable vs ghost slots. Bind owner, variant, ordinal, field type and distinct read/construct/export rights. |
| D3c1 | D3b, D1d | none | `+F/expand`, `F/{check,checkfn,expr,proofs,lower,closures,asyncfn}`, `M/{link/merge,copies/finish,encode/program,validationmono/mono}`; `+T/mp_static_expansion`, `T/{borrow,variadic}` | Land `+F/expand` skeleton, pre-analysis arena renumbering, fixed-point binder-dependence classifier, closed `const if` selection (Bool/Int/canonical type identity), `M/link/merge` `isCovered` audit, and pre-coverage expansion verification. Refuse staged async forms pending `D3f`. Test `let acc = []`, discarded dependent vs independent calls, non-escaping `define`, and substitution-changed arm rejection even under `[{}]`. |
| D3c2 | D3c1 | none | `F/{expand,expr,expplace,exprmethods,closures,lower}`, `M/{moves/engineassign,moves/enginecalls,copies/finish}`; `T/{mp_static_expansion,borrow,copies,closures,linear_obligations}` | Add `const for` record expansion, shared-loan `field.get(x)` lowering, and the independent pre-erasure correspondence checker. Lower `field.get(x)` as a shared receiver loan + non-consuming projection that never invokes nominal linear discharge; define explicit shared-reborrow boundary conversions for closure captures and helper calls (never pass restricted `&mut` as ordinary `&mut`). Test `W { r: &mut Int }` direct/indexed/alias/closure/generic-helper paths, `impl Ticket` inspect-and-forget (reject) vs inspect-then-redeem (accept), and reversed production shape iterator (reject). |
| D3c3 | D3c2 | none | `F/{expand,checkfn,reflection}`, `C/clioutput`; `T/mp_static_expansion` | Enable `meta::reject(anchor, message)` typed structural diagnostics with authorized spans, expansion traces and privacy redaction (no private field names/paths leaked). Test firing under a contradictory runtime precondition, silence in a discarded arm, refusal as a runtime conditional statement, and `Checks` with added `note: String`. |
| D3d | D3c3, D1e | proof-MIR (2-step) | `F/{reflection,expand,patterns,derive,proofs}`, `M/encode/{composites,contracts}`; `T/{mp_reflection,mp_static_expansion,patterns,ghost}` | Support checked finite ranges and exhaustive variant discrimination through the existing match checker. Expose narrowed payload only inside its arm. Split reader-first (+seed) if proof-MIR changes. Reject omitted, duplicated and wrong-owner arms and unhandled variants. Test empty payloads, non-`Copy` views, linear-enum inspection, recursive shapes, zero counts and structural proof clauses. Never synthesize a trap or assumption for missing coverage. |
| D3e | D3c3 | none | `C/{cliargs,compiler,proofassist,proofreplay}`, `F/{expand,lowerout}`, `+I/expand_origins.py`, `I/proof_entry_provenance.py` | Expose `tersus expand file.tersus --at line:column` and JSON: chosen guard, field, expansion, origin chain, obligations, trap sites (field reserved and reported as `unsupported` until `D5c2`) and status. Teach `proof explain` and assumptions to point back to use site and definition. Register `+I/expand_origins.py` (standalone `.py`) in `scripts/run_integration.py`. Never let a preview count as a positive verdict. |
| D3f | D3c3, D3e | none | `F/{elaborate,check,traits,traitimpls,expand,asyncfn,asyncspecs,asyncblocks,closures,lowercoroutine,exports}`; `T/{async_await,async_blocks,async_proofs,linear_obligations}` | **Optional / deferred past first release.** Add a dependency-ordered static-expansion pass between `gatherSignatures` and `checkStatements` (consts/decisions → expand async bodies → renumber → finalize `$Spec` and captures once → check bodies), routing all 6 `preRegisterAsyncFn*` sites (`elaborate:2263`, `check:384`, `traits:2504,3768`, `traitimpls:3662,4482`). Test caller placed before an async fn with local const `LIMIT`, discarded await, mutable capture refusal, live linear token across suspension, cancellation cleanup, async trait default and `by` async method. |

**Identity controls.** Decide equal, different or unknown from canonical type, size, region, allocator instance, lifetime and projection bindings **only after proving original well-formedness** (e.g. `Dual::Both<'a,'b> = &'b Int` requiring `'a: 'b` in `T/lending_gat:571–582` cannot select `true` when unsatisfied). Only a substitution-invariant result can choose an arm. For `Flip<a,b>.first: List<Int,b>`, `type(Flip<b,a>).first` equals `List<Int,a>` and is unknown against `List<Int,b>`. Test omitted allocator args inside nested `with`, `System` vs unresolved region, renamed/shadowed lending GAT binders, opaque `Money` nominal self-equality, defaulted vs overridden associated types (`T/assoc_phase2:128–154`), and explicit equality bounds.

**Borrow & linear-discharge controls.** `field.get(w)` lowers to a shared loan of the original place + non-consuming projection, never an owned field move or `&mut` transfer. For `W { r: &mut Int }`, `p = type(W).r.get(w); *p = 9;` and laundering `p` through a closure capture or generic helper taking `&mut Int` must fail, while `&*p`, reads, and mutating `w` after the last shared use succeed. Inside `impl Ticket`, `fn peek(self: Self) -> Int { return type(Ticket).id.get(self); }` without redeeming `self` must fail (no accidental linear discharge), while inspect-then-redeem succeeds. Preserve declared `from` return-loan provenance (`T/phase5a_iter_foundation:437–464,759–786`).

**Two early checks, before identity is lost.** The correspondence checker walks the frozen declaration independently before erasure; reversing the production shape iterator must fail. Before `markCovered`, check parent, lifted functions, trait targets, and `M/link/merge` `isCovered` merging against the verified expansion and substitution. Assert at `M/encode/program:478` that a missing certificate cannot take a covered-copy fast path.

**Exit (first release):** `./tersus test tests/corpus/mp_reflection.tests tests/corpus/mp_static_expansion.tests tests/corpus/borrow.tests tests/corpus/variadic.tests tests/corpus/linear_obligations.tests`; `python3 tests/integration/expand_origins.py ./tersus`. Compare selected AST, proof MIR and owned MIR to handwritten controls. No handles or type dispatch in emitted code.

### Phase 4: Run reusable, closed compile-time functions

**Outcome:** pure `meta fn` and imported `const fn` execute through the same evaluator without granting runtime access or importing private names.

| Diff | Depends on | Schema | Main files and tests | Change and discriminating test |
|---|---|---|---|---|
| D4a | D1d, D1e, D3b | none | `F/{consteval,staticquery,checkfn,templates,checkghost}`, `A/{defs/defs,intrinsics/intrinsics}`; `T/{assoc_consts,generics,ghost}` | Check actual callees and all transitive effects once by identity, recursing under the `D1b`/`D3c1` fixed-point discarded-code matrix (never demand an absent dependent target; never omit its independently forbidden arguments). Instantiate concrete generic bodies with canonical type, size, region and trait arguments. Preserve runtime `const fn` behavior. Test indirect I/O, shadowed intrinsic, missing body, user `Drop`, divergence and hidden invalid preconditions. |
| D4b1 | D4a | wire (2-step) | `A/{ast/ast,reader/reader,arena/arena,codec/codec}`, `F/{elaborate,wire}`; `T/{lib_modules,impl_headers}` | **Reader half + seed pin.** Teach interface wire v2 reader (`F/wire:166`) to accept both legacy and new evaluation-closure records, provider AST-checked ordered-field digests, and explicit present/absent ownership role tags (`A/reader/reader:1001–1006`). Pass baseline imported generic derive with weaker `Copy` bounds and required `Drop`/`Clone` providers through existing transport; verify stripping *both* role names or the whole row for a type with user `Drop` is caught once tagged. |
| D4b2 | D4b1 | wire (2-step) | `F/{exports,elaborate,loweriface,lowerout,resolve,wire}`, `C/{pipeline,stdcache,selectedcheck,stddeps/index}`; `T/{lib_modules,impl_headers}`, `+I/static_imports.py` | **Writer half.** Emit versioned evaluation closures (exact checked bodies, private deps, types, lexical bindings, contracts, assumptions, retained proof roots), provider AST-checked ordered-field digests, and tagged ownership facts. Cross-check loaded ownership rows against exported impl headers (no silent fallback to importer search on missing row). Verify `hashFullProgram` includes closures and digests. Register `+I/static_imports.py` (standalone `.py`) in `scripts/run_integration.py`. Test swapping two same-type fields in a serialized interface (must refuse), stripping both Drop names / the whole row (must refuse), same-signature helper swaps, and selected-only callees without checked closures. |
| D4c | D4a, D3c3 | none | `P/syntax/{decls,stmts}`, `P/format/headers`, `F/{checkdecls,checkfn,consteval,staticquery,reflection}`, `+F/metavalues`; `+T/mp_meta_functions` | Add contextual `meta fn`, sealed compiler-owned handles (with `?Drop` relaxed binders and intrinsic `=`), bounded static collections and propagation of `meta::reject`. Keep `meta` usable as a local. Reject runtime calls, pointer escape, raw construction, runtime promotion, trait impls on handles and ghost capture. |
| D4d | D4b2, D4c | none | `F/{metavalues,staticquery,expand,exports,elaborate}`, `C/{pipeline,validate,proofbatch/proofbatch}`; `T/mp_meta_functions`, `I/static_imports.py` | Validate ordinary algorithmic portions and preconditions over checked representations. Cross-check generator control flow producing `BodyPlan`/handles against validated MIR `eval` (or verify a full step transcript) so a `consteval` shadowing bug fails even under `[{}]`. Charge nested build operations, include private recipe dependencies in keys, reject fabricated handles, depth overflow and alias cycles. Force source and imported parity. |

**Exit:** `./tersus test tests/corpus/mp_meta_functions.tests tests/corpus/assoc_consts.tests tests/corpus/impl_headers.tests`; `python3 tests/integration/static_imports.py ./tersus`. A source-only evaluation closure is sufficient here.

### Phase 5: Generate checked method bodies, complete impls and proof steps

**Outcome:** an independent library uses only public APIs to read, construct and prove the behavior of previously unknown record and enum types, with totality/trap-free certification enforced by the compiler.

| Diff | Depends on | Schema | Main files and tests | Change and discriminating test |
|---|---|---|---|---|
| D5a | D4d, D3d | none | `+F/bodyplan`, `F/{derive,metavalues,expand,patterns}`, `+S/meta/meta`, `A/defs/defs`; `+T/mp_body_recipes` | Implement destination-indexed product/sum witnesses, compiler-owned static slot elimination (rigid `V` + scoped provider evidence + fresh construction-instance and match-arm IDs), `?Drop` non-owning handles, separate executable vs ghost slots, typed locals, exact construction slots, exhaustive match, proof clauses and explicit refinements. Demonstrate a small, fully typed imported heterogeneous construction specimen before freezing `D5a`. Reject raw IDs, cross-wired simultaneous outputs, cross-arm payload reuse, wrong-owner slots and binder escape. |
| D5b | D5a, D3e | none | `P/syntax/{decls,stmts}`, `P/format/headers`, `F/{checkdecls,checkfn,traitimpls,implchecking,loweriface,bodyplan}`; `T/{mp_body_recipes,default_trait_impls,multi_impl}` | Add `by` after a complete function/method signature and on complete impls only. Reuse explicit headers for coherence. Keep recipe refinement-slot postconditions out of `mergeImplEnsures` (`F/traitimpls:746–747`) so trait callers see only promised contracts. Require exact slot sets, retain inherited defaults, reject collisions and hybrid blocks. Test deleting a handwritten method, new trait requirement, orphan, overlap and wrong recipe kind. |
| D5c1 | D5b | proof-MIR (2-step) | `F/{bodyplan,proofs,checkghost,derive}`, `M/{link/merge,copies/finish,encode/program,encode/contracts}`, `C/{validate,proofassist}`; `T/{mp_body_recipes,ghost_trait_methods,proofs}` | Recheck composed output with `TraitCheck` and proof roots, including unused generic methods. Seal transitive assumption and effect policy. Split reader-first (+seed) if proof-MIR changes. Reject `assume false`, generated `extern`, impermissible lifetime, repeated move, overlapping loans, unsupported proof form, ghost/runtime slot mixing and wrong-goal proofs. |
| D5c2 | D5c1 | proof-MIR (2-step) | `M/encode/{scalarblocks,calls,program,contracts}`, `F/{bodyplan,checkghost}`, `C/{validate,clioutput,proofassist}`; `T/{mp_body_recipes,ghost_trait_methods,checked_arith,sync}` | **Totality & trap-free certification gate.** For generated bodies and certified provider closures (reused by `D5d`, `D5f`, `D7a1`), require every `intrinsic::trap`/`unreachable` site (`M/encode/scalarblocks:1596–1618`) to be proved unreachable unless partiality is explicitly declared, forbid generated `~` and trapping `Drop` in certified closures, carry totality summaries across imported providers, and report trap sites in `tersus assumptions` and `expand` JSON. Test trapping `Eq`, trapping `ready`, trapping Boolean codec, `~` trait impl behind a bound, and trapping `Drop` (`S/sync/ordered:215`): all must fail certification while handwritten partial code still validates normally. |
| D5d | D5c2 | none | `+S/meta/derive`, `F/{derive,reflection,bodyplan}`; `T/{mp_body_recipes,copies,eq}` | Opt-in non-recursive record `Clone` with explicit per-field calls and `return === self`. Then field-wise `Eq` with both directions between `true` and fieldwise equality (`F/derive:850–904`), ghost symmetry and transitivity. Remove one direction or substitute a trap for `return false` and require rejection. Include a coarse-`Eq` field and refuse inferred `ExactEq`. |
| D5e | D5d | none | `S/meta/derive`, `S/{eq/eq,ops/ops}`, `F/{bodyplan,derive,traits}`; `T/{eq,mp_body_recipes,stdlib_laws_traits}` | Add variants and bounded/recursive controls using existing termination rules. Generate `Hash` and `hashEq` for a test shape. For `Key { id, cache }` with equality on `id`, reject mixing an unproved cache contribution; prove a selected-`id` version using the actual contract. |
| D5f | D5c2 | none | `S/meta/meta`, `F/{bodyplan,exports,elaborate}`, `+examples/meta/composition/`, `+I/recipe_composition.py`; `T/{mp_body_recipes,lib_modules,ghost_trait_methods}` | **Public library acceptance gate.** Four-package build with no privileged hooks (no `D6`/`D7`/`D8`). Register `+I/recipe_composition.py` (standalone `.py`) in `scripts/run_integration.py`. Require imported heterogeneous traversal, bidirectional product and sum construction, an opaque adapter, an uncalled generic consumer proving a law **plus a concrete compile-time conformance witness connecting D's wrapper to C's generated impl**, imported `Drop`/`Clone` ownership-transport parity, and positional slot-swap oracles. |

**D5a public construction & static elimination contract.** The static recipe receives a sealed destination descriptor (capturing signature, mutability, `writes`, `from` clauses, bounds and authority) and an authorized shape witness — never inferred for unconstrained `T`.
- **Compiler-owned static elimination:** opening a product slot introduces a fresh rigid type `V`, the handle `Field<Owner, V>` (`V: ?Drop`), and any scoped provider evidence (`P: Provider<V>`) bound by the sealed package in one compiler-controlled form. Canonical type equality (`V = Bool`) refines `V` locally without general dependent types or rank-2 polymorphism. Evidence cannot be transplanted across independent openings.
- **Construction-instance & arm identity:** each `beginConstruct` allocates a fresh construction-instance ID and path-local initialization state; each enum match arm allocates a fresh arm ID and narrowed payload witness. Simultaneous construction of two `PairOfAmounts` outputs, or two enum arms with identical payload types, cannot cross-wire slots even when the residual program would type-check.
- **Executable vs ghost slots:** complete shapes containing ghost permissions expose ghost fields only to ghost/proof builders, never to executable projections or owned construction slots.
- **Owned construction:** reserve owned output slots, initialize each exactly once, record ownership transitions on every error path, and finish only with all required slots, accessible constructor and proved invariants. Bind every generated call to a checked declaration, not a spelling.

**Minimal imported recipe (typed builder pseudocode):**

```text
checks.allReady(shape: Product<T>) -> BodyPlan<fn(&T) -> Bool>
    b = body for the requested destination
    x = b.sharedParameter(0)
    for slot in shape.fields():
        open slot as (V, f: Field<T, V>) in this iteration
        if V is canonically Bool: b.ifFalseReturn(f.readAs(x, Bool), false)
        else if V is canonically Int: b.ifNonPositiveReturn(f.readAs(x, Int), false)
        else: reject at f, "ready supports Bool and Int"
    b.returnBool(true)
    return b.finish()
```

Before freezing `D5a`, also write and check an **imported heterogeneous construction specimen** opening an unknown `V` with scoped provider evidence `P: Provider<V>`, building a typed local of `V`, writing its matching slot, and emitting a proof clause — including a generic `Pair<U>` using only bound evidence.

**D5f release test.** Package A publishes generic traversal, construction, and proof builders. Package B defines its adapter and impl in B's owning module for an opaque `Money` living in a separate inaccessible module, validated through public getters and a fallible factory. Package C combines A and B on `{ price: Money, label: String }`, `PairOfAmounts { debit: Int, credit: Int }` (values 3 and 11 with independent expected positions), and a sum with empty and non-`Copy` payloads using a tiny typed test representation (not JSON). Package D proves an uncalled generic wrapper through the exported law **and** supplies a concrete compile-time conformance witness instantiating D's wrapper on C's actual generated provider. Remove C's law impl, hide D's bound, substitute a weaker cents-only adapter, move B's impl to a foreign module, swap `debit`/`credit` in writer alone and in both writer and reader, or omit/duplicate a slot/variant: every mutation must fail for its intended reason.

For generated all-flags proofs use `return = true => field = true` per field and one sufficient implication from all fields to success. Empty input requires `return = true`. Do not insert a runtime conjunction underneath proof equality.

**Exit:** `./tersus test tests/corpus/mp_body_recipes.tests tests/corpus/ghost_trait_methods.tests tests/corpus/eq.tests tests/corpus/copies.tests`, `./tersus assumptions examples/meta/derive.tersus` and `python3 tests/integration/recipe_composition.py ./tersus`.

### Phase 6: Build whole modules from declared files

**Outcome:** process one small file via a separately available generator, preserving the same binding and proof results whether the module is virtual or saved.

| Diff | Depends on | Schema | Main files and tests | Change and discriminating test |
|---|---|---|---|---|
| D6a | D2c, D4d | none | `P/{marker/marker,format/marker}`, `C/{capture/capture,cliargs,pipeline,stdcache}`, `F/{snapshot,sourceprovider,load}`; `I/formatter_marker.tersus`, `+I/module_generation.py` | Capture immutable named bytes with source spans and fingerprinted include edges; include declared input files in cache hashing (not `.tersus` alone). Separate discovery from active reads and input handling from body-recipe activation. Reject input/output overlap, undeclared includes, guarded `module … to` entries, aliases and cycles. Register `+I/module_generation.py` (standalone `.py`) in `scripts/run_integration.py`. Test changed bytes on a warm worker, empty and unavailable input and invalid text. |
| D6b | D6a, D5f | none | `+F/moduleplan`, `F/{load,units,sourceprovider,elaborate,resolve,bodyplan}`, `S/meta/meta`, `C/pipeline`; `+T/mp_module_recipes`, `I/module_generation.py` | Reserve logical layout before `core` validation. Compute the producer closure (inputs, generator calls, allowed imports, re-export origins, implicit prelude and eager `core` edges). Run closed producer, **provisionally install** declarations and import metadata before importer seeding, attach producer obligations as `D1c` retained proof roots, and commit verdicts/caches only after host-side validation passes. Test a producer whose precondition is false for actual input bytes (must fail virtual build and write no verdict/catalog entry), plus an implicit `core` self-cycle and its acyclic control. |
| D6c | D6b, D2d | none | `+C/generate`, `C/{compiler,cliargs,configfamily,capture/capture,singlefile,fmt,os/os}`, `P/format/formatter`, `F/{moduleplan,load,snapshot}`; `I/{module_generation.py,formatter_cli.py,config_matrix.py}` | Add a canonical AST-to-source printer whose output is a `formatSource(text, pkg)` fixed point (`P/format/formatter:74–87`). For `module order by flow::compile(orderFlow) to "order/order.tersus";`, validate `to` against directory-scan skip rules (`.`, `:`, nested markers), run the producer once per distinct projection of the **producer closure** (via `D2d`'s decision-tree enumerator, avoiding `2^k` unrelated consumer booleans), and verify candidate-overlay semantic parity. `tersus generate app --module order --check` never writes. Record exact formatted bytes as ownership; `tersus fmt` on the generated file must be a no-op; hand edits are refused; prior output is preserved on failure. |
| D6d | D6c | none | `F/moduleplan`, `C/generate`, `+examples/meta/flow/`, `I/module_generation.py`, `T/{mp_module_recipes,examples}` | Port `order.flow` (3 states, 2 events, 3 explicit rules, `default stay`) to a Tersus library using bounded parsing, enums, exhaustive match and per-cell proof clauses. Reparse printed source, compare resolved references, signatures, bodies, assumptions and contracts modulo positions/fresh IDs, then compare verdicts with virtual mode. Preserve module identity under file collapse. |

**Module identity, producer closure, and overlay.** In `D6b` reserve the whole directory and one same-stem leaf (`order/order.tersus`) in both modes before validating marker `core` entries or seeding any importer (`F/load:212–218`). Reject siblings, aliases, competing roots or inconsistent `to` paths. In `D6c` allow a saved file only when every distinct projection of the *producer closure* (normally 1, even with 16 unread consumer features) produces identical formatted output across supported `{host}` target(s); if a feature read anywhere in the producer closure changes output, refuse saved mode and require virtual generation. Consumer checks across assignments remain ordinary `D2d` family work, not a write precondition. Regeneration replaces the old leaf, directory probe, and import metadata with a fresh candidate overlay (including when no output directory exists yet) and never reuses the old saved unit's verdict.

**Exit:** `python3 tests/integration/module_generation.py ./tersus`; `./tersus test tests/corpus/mp_module_recipes.tests tests/corpus/nested_modules.tests`; `./tersus generate examples/meta/flow/app --module order --check`. No general build scripts or filesystem capability in `consteval`.

### Phase 7: Deliver a serialization library with explicit laws

**Outcome:** the same type can have default, external and versioned representations without a global impl registry. The compiler understands typed generation and totality (`D5c2`), not JSON.

**Failure channel & authoritative `Budget` (`D7a1`).** `Encoder<T: ?Drop>` borrows `&T` and returns `Result<Json, EncodeError>`. `Decoder<T>` borrows `&Json` and returns `Result<T, DecodeError>`. Both take `&mut Budget` and declare `writes(budget)`. `Codec<T>` declares both slots together, with explicit directional views (no overlapping blanket impls). Because `writes(budget)` alone does not enforce monotonicity (`LANGUAGE.md:1731–1734`), define authoritative `Budget` spending operations with explicit counter units separating **refundable nesting depth** from **cumulative work and byte charges**, exposing monotonic `old`/`new` contracts on both `Ok` and `Err`. Bound diagnostic paths inside allocation-free error structures for certified byte paths. Distinguish **logical quota exhaustion** from **physical OOM** (`S/sys/alloc:784–791` exits the process on ordinary allocation failure): the first certified byte-law fixture uses pre-reserved or genuinely fallible storage with an allocation-free bounded error, and explicitly states any environmental assumptions outside the theorem. Require a **representable sufficient budget** for every advertised value.

**Directional ownership & cleanup.** Permit `?Drop` through `Encoder<T: ?Drop>` and non-owning selection handles (`Field<Owner, V: ?Drop>`), so a borrowed `Ticket` serializes and redeems once afterward. Keep ordinary `Result<T, E>` droppable (`S/core/types:225–228`); do not widen general `Result` bounds. Separate (1) ordinary `Decoder<T: Drop>` with independently droppable staged fields, (2) certified fallible/resource-bounded decoding requiring `D5c2`-checked non-trapping `Drop` cleanup on every staged field (excluding trapping destructors like `S/sync/ordered:215`), and (3) any future direct linear decoder protocol or lending decoder (separate interface with named input lifetime and `from` origin). `fromBytes` returns no loan of its temporary tree.

**Ghost-model laws & independent parser soundness (`D7a1`–`D7a2`).** Because ghost proofs cannot invoke `&mut Budget` update methods (`LANGUAGE.md:527,2020`), export each law capability (exact round-trip, named view, canonical wire) as a **pure ghost representation relation/model** plus checked executable postconditions bridging actual `toBytes`/`fromBytes` results and `old`/`new` budgets to that model (following `S/iter/iter:41–51`), paired with `D5c2` totality evidence over the actual executable provider closure (no unproved traps, `~`, or trapping cleanup on the advertised domain). Check non-vacuous domain inclusion with boundary witnesses. Separately specify a **parser soundness contract** (consumes exactly one grammatical value plus permitted trailing whitespace and rejects malformed suffixes like `trueX`, `truefalse`, `tru`), since a round-trip theorem over the writer's image alone cannot catch suffix-ignoring parsers.

| Diff | Depends on | Schema | Main files and tests | Change and discriminating test |
|---|---|---|---|---|
| D7a1 | D5f | none | `+S/json/{json,budget,laws}`, `+T/mp_json_values`, `+T/mp_json_laws` | Define authoritative monotonic `Budget`, allocation-free bounded errors, pre-reserved/fallible byte buffer, pure ghost model + executable bridge postconditions, and the certified Boolean byte path. An uncalled generic consumer must prove the Boolean byte law from the exported capability alone (and fail on plain `Codec<T>`, on missing encoder/decoder bridge, on a trapping provider via `D5c2`, on an unrepresentable budget, and on insufficient backing storage despite ample logical budget). |
| D7a2 | D7a1 | none | `+S/json/{values,reader,writer}`, `S/json/{json,budget,laws}`; `T/{mp_json_values,mp_json_laws,drop_capability}` | Full bounded primitive JSON values, writer, and strict whole-document parser with independent suffix-rejection contract (`trueX`, `truefalse`, `tru` fail even if round-trip passes) and **parse-time duplicate-key rejection** (or entry-order preservation until logical-slot uniqueness runs, never silently overwritten in a map). Test depth at/over limit, width, escaping, overflow and `?Drop` controls. |
| D7b | D7a2, D5d | none | `+S/json/{recipe,record}`, `S/{meta/meta,json/laws}`; `+T/mp_json_records`, `T/{mp_json_laws,linear_obligations,drop_capability}` | Compose the byte law for a one-field record at an uncalled generic consumer + concrete conformance witness; removing the law or bridge must fail. Then add nested `Cart`, `List<Line>`, sums and explicit recursion limits. Test borrowed linear `Ticket`, owned first-field cleanup counter on second-field failure (exactly once), trapping-`Drop` rejection for certified laws, and nonescaping output. |
| D7c | D7b | none | `S/json/{recipe,record}`, `+S/json/selectors`, `+T/mp_json_profiles` | Validate full root first, then project by field/direction. Implement the total specificity resolution order and finite normalized residual-policy state graph below. Reject stale selectors, ties, hidden rules on the occurrence graph, duplicate/alias key collisions before decoding a second payload, wrong owner/provider, non-decreasing `next` cycles and ambiguous roots. Preserve valid rules outside a projection. |
| D7d | D7c | none | `+S/json/via`, `S/json/{recipe,laws}`, `+examples/meta/foreign/`; `T/{mp_json_profiles,lib_modules,mp_json_laws}` | Noneditable records use local adapters. Opaque `Money` uses checked getters and a fallible factory via `json::via(type(MoneyWire), toWire, tryFromWire)`. Getter-only means encode-only. Carry `D5c2` totality and model evidence through conversion adapters (never erase to bare function pointers). Reject unsupported stronger capabilities or ABI-only inference. |
| D7e | D7d | none | `S/json/{laws,record,recipe}`, `T/mp_json_laws`, `+I/codec_parity.py` | Prove advertised laws over final composed pairs and nested profiles. Require a **durable closed-schema manifest/descriptor** (stable field IDs, canonical wire names, exclusions, nested schema deps — distinct from open-schema derivation) checked against provider generation; adding a private field invalidates stale approval without leaking private names. Exactness cannot silently degrade to a view. Register `+I/codec_parity.py` (standalone `.py`) in `scripts/run_integration.py`. |

**Total recipe resolution algorithm & finite recursive state (`D7c`).**
1. Validate all typed selectors against the declared root (owners, types, key/alias collisions, reachability across both directions) before projecting. A deleted field is stale even when projecting another field. No string paths.
2. Resolve every occurrence by a total four-level order (independent of declaration order): **(a) most specific applicable occurrence scope** (e.g. `Order.archived` subtree beats global root), **(b) selector specificity within that scope** (field selector > exact type > scalar/container provider > structural default), **(c) direction** (`encode` vs `decode`), **(d) explicit decorator chain**. Compute dead/hidden rules on the resulting occurrence graph (a global rule overridden in `archived` stays live if used under `current`). Test the three-rule intersection (`global: Line.quantity`, `archived: all Int`, `archived: Line.quantity`) and each single-rule removal.
3. Compile policies into a **finite graph of normalized residual policy states** (keying recursive helpers by normalized residual state, not growing paths). `next` advances past the current decorator on the current value only; descending into a child starts at the child's scoped residual state with strictly decreasing budget. Inline finite `next` chains before checking recursive edges, or prove a checked single-integer ranking over `(depth, decorator_pos)`. Test `Order.current` vs `Order.archived` with a positional legacy grandchild: accepted only under `archived`, canonical output identical on both.
4. Keep member metadata separate from value providers: one canonical write key; read aliases map to a logical slot before duplicate/presence checks (parsed without map overwrite, so simultaneous `qty` and `quantity` fail before decoding the second payload). `missing` applies only to absence, never `null`, wrong type or overflow.

**Compatibility fixture:** `id` uses vendor text adapter; `created` uses epoch seconds; `updated` uses UTC text under `updated_at`; accept legacy `"qty":"2"` but emit `"qty":2`; absent `rush` becomes `false`; reject `rush:null`. An integer encoder plus digits-only decoder cannot earn an exact law.

For an exact byte claim, the executable bridge links the executed `toBytes`/`fromBytes` calls (with representable sufficient budgets and backing storage) to the pure ghost model, proving complete grammatical consumption and:

```tersus
affirm encoded is Result::Ok;
// Decode (encoded as Result::Ok).value with the declared decoder.
affirm r is Result::Ok;
affirm (r as Result::Ok).value === x;
```

Exact recovery checks the real payload via `===`, never `Result` `Eq`. Resetting an ignored cache must fail. A named view observes both values explicitly (cents-only cannot prove currency). Canonical-wire claims specify ordering, escaping, numeric rendering and legacy normalization.

**Exit:** `./tersus test tests/corpus/mp_json_values.tests tests/corpus/mp_json_records.tests tests/corpus/mp_json_profiles.tests tests/corpus/mp_json_laws.tests`; `python3 tests/integration/codec_parity.py ./tersus`.

### Phase 8: Prove reuse in the compiler and in external tools

**Outcome:** demonstrate that the mechanisms generalize without turning optional extensions into dependencies of earlier releases.

| Diff | Depends on | Schema | Main files and tests | Change and discriminating test |
|---|---|---|---|---|
| D8a | D5f, D3d | none | `+examples/meta/visitors/`, `A/{ast/ast,arena/arena,reader/reader}`, `+T/mp_meta_visitors`, `+I/visitor_parity.py` | Scope the first target explicitly to local **`nodeRefs` and `remapNode` equivalents** (keeping handwritten DAG traversal/list-ordering schedules until separate traversal parity is established). Remap `TupleIndex.target` but not its scalar index; swap `Range.start` and `Range.end` (same types/counts, wrong roles) and compare every named position to an independent handwritten mapping under identity and nontrivial permutations. Round-trip full arenas through the reader. Register `+I/visitor_parity.py` (standalone `.py`) in `scripts/run_integration.py`. |
| D8b | D8a, D5d and a capable seed | none | `A/{arena/arena,reader/reader}`, `F/{derive,expand}`, `S/meta/derive`, `I/{visitor_parity.py,f0_lower_arena.tersus}`, `T/{data,eq,copies}` | Migrate one walker at a time after parity, bootstrap, import-cycle and IR gates. Keep compiler recipes below their consumers and outside self-dependent imports. Built-in derives retire separately only after `D5e` and parity for recursion, variants, access, permissions, bounds and diagnostics. Keep old paths if no safe cutover exists. |
| D8c | D6a, D5f | none | `+examples/meta/sql/`, `S/meta/meta`; `+T/mp_meta_sql`, `+I/sql_snapshot.py` | Define one complete source-level query-provider destination contract (binding + row-decoding slots) and bounded literal `SELECT` dialect under `by sql::query(inputs::catalog, …)` using only format-neutral `D5` selectors. Compare against an independently authored ordered mapping (column origin, parameter slot, left-join nullability). Swap distinct same-typed columns and parameters; test non-null column made nullable by left join. Register `+I/sql_snapshot.py` (standalone `.py`) in `scripts/run_integration.py`. No JSON or compile-time DB dependency. |
| D8d | D5f and a demonstrated open-expression need | AST (2-step) | `P/syntax/{syntax,proofs}`, `F/{bodyplan,expand,metavalues,proofs,closures}`, `S/meta/meta`, `+T/mp_scoped_code` | Optional: add one-level `meta::quote(expr)` and `splice(expr)` with **explicit evaluation multiplicity and order**, plus a typed evaluate-once `let`-binding builder. Split AST reader-first (+seed) → writer-second. Distinguish proof and expression fragments; require fresh identities, declaration-site helpers, effect-compatible destinations, shared access and stable caller places. Reject escaped binders, double moves, two consuming splices of the same owner and unpreservable evaluation semantics. Reuse `D3f` async rules. Closed field codecs are not justification. |
| D8e | D4b2, D7d and checked native-interface support | wire (2-step) | `C/nativeabi/{interfaces,contract,records}`, `F/{exports,elaborate,reflection}`, `+I/shape_imports.py` | Opt-in public shape and construction descriptors bound to checked provider generation, visibility and proof policy. Test a changed private dependency with unchanged public shape and ABI (must invalidate/refuse). Register `+I/shape_imports.py` (standalone `.py`) in `scripts/run_integration.py`. Native layout, checked shape and executable recipe closure stay distinct. |
| D8f | D2d, D5e, D7e | none | `C/configfamily`, `F/{bodyplan,expand}`, `S/meta/derive`, `I/{config_matrix.py,codec_parity.py}` | Reuse proved empty/step lemmas for field folds and cache identical family obligations only when measured workloads justify it. Distinguish generic lemma reuse from cross-configuration verdict reuse: an identical field fold with a different selected provider must never inherit an earlier verdict. |

**Exit:** `./tersus test tests/corpus/mp_meta_visitors.tests tests/corpus/mp_meta_sql.tests`; `python3 tests/integration/visitor_parity.py ./tersus`; `python3 tests/integration/sql_snapshot.py ./tersus`. No mutable reflected assignment, unrestricted syntax rewriting, inferred generic specialization or arbitrary native plugins.

## Diff sequencing, independence, and IR budget

```text
Base             -> D1a -> D1b -> D1c -> {D1d, D1e}
Base             -> D2a -> D2b -> D2c -> D2d -> D2e
Base (+seed ord) -> D3a1 -> D3a2 (+D1c, D2c) -> D3b -> D3c1 (+D1d) -> D3c2 -> D3c3 -> {D3d (+D1e), D3e}
D3c3 + D3e       -> D3f (optional async gate; outside first release)
D1d + D1e + D3b  -> D4a -> {D4b1 -> D4b2, D4c (+D3c3)} -> D4d
D4d + D3d        -> D5a -> D5b (+D3e) -> D5c1 -> D5c2 -> {D5d -> D5e, D5f}
D2c + D4d        -> D6a -> D6b (+D5f) -> D6c (+D2d) -> D6d
D5f              -> D7a1 -> D7a2 -> D7b (+D5d) -> D7c -> D7d -> D7e
D3d + D5f        -> D8a -> D8b (+D5d and capable seed)
D6a + D5f        -> D8c (no JSON dependency)
D8d, D8e and D8f enter separately at the conditional gates in their rows.
```

The dependency column in each table is authoritative. `D1a`, `D2a`, and `D3a1` have no mutual data dependencies (`D3a1` may be serialized only to avoid concurrent seed churn). `D3f` gates async staging only, outside the first release. `D5f` runs alongside `D5d`–`D5e` once `D5c2` lands. `D6a` can prepare input capture before `D5f` freezes. `D6b`, `D7a1`, `D8a` and `D8c` are mutually independent once `D5f` lands; SQL and visitors have zero JSON dependency.

**Frontend IR headroom budget (`bootstrap/perf_budgets.json` at `a6d8dcea73`).**
`frontend.ll` baseline is `54,642,057 B` against a hard CI ceiling of `59,663,974 B` — **5.02 MB (9.2%) total headroom**, while Phases 1–6 add six new `lib/elaborate/` modules (`+F/staticquery`, `+F/reflection`, `+F/expand`, `+F/metavalues`, `+F/bodyplan`, `+F/moduleplan`). Treat this as a measured budget, not advice:

| Phase(s) | Target `frontend.ll` delta budget | Enforcement gate |
|---|---|---|
| Phases 1–2 (`D1a`–`D2e`) | <= 0.8 MB | Report `frontend.ll` delta in every enabling diff's test plan |
| Phase 3 (`D3a1`–`D3e`) | <= 1.2 MB (cumulative <= 2.0 MB) | Keep `St` compact via request-local side tables |
| Phase 4 (`D4a`–`D4d`) | <= 1.0 MB (cumulative <= 3.0 MB) | If cumulative growth crosses **3.5 MB (~70% headroom)** before Phase 5, stop and land a prerequisite IR size-recovery diff before `D5a` |
| Phases 5–6 (`D5a`–`D6d`) | <= 1.5 MB (cumulative <= 4.5 MB) | Keep library logic (`S/meta/*`, `S/json/*`) in stdlib, not `lib/elaborate/` |
| Buffer / `D3f` / Phase 8 | >= 0.5 MB reserve | Never raise ceilings to absorb growth |

## Verification, shipping and rollback

**Commands are future acceptance gates**, run from `tersus/` on the intended Linux toolchain. New Python integration runners take the compiler path as `argv[1]`. Every `+I/*` diff must register its suite in `scripts/run_integration.py` (noting manifest `.tersus` vs standalone `.py`) and its CI bucket. `.tests` fixtures count bytes, not characters. Every shipped form updates `LANGUAGE.md`, applicable `AST_DATA.md`, `MIR.md`, `ASSOC_TYPES_CONSTS.md`, `PROOF_HELPER.md`, `README.md`, `examples/README.md`, `tests/FORMAT.md` and example expectations as appropriate.

```bash
# Initial certification, using isolated scratch and verified compiler/runtime seeds.
# Across any non-`none` Schema diff, follow README.md:88–100 (reader-first + seed, then writer).
"$T0" --cache-dir "$OUT/cache0" bootstrap --parallel --emit-seed "$OUT/T1.ll"
# Verify and materialize T1 before using it below. Repeat for T2.
"$T1" --cache-dir "$OUT/cache1" bootstrap --parallel --emit-seed "$OUT/T2.ll"
"$T2" --cache-dir "$OUT/cache2" bootstrap --parallel --emit-seed "$OUT/T3.ll"
cmp "$OUT/T2.ll" "$OUT/T3.ll"
# Verify runtime IR and fresh validate-self before pinning. Cold-build the new pin.
# Same-schema check on that fresh build: T1 == T2, R1 == R2, NOT the T2/T3 comparison.
./tersus bootstrap --parallel --check-fixpoints
./tersus --cache-dir "$FRESH_CACHE" validate-self
./tersus test --list tests/corpus
# Run k = 1 through 16, recording exit, selected case count and failures for each.
./tersus test --shard "$k/16" tests/corpus
./tersus --package-root compiler="$PWD/compiler" --freestanding-checked run tests/integration/cache_and_seed_refusal.tersus
python3 scripts/perf_guard.py lint --base "$BASE" --strict-base
python3 scripts/perf_guard.py check-ir "$OUT/compiler.ll" "$OUT/frontend.ll" "$OUT/emitter.ll" "$OUT/tersus.ll"
python3 scripts/perf_guard.py check-alloc ./tersus
python3 scripts/perf_guard.py ab --base-bin "$BASE_BIN" --head-bin ./tersus --workers 4
```

Use the actual candidate's emitted units in `$OUT` and a matched base binary on the same hardware, CPU lane and worker count. Run the full native integration matrix (`scripts/run_integration.py`) in addition to the example above. Re-pin changed seeds; a warm compiler alone is not cold-build evidence. Keep new syntax out of the bootstrap dependency graph until the consuming seed can parse it.

At `a6d8dcea73`, `bootstrap/perf_budgets.json` caps IR bytes at 22,963,814 compiler, 59,663,974 frontend, 62,809,702 emitter and 145,332,633 combined. Re-read them on each base. Measure cold/warm compile and validation time, peak memory, allocations, emitted bytes, proof count and expansion count across legacy programs, zero/one/many fields, nested records, recursive inputs and legal configurations.

**Control matrix for every enabling diff:** positive run, ill-typed selected code, valid code with a false proof, trapping/partiality negative (for diffs at or after `D5c2`), missing evidence, unexpected assumption, stale cache (typed and framed), malformed transport, disabled path and a clean-base control. Exercise stateful workers (`corpus`, `proofreplay`), direct vs framed workers, selected vs full checks and single-file vs package where supported. Previews and diagnostic replay must never populate an authoritative verdict.

Report stages separately: authored, locally certified, independently reviewed, queued, rebased, CI and merged. For each diff require two independent correctness/code-quality reviews on the frozen candidate, including cross-family diff-only adversarial review. Follow the owner's two-track Merge Train protocol; no direct GitHub pushes, PR creation, seed publication or land from this plan.

**Rollback:** restore consumers before retiring their reader or generator, restore matching compiler/runtime seeds and invalidate incompatible caches. Never repair a failure by dropping a proof, treating an error as a false condition, compiling an inactive branch instead, using a stale generated file or widening access. Preserve `D1a` if later syntax is backed out.

## Scope and handoffs

- The prior static-generics follow-on draft is a neighboring plan, not a prerequisite to land in full. Check the owning worktree before implementation and assign one owner per shared fix.
- Native ABI Phase 2 owns the checked source-free package boundary (`D8e` is contingent on it).
- Typed declarations and proof constructors come before general expression composition. Defer mutable reflection, configurable `std`/`core`, multi-target registry, unrestricted `compiles` probes, arbitrary solver callbacks, implicit private reflection, arbitrary source injection, nonlinear symbolic size arithmetic and general cross-configuration equivalence.
- Begin with `D1a` and `D2a` (and optionally `D3a1` reader plumbing if seed churn is serialized) in separate worktrees. No plan step authorizes implementing, submitting or landing code.
