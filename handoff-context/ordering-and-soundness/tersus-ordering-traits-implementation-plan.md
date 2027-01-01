# Tersus ordering traits: implementation plan

**Goal:** A generic function can compare borrowed values and rely on the laws its bounds promise. A user can define a comparison without changing what identity means. Existing numeric expressions keep their results, proofs and native code generation.

**Current authorized scope (Dec 31, 2026):** E0 and the V1 verification experiment are complete. Proceed with:
1. **Typed `axiom` and `proof` declarations** with explicit trusted conclusions and mandatory precondition/definedness checks (replacing the untyped `u6` patch line).
2. **Staged V1 proof independence** — Slice 1 for directly resolved same-request guarantees (actual-borrow recording, conditional cache closure, zero corpus regressions, strict emitter memory compliance), followed by Slice 2 for specialization/invariant provenance and explicit elision marks.
3. **Standalone soundness prerequisites** (`s5` builtin shadowing, `s4` assumed-cast check + enum field projection, `s6` proof-call method bounds + rigid trait unification, `s3` `with`-block assignment scan + associated-size identity + contract proof-var types, and narrow `s1` user proof-only generics) submitted to the merge train as each passes two independent reviews and Stage A.
4. **Ordering traits (§6)** once the proof-independence foundation is in place.

**Shipping direction:** Keep `PartialOrd: PartialEq`. Publishing it as `PartialOrd: Eq` first would let callers depend on reflexivity that raw floats cannot provide. Keep S0 independent and S1a paused. Check definitions once against named premises, then check that each use satisfies those premises. The feature cannot ship on the authority of a cached body or a sample of green tests.

[Review baseline](https://github.com/weirdev/tersus/tree/62e1a38715abc44512562ea2f47e6e528bcd45d8) · [E0 baseline](https://github.com/weirdev/tersus/tree/bcd2ede8d8df42734f28534bda6e3e56a5b72cd7) · [V1 experiment decision record](tersus-v1-experiment.md) · Active master baseline (`bd19105eeb26c6e784b4e0b801ab94f9c917b471`). Paths below are relative to `tersus/` unless stated otherwise. E0 here names the experiment, not the bootstrap emitter.

## V1 & Typed-Axiom decision record · Dec 31, 2026

**Stop both prior V1 patch lines (`R11` and `C2`) and the untyped `u6` patch line (`R8`). Adopt typed `axiom`/`proof` declarations with explicit semantics, and build V1 in two smaller slices.** Full evidence and matched benchmarks are archived in `tersus-v1-experiment.md`.

| Experiment | Measured result | Decision |
|---|---|---|
| V0 trace on `526acf47` | Isolated two gaps: `checkRule` infers and drops rewrite argument types (no specialization requested); `proofCallFactsForAdmitted` borrows output clauses without checking borrower dependence. Also reproduced unchecked pruned library generics (`g2n`). | Keep existing copy call rows and `originDef` for typed uses; do not reconstruct dropped rewrite types in the encoder. |
| R11 boundary diagnosis & inhabited controls | R11 (`a04fa75b` on `b19db4b2`) accepts false proofs when an intermediate impl lives in installed std (`two_run` promises 99 and prints 1; `n_axiom_false_circular` checks `r = 7` and prints 8). Also exceeded cold frontend and emitter RSS ceilings on verified 4-CPU runs. | Freeze R11 as immutable experimental reference only. No R12, no submission. |
| Axiom-policy ablation (`A1`/`A2`) & corrected migration audit | Withholding implicit function postconditions inside axiom clauses (+10 lines) left 8,797/8,797 existing corpus cases unchanged, closed 11/11 false split-library proofs, and all 43 affected valid historical probes migrated without new trust (41 with one inserted ghost call). Dropping axiom dependency analysis (`A2`) reopened 8/18 false library cases. | Adopt explicit axiom semantics (trust only stated conclusions) alongside typed `axiom`/`proof` declarations; keep dependency checking. |
| C2 prototype, 1,130 matrix, cache audit & 4-CPU benchmarks | C2 (`526acf47`, +728/−82) closed E0a's 6 false laws, 375/395 R11 flips, and passed conditional warm-caller/failed-provider cache controls, carrying `ExactEq` checker identity in `targetDef`. **No-go:** broke 30 corpus cases (29 array `arrayFirstDiffFrom`/`arrayHashFrom`, 1 recursive `Chain<T>`), still accepted 3/116 R11 invariant cases, 8/18 library cases, and 18 apparent contradictions in the 1,130 set, and exceeded cold emitter RSS by +53,088 KiB (+64,800 KiB vs master mean). | Freeze C2; no C3. Keep actual-borrow recording, `targetDef` checker identity, and conditional cache closure. Redesign how dependencies survive elision and invariants, and keep emitter memory strictly inside ceiling. |
| `u6` R8 diagnostic & `s1` compat matrix | Inside `extern`/trait output contracts, `PermittedAssumeCtx` silently assumes a rule's own precondition (even for a checked `proof` rule), proving `0 > 0`. Broad per-program std revalidation in `s1` R3 rejected 17/89 valid runtime programs (input-reading and allocating `Equivalent`). | Stop untyped `u6` loop; carry its definedness fixes and regression tests into typed `axiom`/`proof` declarations. Keep library proof ownership separate from per-program std rechecking. |

### Language change: typed `axiom` and `proof` declarations

1. **Typed signatures:** `axiom` and `proof` require typed parameters and support generic type/size/lifetime parameters, trait bounds, and `where` clauses (e.g. `axiom symmetric<T: Eq>(a: &T, b: &T) [{ affirm a = b; }] [{ affirm b = a; }];`). `rewrite name arg1 arg2;` keeps its application syntax and infers generic arguments like an ordinary call. Direct alpha switch; migrate existing repository declarations (53 corpus axiom cases, proof-rule cases, 5 examples).
2. **Shared infrastructure:** Elaborate declarations once using the existing function/template parameter, bound, lifetime, module-visibility, and contract machinery—no separate untyped rewrite-site typechecker.
3. **Explicit trust boundary:** An `axiom`'s only exemption is that its stated output conclusion is trusted (and listed by `tersus assumptions`). Naming a function inside an axiom clause does **not** implicitly borrow that function's output contract; callers invoke checked lemmas explicitly (`ghost w = lemma(x);`).
4. **Mandatory checks everywhere:** Enforce rule preconditions, argument ranges/bounds, constructor invariants, variant casts, and expression definedness at every rewrite site—including inside `extern fn` and trait-stub contracts—never turning a precondition into an assumption via `PermittedAssumeCtx` or `inAssume`.

## E0 decision record · Dec 28, 2026

**E0a and E0b complete as private experiments. Proceed with the borrowed-call design, not with a public role.** The experiment used notes `a34b9839f75f` and clean `bcd2ede8`, without S0 or S1a. The smallest next dependency is V1's conditional proof test, before 0a.

| Experiment | Recorded result | Decision |
|---|---|---|
| E0a: unchanged compiler · fixtures and logs | `sh work/setup.sh DIR BASE_TAR`, then `E0A=DIR sh DIR/work/run_all.sh DIR/logs/run1`. Of 68 fixtures, 28 intended accepts and 31 intended refusals reached their targets. Six false laws passed, two true claims failed and one case stopped at declaration order. | Explicit, qualified and generic comparisons worked. An independent evidence review approved the honest path for E0b only. |
| E0b: disposable frontend · patch, sources and logs | `sh work/setup_e0b.sh DIR BASE_TAR E0A_TGZ`, then `E0A=DIR sh DIR/e0b/run_all_e0b.sh DIR/run1`. Each compiler checked 178 forms across 81 cases. Prototype: 162/162 scored expectations, 16 diagnostic forms. Of 51 operator/value-call pairs, 26 ran on both sides with matching stdout, 23 were refused at the same stage, one failed native execution on both sides, one differed on imported lookup. | Independent spec and quality reviews passed for the experiment only. The operator can reuse ordinary call checking in runtime, `define` and `affirm`. Keep the mechanism, discard the name binding. |

The runs and builds were reported by the implementation workers. Reviewers checked the saved evidence without rerunning it. Use the saved master and seeds as `BASE_TAR` and the E0a archive as `E0A_TGZ`. Each matrix shared an initially empty cache per compiler. Stock seed `41c8a691…`, runtime `6cd07724…`; prototype `48222e87…` reproduced itself and produced the stock seed from stock source. No published pin or Tersus commit changed. This is not Stage A certification.

- **Before 0a:** a symmetry witness and reversal witness could justify one another through `define` or `affirm`. In `c6n_consequence` a checked function promised `true` and printed `false`. Cold, warm and std-cache-disabled checks agreed. Ordinary ghost-call cycles stopped at termination checking instead. Require all six false accepts to fail for the right reason and acyclic twins to pass. Test closure across batch order and cache hits; the suspected missing dependency edge is not yet a confirmed root cause. The genuine agreement witness was checked and consumed, but the link between the generic premise and impl verdict was reconstructed by name, not recorded as a closed proof.
- **Before Diff 1:** split reversal obligations worked for componentwise points where the combined form hit a cap. Preserve this fixture and the true field claim that needed an intermediate assertion. Improve diagnostics that blamed the helper or witness instead of the input-reading comparator. Do not infer that refusal means impurity.
- **Before Diff 4:** the prototype changed only `lib/elaborate/{exprnumeric,proofs}.tersus` (+39/−1 lines). It selected an unrelated `less` that inverted the result and missed an imported helper. Require canonical resolution and reject accidental capture. On stock, generic proof operands could receive numeric reasoning even without the corresponding runtime operation. Check all four predicates, including the no-helper fallback, before activation. The prototype handled only `<` with a matching local helper.
- **Evidence limits:** operand tracing showed once-only left-to-right evaluation, one comparator invocation and no owner clone on inspected paths. Runtime and proof swap mutants failed 22/29 and 12/29 scored operator expectations. Of the 26 successful pairs, 23 matched all three raw IR hashes; three matched normalized traces. Neither that comparison nor the 15-suite subset establishes full compiler equivalence. No public role, full corpus, integration, performance or broad provider testing was part of E0b. Keep `s5x` (stock local-shadowing native failure) separate.

## 1. What users should be able to write

Consider two tasks with priority 3 and different descriptions. The author wants them to compare equal for scheduling, but not to be interchangeable as whole values. Use a `ByPriority` wrapper with equality by priority if the original tasks must remain distinct as keys. Structural task equality plus an order that returns `Equal` on every priority tie is inconsistent. Alternatively keep structural equality and return `None` for unequal ties. The example below is the intended public syntax, not the starting compiler:

```tersus
fn earlier<T: PartialOrd>(a: &T, b: &T) -> Bool {
    return *a < *b;
};
```

- `earlier(&a, &b)` and `earlier(&b, &a)` are both false. `a = b` is true. `a === b` in a proof is false when the descriptions differ.
- If a proof needs `a.priority < b.priority`, the implementation must relate the comparison result to those fields. The bound alone says nothing about priorities.
- A different type can have incomparable values. For example, order points componentwise: `(1, 3)` and `(2, 2)` are incomparable. Both `<` and `>=` are false. Negating one does not give the other.

### Agreed comparison contract

| Trait | Operation and checked guarantees |
|---|---|
| `PartialEq` | `eq(&Self, &Self) -> Bool`. `eqSym` proves symmetry and `eqTrans` proves transitivity. No reflexivity assumption. `=` calls `eq`; `!=` negates it. |
| `Eq: PartialEq` | `eqRefl` proves self-equality for every value. `Hash` continues to require `Eq`. |
| `ExactEq: Eq` | Semantic equality agrees with validator value identity. |
| `PartialOrd: PartialEq` | `partialCmp(&Self, &Self) -> Option<Ordering>` is the only ordering decision. `Some(Equal)` iff `eq`. Prove reversal and transitivity. |
| `Ord: Eq + PartialOrd` | `cmpTotal` proves that any normally returning comparison gives `Some`. No second comparator. This is not a proof that machine arithmetic cannot trap. |

| `partialCmp(a, b)` | `<` | `<=` | `>` | `>=` |
|---|---|---|---|---|
| `Some(Less)` | true | true | false | false |
| `Some(Equal)` | false | true | false | true |
| `Some(Greater)` | false | false | true | true |
| `None` | false | false | false | false |

The four predicates are fixed interpretations of **one** `partialCmp` result, not overridable methods. Use fixed lowering or non-overridable helpers with this table, including in proofs. No implementation can change one operator independently. Reject a comparator that recursively defines itself through those operators without a justified decrease. Preserve the language's distinction between termination and arithmetic overflow (`LANGUAGE.md:261–262`); use comparisons rather than subtracting keys.

`std::cmp::Ordering` has variants `Less`, `Equal`, `Greater` and implements `Copy`, `Clone` and `Eq`. The free helper `std::cmp::cmp<T: Ord>(a: &T, b: &T) -> Ordering` unwraps the checked result. Neither name enters the prelude. `std::atomic::Ordering`, `totalCmp` and `totalEq` keep their meaning.

- `===` and `!==` stay proof identity and its negation. No `ExactOrd`, structural order, new proof operator or arithmetic facts from a user comparison. A user order is not a termination measure.
- Compare the same type by shared borrow. Evaluate operands once, left to right, including `>` and `>=`. Preserve literal coercion, existing mathematical mixed-width integer proofs and existing Box peeling for equality only. Do not introduce implicit Box peeling for ordering. No implicit move, clone, new mixed-width runtime call or ordering by reference address.
- Integers, `Bool` and NaN-free `F32`/`F64` get `Ord`. `false < true` uses the trait path, not signed `i1` comparison. `RawF32`/`RawF64` get only `PartialEq` and `PartialOrd`. Either NaN gives `!=` true and all four ordering predicates false. Signed zeros compare equal despite distinct bits. Preserve infinity ordering.
- Keep empty `impl Eq for T { };` as structural shorthand only when synthesizing the comparator. A manual `PartialEq` requires a checked `eqRefl` to get `Eq`, and a separate proof to get `ExactEq`. For a partial-only record (for example with raw fields), write `PartialEq` explicitly. No ordering derives, collection/tuple/text ordering, sorting changes, new constant evaluation, or new comparison MIR opcodes.

### Policy to settle before changing existing programs

Require the comparison operations and their law witnesses to terminate and be observationally stable. Comparison operations take no extra preconditions; law witnesses can use only their specified premises. Enforce this on the selected implementation, including inherited defaults and implementations reached through bounds. Reading external input is incompatible with that rule. A temporary allocation alone is not evidence of an unstable result. Distinguish the property we want from what today's effect analysis can prove.

**Do not silently apply this rule to `Equivalent<K>`.** Its [current method contract](https://github.com/weirdev/tersus/blob/62e1a387/tersus/lib/std/eq/eq.tersus#L33) is empty. The [map specification](https://github.com/weirdev/tersus/blob/62e1a387/tersus/lib/std/map/map.tersus#L73) reasons about repeated calls. Whether to require stability for every borrowed-key comparison or keep runtime-only lookup available under a weaker interface is a separate compatibility decision. Until then, preserve runtime-only uses, and do not grant a proof facts that require a missing guarantee. If a new law requires that decision, stop at that law and show the affected programs. Do not change `Hash`, `Equivalent` or the container API as a side effect of ordering.

## 2. E0: separate comparison from operator syntax

Use one pinned clean checkout of `bcd2ede8d8df42734f28534bda6e3e56a5b72cd7` and its matching published compiler and runtime seeds. Start from an empty private cache. Record hashes, commands, native outputs, exact diagnostics, selected definitions and any proof evidence. A token being rejected by the parser or a missing `shrinks` clause does not count as a dishonest law being caught. Keep fixtures and reports separate from the shipping stack.

### E0a. Unchanged compiler and std

Write ordinary local traits and explicit borrowed methods against the existing `Eq`. A `noPrelude` provider is a useful separate control, not a requirement for the central example. Use a small `ByPriority` record, manual equality by key, a single order decision and a non-overridable helper. Exercise a concrete call, a qualified call and a call through a bound. No production `PartialEq` migration or native parity checks.

| Obligation | Observe | Discriminating control |
|---|---|---|
| Borrowed dispatch | Less, greater and equal priorities with different payloads; use the owners afterwards | An incorrect comparison or an identity claim about unequal payloads fails at the intended statement |
| Checking a law | A valid agreement witness and an actual bounded use of its guarantee | An unused dishonest impl, including structural equality paired with priority-only `Equal`, fails at the law, not a call site |
| Independent reasoning | A caller needs a checked helper's guarantee; removing it changes the verdict | A cross-trait cycle between symmetry and reversal cannot justify both. Try `eq(a,b) = a.key <= b.key`, `Equal` if `eq`, `None` otherwise. Distinguish a circular import from a termination or type error. |
| Noninterference | Pure unrelated impl added, removed and reordered | Add an unused comparator that reads input. Record the blamed definition, whether the generic caller changes, and what fails if the impure impl is used. |
| Partial order | Componentwise points compare in both directions and can be incomparable | Distinguish `None` from a tie. Neither `<` nor `>=` need be true. |
| Baseline syntax | The explicit method and the generic caller execute and validate | Stock nonnumeric `<` rejection is an inference result only. Reversed order is legal under abstract laws; only native parity can exclude it. |

Trace one witness through source, selected method, specialized MIR, proof obligation and verdict, and check that ghost work disappears from native output. Distinguish observed from inferred steps. Record what a cold/warm check actually exercised. If a test cannot reach its intended check, minimize it and mark it inconclusive rather than counting it as passed.

### E0b. Disposable `<` prototype only

Start only after the honest borrowed comparison works explicitly and through the generic bound, and its evidence has been checked. A separate failing law probe blocks that guarantee, not a diagnostic experiment on the working path. Do not use the failed law to validate the prototype.

Use the same programs and replace only explicit less-than calls with `<`. Make the smallest experimental lowering to the same checked borrowed call in a disposable tree. Prefer a real frontend path. If using a source rewrite as a control, label it as such: a rewritten source file alone is not compiler support. No new trusted facts, synthetic clones, role, provider switch, other operator or production pin. Verify actual compiler identity, typed dispatch/selected callee, operand order, once-only evaluation and preservation of owners. Check a mismatched operand, an unconstrained bound, a conflicting borrow, and unchanged numeric `<`. Compare runtime, `define` and `affirm` coverage; isolate any path still unavailable. Do not report a syntax-only success as proof parity.

### Decision and scope limit

Produce a private, rerunnable fixture set and an obligation table: base, attempted path, expected vs observed verdict and site, target and evidence, earliest affected production diff, and smallest missing mechanism. Record a separate decision for each path:

- **Proceed** only where the positive and its matching refusal reach the right judgments. E0 success authorizes no public role or general soundness claim.
- **Repair a named prerequisite** where a specific obligation fails. An accepted false law blocks its first consumer. A refused valid law requires separating unsupported syntax, proof limits and policy from a wrong rule. No automatic expansion into a validator project.
- **Stop and reconsider** if the positive dispatch is unavailable, or if the next step requires a new proof protocol, expanded trust, a second validation pass or broad compiler changes. Keep partial results. Do not fix V1–V4 in E0.

Later checks, not E0 exit conditions: signed/high-bit parity and lawful reverse-order rejection in Diff 4; Boolean dispatch in Diff 2; raw NaNs and signed zeros in 0b and Diff 3; fixed predicate truth-table proofs in Diff 1. Before a proof-bearing public role, demonstrate the one-request check in V1. Before provider migration, rehearse the next source tree on the preceding compiler.

## 3. Three separate workstreams

| Work | Start | What it blocks |
|---|---|---|
| Typed rules & Modular verification | Typed `axiom`/`proof` declarations + V1 Slice 1 (direct proof independence), then V1 Slice 2 (specialization & invariant provenance) and V2–V4 | The first law, callee guarantee, specialization or shortcut relying on a missing check. Not unrelated feature experiments. |
| Ordering | After V1 Slice 1–2 and required prerequisites land. Use E0 findings to gate §6. | Each diff needs the evidence for the guarantees it exposes. Activation needs all of them. |
| Structural containment (S0) | Evaluate the existing candidate independently under §5 | Any proof consuming element containment, including ordinary disequality and helpers, whether or not the comparator is recursive. Not basic comparison or nonrecursive order. |

The tuple and map proof repairs are standalone library changes. Signed-zero work is a verification task unless the execution base still has the defect. Standalone soundness fixes (`s5`, `s4` cast-check prereq + projection, `s6` method-bounds prereq + rigid unification, `s3` `with`-scan + associated sizes + contract proof-var types, narrow `s1`) proceed independently on current master.

## 4. Modular verification: what makes a promise usable?

A promise is an output guarantee, such as `lookupIndex` returning at least `-1`. A call being legal to execute, a call being legal to **mention** in a proof, and a caller being entitled to **use its output guarantee** are three different judgments. Keep the evaluated application, required preconditions, effects, frame obligations and termination checks even when a guarantee cannot be used. Do not turn an effectful runtime call into a stable mathematical term.

For `contains<T: Eq>`, check the algorithm once using only the `Eq` contract. Check `Eq for Task` where that implementation is written. At `contains<Task>`, verify that specialization picked that implementation and preserved the assumptions under which `contains` was proved. A second implementation is irrelevant to that proof. A concrete receiver written inside a generic function is still concrete; a receiver known only through `T: Eq` does not gain a stronger contract just because the compiler later knows `T`.

This follows [LANGUAGE.md, bounded functions](https://github.com/weirdev/tersus/blob/62e1a387/tersus/LANGUAGE.md#L931) and [MIR.md, copies](https://github.com/weirdev/tersus/blob/62e1a387/tersus/MIR.md#L198). V0 is complete; V1 is split into two independently shippable slices based on the Dec 31 evidence.

### V0. Trace the evidence before inventing a format — **DONE (`526acf47`)**

- [x] Traced ordinary generics, comparison laws, specialized calls and circular witnesses across direct and framed transports.
- [x] Established producer gap (untyped `checkRule` drops inferred types), consumer gap (`proofCallFactsForAdmitted` borrows without borrower-dependence check), and library-generic gap (`g2n` pruned while its copy is marked covered).
- [x] Established non-vacuous inhabited controls and conditional cache closure for submitted batches.

### V1a (Slice 1). Direct proof independence in one validation request

- [ ] Record actual borrows at the point an output guarantee is admitted (borrower identity + resolved contract provider), covering `proofCallFacts`, `exprProofCallFacts`, `directCall`, `define`, contracts, loops, quantifiers, and measures for directly resolved same-request providers. Carry `ExactEq` checker-to-comparator identity in `targetDef` at construction.
- [ ] Compute dependency closure / SCC over actual recorded borrows; withhold self and circular output guarantees while retaining evaluated applications, preconditions, argument bounds, effects, definedness and termination checks. Re-encode only affected frames within the same logical validation request and recompute closure over final emitted evidence (fail closed at iteration cap).
- [ ] Do **not** reject a harmless recursive library copy whose generic is absent when no proof in the program is on that cycle (avoiding C2's 29 array regressions). Keep per-frame and whole-program cache safety intact: a cached dependent cannot mask a failed, timed-out or omitted provider in the request.
- [ ] Stay strictly within emitter IR, allocation, `val_encode`, and verified 4-CPU cold/warm RSS ceilings (no +65 MB emitter bloat; use compact integer indices and avoid redundant `main`/setup re-encoding).
- [ ] Verify all six E0a circular ordering laws fail for the right reason, acyclic twins pass, inhabited local `define`/`affirm`/`call` controls pass, and 100% of the repository corpus passes with zero regressions.

### V1b (Slice 2). Specialization, active invariant provenance, and elision marks

- [ ] Preserve selected implementation identity, normalized substitutions, and **active** invariant dependencies (only invariants of values actually relied upon by the proof, avoiding false rejection of `None`/empty-list controls like `x_call_none` / `x_list_of_w`) across specialization and ghost elision.
- [ ] Distinguish a known empty dependency set from missing/elided evidence via a positive attribute/mark before stripping bodies: absence of a recorded edge is never treated as independence.
- [ ] Re-verify all 18 apparent contradictions from the 1,130 matrix, all 18 split-library circular cases, and inhabited split controls (`n_*_false_circular` refused, 12/12 honest typed controls accepted printing `7`). Keep non-circular missing library generic proofs (`g2n`) separate under V4.

### V2. Check the implementation against the trait

- [ ] Inside a generic definition, a bound supplies only its declared premises. At the implementation, verify that the trait's preconditions imply the impl's and that the impl's results imply the trait's. Weaker impl inputs and stronger outputs are legal. Check required effects and termination on the actual selected method, including inherited or overridden trait methods. The four ordering predicates are fixed, not extension points. Do not use the law being established in its own checker.
- [ ] Generalize mandatory validation roots only where needed. Keep them through copies, ghost elision, validation requests, imported and selected declarations, `fusedLinkReplyPruned` and standalone pruning. Confirm no checker survives into executable IR. Include a never-called false witness, a false custom provider and an inherited method using the wrong override.
- [ ] Repeat with pure and input-reading implementations together. An unrelated impl must not poison a valid proof or confer its guarantees on another. Where a trait requires stable comparison, reject an incompatible impl at its definition with the method and reason. Do not turn a purity check into a claim that every pure function is encodable or provable.

### V3. Preserve evidence at the copy step

- [ ] At `makeCopiesWith` and `resolveBound`, retain the originating definition, normalized type and size substitutions, selected impl and call-site identity needed by V0. Check that the concrete dispatch meets the abstract contract. Preserve the link through ghost elision, folded and split blocks, added clone calls, continuations, repeated same-target calls, variadic expansion and target remapping. Counts, names and block numbers alone do not establish correspondence.
- [ ] Check obligations that arise only after specialization. `lib/mir/copies/termination.tersus:checkCopyTermination` already finds cycles; the presence of `shrinks` is not proof of decrease. For a newly cyclic edge, establish the measure on actual arguments and entry snapshots. For multi-argument structural recursion require one common well-founded ranking across the entire strongly connected component. It must not increase on any edge and must decrease on every cycle. Comparing unrelated local measures does not suffice. Extend `where_soundness_prereqs.tests` with a same-argument `bounce` cycle and an actually decreasing twin, two sites to the same target with only one decreasing, elided ghost calls and a cycle through a concrete function. Invalidate stale facts on reassignment, swap, write or mutable loan, including a mutable reference held in a by-value argument. Verify first and later arguments and paired read-only holders.
- [ ] For the first shipping slice refuse a newly cyclic or otherwise unjustified proof-bearing copy unless an existing check discharges the affected concrete obligation. Do not require a universal mapping of every MIR transformation in advance. Otherwise withhold the unsupported guarantee or reject the required checker. Never accept an unchecked change in target, effects or termination. Do not revalidate all copies. Index correspondence once rather than repeatedly scanning function pairs.
- [ ] Keep the v7 recursion fixtures, not its wholesale implementation. Test generic List, nested List, Box, Array, HashMap, semantic `Eq`/`Clone`, repeated calls, a split with an inserted clone and `Array<Byte>` equality. Use S0 only for an actual containment argument. Compare against the same parent and report pre-encoder failures separately.

### V4. Reuse validated library definitions without trusting the cache

- [ ] Distinguish the installed catalog, `--std-root`, `--package-root std=…` and `TERSUS_NO_STD_CACHE=1`. [Today's assumptions report](https://github.com/weirdev/tersus/blob/62e1a387/tersus/LANGUAGE.md#L730) treats an installed root, including `--std-root`, differently from a package mapping. That reporting policy is not proof that a particular law was checked. A path, package name, selected import or cache flag must not grant a comparison law.
- [ ] For a reused guarantee, establish the exact definition and contract, its assumptions and their discharge, applicable substitutions, and a successful check of that definition. Account separately for explicit trusted assumptions. Reuse validated library definitions instead of checking std against each user's set of implementations. Without applicable evidence, validate the missing definition against its abstract bounds or withhold the guarantee. Missing mandatory evidence blocks the feature that depends on it.
- [ ] In `compiler/{stdcache,validate}.tersus`, check both the pre-encode marker and per-frame verdict paths. Include the input identities that affect the judgment: source/provider, contract, proof dependencies, selected impl and substitutions where applicable, compiler/encoder, validator and proof mode. Until that coverage is demonstrated, disable pre-encode skipping for new obligations. A catalog `READY` marker says the library was prepared, not verified. A cached frame result may be reused conditionally, but never stands in for the closed set of obligations. If a change can alter which guarantees are supplied without changing a key, invalidate that reuse. Never mark an unreported batch suffix as checked.
- [ ] Run the same valid/invalid law through installed cold and warm caches, source std, a copied `--std-root` with caching requested and disabled, a package-mapped std, and a persistent worker after changing the provider. Mutate only the law body, then its dependency, then its selected impl. A circular law must be refused in each applicable mode, even when unused. Preserve results for valid programs. Name exactly which evidence was reused or rebuilt.
- [ ] Classify every guarantee reachable from the new laws and native shortcuts: checked definition, covered instantiation with checked origin, abstract premise discharged at the use, or explicit justified assumption. Any unclassified dependency blocks its consumer. Reconcile the broader std inventory separately. A green sample of std tests cannot authorize the remainder of the library.

**Focused checks:** run `./tersus test tests/corpus/{ghost,proofs,eq,hashmap,sequence,ghost_trait_methods,prelude_generic_traits,arrays}.tests` and the new dependency and specialization fixtures as introduced. Replay the 138 compatibility probes, the mixed and allocating controls, and the recursion matrix against the same base. Record exact diagnostics and actual native results where the tests rely on runtime dispatch. Before every new law import establish separately that its arguments denote valid values on this path, including partial reads under `define`, projections, guards, loops and quantified clauses. A resolved symbol or inferred type is insufficient. Test an in-range read with a dominating check and its out-of-range neighbor, in direct and aliased forms. Do not infer definedness from the imported conclusion.

**Boundary:** If this needs a new cross-process representation, a second validation pass or a change to the language's trusted base, stop and write down the missing invariant, measured cost and migration path first. Do not silently replace the requirement with tests, or turn all of std into part of the ordering diff.

## 5. Independent fixes and evidence to preserve

### S0. Strict structural containment (`MT-455`)

`Get(xs, i)` can appear in a proof without an executable bounds check. A read is a strict part only when independent facts prove `0 <= i < size(xs)` for the same sequence and current index. Unknown bounds skip that edge. Keep alternate field paths, equality substitution, strictness, nested reads and valid loop/recursive decreases. Do not infer bounds from the read, the containment conclusion or another sequence.

**Blocked: do not stage candidate `8b93ffdd` on `f0e77606`.** An independent review ran a case where its new array-length rule let the validator accept a false proposition that the base refused. The declared result type does not establish that a projected value exists. The same review found a separate pre-existing problem involving postconditions on undefined arguments. Record the two separately. Passing the corpus cannot override a false proof.

- [ ] Separate the bounds rule in `lib/validation/{context,execution,flow,linear,slice,state,validation}.tersus` from the new array projection inference in `lib/mir/encode/proofs.tersus`. Use `c7f2c161` as a comparison point, not an approved fallback. Establish a failing test for the incorrect inference and a positive, defined projection before proposing a replacement. The validator must have evidence that the value exists on the current path before relying on its type-derived facts. Preserve this requirement through aliases and `define`. Do not add a syntax-only exception. Recheck ambiguous variant fields, generic lengths, tuples and direct vs bound projections; require parity for ordinary `define`, loop and direct forms.
- [ ] Preserve matched source and wire tests for known, symbolic, negative, empty, end, reassigned and missing-bound reads, nested paths, both disequality directions, Boolean spellings, recursive calls and back edges. Pin the actual failed step; do not count an earlier executable bounds failure as a failed decrease. Check `Type::eq`, `Type::clone` and `AsyncLocalType::clone` on the actual validator.
- [ ] No higher limits. The ordinary ladder admits 1,984 units. Containment may use another 1,024; relations share that allowance between writes and read bounds. Distinguish 3,008 charged units from a relation's separate 512-unit template expansion, constant template seeds and actual CPU cost. Measure the latter. Document rare conservative refusals near existing limits. Block false acceptance, regressions in the repo or corpus, and ordinary equivalent spellings that diverge.
- [ ] Freeze scope. If more search heuristics are needed, compare them separately with retaining already-proved bounds on the exact sequence/index/result terms. Such evidence must respect branches, equality, writes and loop joins. A proof-only read without evidence still needs an independent justification. Do not replace the candidate without that comparison.

**Open compatibility check:** An interrupted review of `8b93ffdd` reported that the direct fixed-array field case passes and its out-of-range neighbor fails, but first naming the enclosing tuple can still change a valid proof from accepted to refused. Both spellings reportedly pass on the base. Preserve that pair and reproduce it before deciding on another edit. The review did not finish and does not count as approval.

Run `./tersus test tests/corpus/{structural_containment,validation,sequence,arrays,proofs,eq,ghost}.tests` plus the termination controls, recursive derives and the checked `loop_cutpoint_validation.tersus` integration with the candidate validator selected. `MT-455` was queued at 1/2 on the older `faee71fa` at the snapshot. Keep evidence and review outcomes separate by SHA. No promotion or staging is part of this rewrite.

### Library repairs and signed zero

- [ ] Extract the Tuple3–5 `Eq` proofs and the `HashMap::lemmaKeyEq` proof using `lemmaKeyAbsent` for both keys as separate small changes if still needed. Preserve contracts. Check the coarse-key, absent and present cases and the tuple laws with std loaded from source and with installed std. Recheck overlap with `MT-301`. Do not stack them on an experimental dependency engine. The equality migration needs the relevant source proofs green.
- [ ] **S2:** verify the signed-zero behavior on the execution base. `MT-403` was queued, not proof of a landed fix. `x !== +0.0` or `x !== -0.0` alone must not prove numeric nonzero. For NaN-free values, numeric `!=` or identity disequality from both same-width zeros can. Cover division, remainder, multiplication by infinity and both widths. Keep raw NaN reasoning separate. Run `./tersus test tests/corpus/{floats,eq,checked_arith}.tests`. Implement only a demonstrated gap before relying on that reasoning.

### What the paused experiments actually established

| Evidence | Consequence for this plan |
|---|---|
| Compatibility sweep: 8 of 138 runtime programs accepted by installed master were refused when the draft checked more std bodies. Source-std master refused the same eight. | Keep the matching-hash run cases that actually invoke `readByte` in `Equivalent`. Check `HashMap`, `HashSet`, `MultiMap` and `Interner`, plus the two caller failures at `a = b (in probe)`. A std-internal diagnostic does not test the caller. |
| Mixed dispatch: two local-Box cases also failed. Pure and impure concrete calls were distinct but shared one generic dispatch stub. | Neither a union of all targets nor a single trusted bit per template decides applicability. Keep pure-only, mixed and allocation controls. Do not equate a solver refusal with impurity. |
| Paused S1a checkpoint: a preliminary emitter matched all 138 accept/refuse results and passed 13 source-law fixtures. It still accepted a circular law under a copied `--std-root` with caching requested. | Preserve the copied-root negative and installed HashMap back-edge test. `4bd1903e` is an unverified follow-up, not the tested emitter, a certified seed or a parent. No general false-proof claim follows from the runtime probes. |
| The inventory matched 616 of 2,349 std declarations with postconditions to exact declaration frames. 1,733 were unmatched. | Some may be covered through concrete instances. Neither an unmatched declaration nor an emitted frame alone establishes a verdict. Trace the dependencies of the feature first. |
| Earlier S1a builds and v7 | Keep the 14 proof cases, two container-free dispatch controls, recursion matrix and proof diagnostics. Six of 64 recursion probes crashed before encoding on the measured baseline. Never count those as refusals or passes. Do not import the branches or their pins. |

`MT-296`, `MT-297`, `MT-298`, and `MT-377` (`4b0f9ee28`) landed on master. Reuse rule acyclicity, declaration/use checks, proof-callee purity, and exact-arg-type proof callee resolution. They do not alone prove independence of function postconditions. Recheck the current resolver and library changes before editing. Keep the diagnostic replay size limit and the sensitivity of very wide encoder records to proof limits separate unless a feature fixture depends on them.

## 6. Shipping the comparison feature

Keep the old diff numbers for cross-references. These are review boundaries, not a requirement to put several independent mechanisms in one commit. Use E0 to split missing V checks into small, independently passing predecessors. Do not expose a role before its implementation can be checked. Tests below use Bash from `tersus/`.

### 0a. Teach the compiler `PartialEq` without switching std

**Needs:** E0 and independently checked equality witnesses, including mandatory roots, for the paths enabled here. No dependency on unrelated std coverage. Keep the existing `Eq` provider working so the parent seed builds this diff.

- [ ] Append `@lang("partial_eq")` in `lib/data/defs/defs.tersus` and the elaboration/wire paths without renumbering existing tags. There are 34 roles at the inspected snapshot. Resolve the active provider by identity, including aliased and `noPrelude` fixtures. For the split roles require `Eq: PartialEq`. Require the canonical role declaration to have exactly the specified clauses. Reject stronger premises, extra role promises, effects, divergence and primitive-law helpers accepted by spelling alone. Independently checked stronger impl guarantees remain available only where the source receiver is concrete.
- [ ] In `lib/elaborate/{expr,proofs,traits,traitimpls,derive,exports}.tersus` and `lib/mir/copies/{calls,proofs,transform,finish}.tersus`, align `inferEquality`, `inferGhostEquality`, `inferProofEquality` and `resolveBound`. Check both qualified operands after normalization. Separate comparison, law, reflexivity and exactness eligibility. Raw floats gain only `PartialEq`, not self-equality. Preserve address equality. Reject concrete and blanket replacements of compiler-provided primitive instances.
- [ ] Give `eq` no input or output clauses. `eqSym` requires equality and proves its reverse; `eqTrans` requires two links and proves their composition. `eqRefl` takes no premise. Make its checked consequence available automatically under `T: Eq`, including identity implying equality, without assuming it inside its own witness or under `T: PartialEq`. Preserve qualified inherited `Eq::eq`, `Eq::eqSym` and `Eq::eqTrans` resolution through the supertrait, not duplicate methods. Require `reflRuntime`, `reflProof` and `checkLaws` in `eq.tests` to work unchanged under the split provider. Check `ExactEq` against the selected comparator without using its own identity shortcut. Trace `maybeExactEqSteps` and the ghost checker through V1–V4, including a never-called false `ExactEq` in a custom std. Verify checker erasure.
- [ ] Collect explicit impls before expanding empty `Eq`. Only when synthesizing structural `PartialEq` may the compiler derive reflexivity and conditional exactness from fields. For an existing manual `PartialEq`, require an explicit checked reflexivity witness for that comparator. Reject empty `Eq` if it cannot provide one. Never derive `ExactEq` from fields for a manual comparator. Refuse an always-false comparator as `Eq` and a coarse priority comparator as `ExactEq` even with all-integer fields. Test a concrete and a bound-origin call in the same generic definition and after copying it. Never infer field identity disequality from failed partial comparison without the needed premise. Test both declaration orders, a manual partial comparator, recursive derives, invalid symmetry/transitivity/reflexivity and qualified mixed-width operands.
- [ ] Run `./tersus test tests/corpus/{eq,floats,subtraits,ghost_trait_methods,default_trait_impls,shared_interfaces}.tests` and the codec integration. Exercise cross-module calls, bounded specialization and validation with unused impls.

**0a exit rehearsal:** build a disposable migrated 0b source tree with the 0a binary alone, including the compiler's `Type::eq`, List and Box negative branches, Tuple3–5, map proofs and generic reflexivity. Require emission of T1 without a 0b compiler, not just a scalar fixture. Recheck the library repairs under the split contract. Move any missing compiler capability into 0a or an independently published predecessor. Repeat with the published pin at 0b entry.

### 0b. Migrate equality and expose raw float `PartialEq`

**Needs:** Published 0a seed, proof repairs for migrated impls and any required recursion checks, including S0 where the proof uses an element decrease. Check signed-zero behavior before relying on it.

- [ ] In `lib/std/{eq/eq,prelude/prelude}.tersus`, move `eq`, `eqSym`, `eqTrans` to `PartialEq`, split manual implementations, and supply `Eq::eqRefl` where the old comparator guaranteed identity implied equality. Migrate the compiler's own equality and qualified calls. Keep valid empty `Eq`. Remove the temporary legacy fallback after migrating providers.
- [ ] Keep collection bounds, `Hash: Eq`, borrowed lookup/removal, coarse-key replacement, no conversion on a hit and `Str`/`String` hash agreement. Check Box peeling in runtime, `define` and proofs against qualified and bounded Box calls. Peeling does not grant a trait to the Box itself. Exercise nested Boxes, partial-only contents, lists and arrays.
- [ ] Test raw NaN in either position, infinities, finite values and both zeros on both widths. `x = x` on a raw value implies non-NaN; identity alone does not. Accept raw symmetry, reject raw reflexivity, `Eq`, `ExactEq` and `Hash`. Preserve non-NaN float keys and direct `fcmp oeq`/`une` with no extra calls or clones.
- [ ] Run `./tersus test tests/corpus/{eq,floats,integers,hashmap,hashset,bitset,equivalent_borrow,heterogeneous_containers,interner_multimap,rawcell,std_graph}.tests`. Include a renamed provider, shared interface, selective type import, conflicting provider and changed provider in a persistent worker. Update `LANGUAGE.md`, `DATA_MODEL.md` and `NUMERIC_TYPES.md`.

### 1. Add explicit `std::cmp` traits

**Needs:** Checked `PartialEq` and `Eq`. Expose ordinary methods first. No operator role or prelude export yet.

- [ ] Add `lib/std/cmp/cmp.tersus` and `tests/corpus/ordering.tests`. Define `Ordering` and `partialCmp`. Implement the table in §1 as fixed non-overridable predicates of the result. Test every row, including that `None` does not implement `<=` as `!(>)`. Prohibit separate operator implementations.
- [ ] `cmpEq` proves equality agreement both ways. `cmpReverse` swaps Less/Greater and preserves Equal/None. `cmpTrans` takes two ascending-or-equal results and gives an ascending-or-equal result, strict if either link was strict. Do not assume partial reflexivity. `cmpTotal` excludes `None` without premises. `cmp<T: Ord>` proves `Some(return)` equals the sole comparator result, with no unchecked unwrap.
- [ ] Exercise the two records from §1, imported and unused implementations, wrong reversal, transitivity, totality, attempted predicate overrides and diverging concrete or bounded methods. Run `./tersus test tests/corpus/{ordering,eq,subtraits,ghost_trait_methods,default_trait_impls}.tests`. User-defined `<` remains inactive.

### 2. Implement integer and Boolean order

- [ ] In `lib/std/cmp/cmp.tersus`, implement both ordering traits once per canonical `I8/I16/I32/I64/I128/ISize` and `U8/U16/U32/U64/U128/USize`, including aliases via normalization. Use native comparison, not subtraction or widening. Prove agreement and totality. Implement Boolean comparison by cases. Check mutation of a captured Boolean left operand against the ordinary borrowed-call rules, not the integer fast path. Do not use signed `i1`.
- [ ] Check signed endpoints, zero, high unsigned bits including `U128`, all four Boolean pairs, fixed predicates, symbolic contracts and `cmp` through a bound. Run `./tersus test tests/corpus/{ordering,integers,checked_arith}.tests`. No new integer solver rule.

### 3. Establish IEEE parity and add float order

**Needs:** Signed-zero check in §5. Separate the proof representation change from the impls if independently shippable.

- [ ] Compare raw runtime MIR, `define` and direct proof expressions on the current base. Align typed IEEE predicates in `lib/elaborate/{exprnumeric,proofs}.tersus`, `lib/mir/encode/scalarblocks.tersus` and `lib/validation/floatFacts.tersus` where the fixture shows a gap. Never add arithmetic `OrderFact` edges for IEEE predicates. A false comparison implies its complement only when both values are known non-NaN.
- [ ] Demonstrate non-NaN trichotomy, symbolic transitivity and substitution of numerically equal operands without identifying their bits. Include a missing non-NaN premise and signed-zero counterexamples. Use existing rules wherever sufficient.
- [ ] Implement `Ord` for NaN-free values. Return `None` for either raw NaN; otherwise use the checked same-width `floatFromRaw` bridge and reuse the NaN-free comparator. Prove the bridge preserves the value, including the zero sign bit. A non-NaN result alone is insufficient. Do not use `totalCmp`.
- [ ] Run `./tersus test tests/corpus/{ordering,floats,eq,checked_arith}.tests` with both widths, both infinities, signed zeros, representative signed NaNs, symbolic guards and runtime/branch/proof agreement. Reject raw `Ord`.

### 4. Resolve operators and check the native fast paths

- [ ] Append `@lang("partial_ord")`. Require the canonical provider, its active `PartialEq` supertrait and the checked borrowed predicates. Preserve wire numbering and test the first invalid tag relative to `langItemCount` in `tests/integration/mir_passes_cli_subproc.tersus`. Round-trip role tags and flags. No version bump just for appended tags.
- [ ] Resolve non-native operators in runtime, `define` and proof expressions through the same method after inference. Use ordinary call capture and borrowing, not a second evaluation. A bare type parameter is not a number. Keep integer/float fast paths, trait-based Bool and existing mixed-width proof arithmetic. Test `x > { x = 3; 2 }` starting with `x = 1`, disjoint borrows and rejected overlapping mutations.
- [ ] For each active provider, canonical scalar type and actual selected target, prove the one `partialCmp` agrees with native results on arbitrary typed operands. Prove Less, Equal and the reversed comparison and account explicitly for unordered results. Derive all four predicates from the fixed table. Neither a provider assertion nor user assumption can authorize a native substitution. Do not invoke the fast path on the trait side of its own check. Even a lawful reverse order must fail parity. Check blanket and concrete candidates, aliases and normalized projections. Accept a lawful reverse comparator under abstract laws but reject it as a native substitute. Keep parity witnesses as mandatory roots through cached and uncached linking and erase them from executable IR.
- [ ] Run `./tersus test tests/corpus/{ordering,operators,proofs,subtraits,shared_interfaces}.tests` plus MIR integration. Include explicit `noPrelude`, custom std, unused bad native instances, contracts, invariants and cross-module generic dispatch. The standard provider is still inactive. Rehearse the complete Diff 5 activation in a disposable source tree using only the candidate Diff 4 binary before publishing its pin. Require a successful build and native parity there, then repeat on the published parent.

### 5. Activate standard ordering

- [ ] Bind the standard provider and export only `PartialOrd` and `Ord` from the prelude. Document the priority example, incomparability, NaN, identity and borrowing in `LANGUAGE.md`, `DATA_MODEL.md`, `NUMERIC_TYPES.md` and `README.md`. Keep explicit `std::cmp` available under `noPrelude`, integers without a provider, `String::cmp`, atomic APIs and sorting unchanged.
- [ ] From the published Diff 4 seed run `./tersus test tests/corpus/{ordering,std_graph,eq,checked_arith,floats,operators,proofs}.tests`. Compare direct and generic results for all six semantic operators. Inspect `./tersus mir <fixture>` and `./tersus llvm <fixture>` for signed/unsigned `icmp`, ordered `fcmp` and no comparator call, enum materialization, implicit clone or allocation on direct scalar paths. Measure bounded overhead before optimizing it.

## 7. Review, certification and rollback

1. **Before each change:** refresh the train base, compare landed and queued overlaps, and record the parent revision and published compiler/runtime pins. Include tests with their implementation. Run the same discriminating cases on parent and candidate. A refusal must name the intended assertion, law, precondition or decrease. An earlier unrelated failure, malformed frame, crash or timeout is not a pass.
2. **Before expensive certification:** freeze the source and run focused gates, then obtain two independent correctness and quality reviews of the exact candidate. At least one cross-family reviewer gets only the raw diff and repository, checks assumptions and sibling sites. Resolve blockers first. A logic change requires renewed review. Keep the seed generation needed to identify the candidate separate from full certification. Do not run the full matrix speculatively on each review round.
3. **Stage A:** follow the current repository `AGENTS.md` and train protocol. Build from the immediate parent's published seed. Record compiler and runtime hashes and byte comparisons: `T1 == T2`, or repin T2 and show `T2 == T3` if they differ, plus runtime fixpoint and pin comparison. Run fresh `./tersus validate-self`, all native integration buckets and all 16 corpus shards (`./tersus test --shard k/16 tests/corpus`, k = 1…16). Run `python3 scripts/perf_guard.py lint --base <base> --strict-base`, `check-alloc`, `check-ir`, unit RSS and `val_run` guards, and matched A/B on the same hardware, CPU lane, worker count and cache conditions. Report every failed gate, repeat and headroom. No budget increases.
4. **Handoff:** record base, head, tree, reviewer IDs, exact tested code, pin equivalence and any exclusions. Keep notes, logs, bundles and review artifacts private. Only the coordinator handles GitHub and landing. Separate local certification, queue, Track 1 rebase and Stage B validation, CI and merge. At assignment record the applicable repository and train checks, including changed-master coverage, `check-alloc`, protected payload integration where applicable, unchanged-seed justification when IR is identical and a fresh diff-only review of any material logic resolution. Satisfy the stricter overlapping checks unless an explicit exception applies. A result from an earlier SHA does not transfer by default.
5. **Stop or roll back:** keep experiments off the shipping stack. If an obligation cannot be justified, leave the affected feature unavailable. If a cache is stale, invalidate and rebuild evidence rather than trusting it. Revert a dependent activation before its provider or compiler support, with matching pins. Never restore an invalid proof rule to recover a passing build. Track pre-existing and unrelated failures separately without moving an acceptance criterion.
