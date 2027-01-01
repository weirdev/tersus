# Static generics: restart notes

2027-01-01 · `weirdev/tersus` · context branch `handoff/context/trait-feature-gaps`, based on `e88b9a2eeb94c244a289ebdaa3e56a18b91c4b53`.

**Start with the later D1c port, not the original D1c in D2's history.** D1a (header coherence, #707, `8ca661cea7e1`) and D1b (checked selector, #748, `87d13b835381`) merged. The six rows below are unmerged work. The snapshots preserve the exact source, tests, docs and seed pins at the time each tree was saved. Only commit metadata and ancestry were repackaged. These are recovery branches, not merge-ready heads.

## Branches and dependency order

| Branch | Commit | Git parent |
|---|---|---|
| `handoff/mt/MT-262-static-generics-d1c` | `092b16ecc2cea9506adbbd20a49b1f5339387c6d` | `c782536d6c9012c96c72a152efe924945665a741` |
| `handoff/mt/MT-295-static-generics-d2` | `8ba43c79d7fdf3943aac241f4920dd4cccaf3868` | `796cd63dff6bdbdc0f31a222c353c38ff5f5c609` |
| `handoff/mt/MT-338-static-generics-d3` | `a66ddefbe55b4940ffbe3c79b26d16be9d38921d` | `8ba43c79d7fdf3943aac241f4920dd4cccaf3868` |
| `handoff/mt/MT-397-static-generics-d4` | `f87999ad4ba9f7d92ad10bf681d7d33689b9be71` | `a66ddefbe55b4940ffbe3c79b26d16be9d38921d` |
| `handoff/mt/MT-448-static-generics-d5` | `58a976697136f9cfceee0e75a235ca7740626929` | `f87999ad4ba9f7d92ad10bf681d7d33689b9be71` |
| `handoff/mt/MT-466-static-generics-d6` | `b4dd4b72d4398f9eabf5deba2389d3261489ec6e` | `58a976697136f9cfceee0e75a235ca7740626929` |

Logical order: **MT-262 → MT-295 → MT-338 → MT-397 → MT-448 → MT-466**. The first edge is a dependency, not a direct Git parent. MT-262 is the repaired version on a newer base, with the same base tree used for its local tests. D2 through D6 are still based on the original stack rooted at `6a5b3374126af234b8f1b67bac6043449e6cf0e1`. The original certified D1c is `796cd63dff6bdbdc0f31a222c353c38ff5f5c609`, reachable as `MT-295`'s parent. Earlier copies of D1a and D1b there are historical; do not apply them again. There were no additional uncommitted feature changes at capture.

## What worked, and what did not

| Change | Behavior | Last local evidence, on that change's own base |
|---|---|---|
| D1c | Disjoint fixed-size inherent impls. Stable structural method names, lexical `Self` in calls, closures and proofs, and matching associated constants. | 8,908/8,908 corpus cases (16 shards); bootstrap T1 = T2; fresh validator self-check, allocation guard, strict lint, protected-payload and impl-header integrations passed. **Frontend IR failed:** 59,903,734 B vs 59,663,974 B (+239,760 B). |
| D2 | Fixed-size user-trait impls and qualified associated paths. Overlapping and non-size specializations remain rejected. | 6,467 corpus cases, 28 integrations passed. |
| D3 | Named generic functions become thin function pointers only under a concrete expected `fn` type. | 6,550 corpus cases, 28 integrations passed. |
| D4 | Closed monomorphic return-position `impl Trait` (RPIT) in its declaring module. | 6,650 corpus cases, 28 integrations passed. |
| D5 | RPIT across modules and packages, including proof opacity and deferred async registration. | 6,797 corpus cases, 28 integrations passed. |
| D6 | Generic factories and inherent methods returning opaque values. Narrowed enum ghost checks follow the selected payload. | 6,896 corpus cases, 28 integrations passed. |

D2–D6 passed bootstrap convergence, runtime parity, cold builds, validator self-checks, and the performance guards in their original environments. These results are historical, not measurements on the context branch or today's master. No current CI result is implied. The later D1c compiler converged to `8beb3196fc6d0c2e7a2c4b690e366c71360aae90d1348e65136b44e398fb5f7c`; **the checked-in D1c pin still belongs to its base**. No new release assets are included. Do not assume the historical feature pins have published binaries.

## Resume implementation

1. Read the current `AGENTS.md` and `tersus/README.md`. Start from a verified master compiler and runtime. Reapply only the tip change from MT-262. Do not merge the historical branch wholesale. Preserve the live bootstrap pins as inputs, then build a new compiler and verify convergence before replacing the pin. No increase to `bootstrap/perf_budgets.json` was made or requested.
2. Resolve by behavior, not by picking either side of moved files. Check the splits into `elabstate`, `statenorm`, `checkfn`, `expcalls`, `implchecking`, `traitimplhead` and `traitimplassoc`. Audit removed imports even on clean picks. Reconcile changed arithmetic semantics, test formats and standard-library imports. Re-measure actual frontend size; later reductions on master are not evidence that D1c now fits.
3. Retain early package receiver resolution in an isolated state; carry normalized structural types back, not arena indices. Do not restore the old post-hoc symbol-renaming pass. Keep lexical state in `ImplHeaders`: enlarging `St` previously exceeded validator limits in unrelated functions. Use canonical trait self types. Match ordinary structural headers before any capped projection probe; a size mismatch on a type with a region must not copy the entire checker. On the eight-impl stress case this reduced checking from about 34 s to 3 s.
4. Keep static `Self` bound even when an argument could infer a different type. For bare receiver-bearing calls, match the actual receiver. A blanket method's own generic binder can share the impl binder's spelling without denoting `Self`. Run all five `d1c_*.tests` suites, `impl_headers`, `d1b_selector`, `blanket_impls`, `trait_objects`, `box`, and both targeted integrations. Check separate symbols in local and imported MIR. For major ports repeat independent adversarial review, full corpus and integration, self-validation, fixpoint, allocation, matched performance and IR checks.
5. Once D1c is ready, apply the single tip diff of each remaining branch in table order to the newly validated predecessor. Reconcile D2's selector and proof paths with D1c before porting D3. In D4–D6 keep carriers unboxed, nominal, non-`Copy`, hidden from proofs even inside containers, and dropped exactly once. Check both ghost-bearing and payload-free enum variants. Preserve one commit per feature. No grouping or folding has been applied here.

## Plans

- [Phases 1–3: original implementation plan](tersus-static-generics-implementation-plan.md). The branch table and restart notes supersede its old status, layout and sequencing assumptions.
- [Phases 4–6: reviewed draft](tersus-static-generics-phase4-6-implementation-plan.md). **Not an implementation spec.** No code was started. The following review findings supersede conflicting parts of the draft.

## Follow-on design review

Four reviews requested revisions. Keep argument-position `impl Trait` out of scope. Bare-type blanket impls and dynamic objects already exist; this is not a proposal for overlapping impls, general specialization, opaque aliases or dynamic dispatch of RPIT methods.

- **First, recheck the existing associated-size validator issue on current master.** On the D1b baseline, `Array::fromList` with an associated length could skip its length obligation, unlike a literal length. The historical size encoder recognized constants and parameters but lost the associated case. Recheck the encoder and `fromList` in `lib/mir/encode/composites.tersus`; require the length proof or reject unsupported sizes. Use matching, mismatched and literal-size controls. No fix is included here.
- **Trait-method RPIT:** design a single representation for hidden witnesses across parsing, checking, proof, export and import. Avoid placeholder types, duplicate exports, collisions with default-method binders and non-injective generated names. A `NoRef` bound alone does not exclude linear or ghost payloads. Cover GATs, where clauses, deferred registration and async naming. Reject unsupported captures explicitly until both sides of the contract support them.
- **Borrowed RPIT:** sequence this after trait contracts rather than as an independent sibling. Outlives bounds do not rule out exclusive loans. Preserve actual origins, allocator bindings, call-site preconditions, post-mutation opacity and erased loan markers in both transfer paths and MIR. Require a single stable scalar leaf before supporting an exclusive mutable holder.
- **Const sizes:** normalize named constants first. Support ground arithmetic with checked operations and validator-proved results. Imported const functions need a complete private dependency closure, correct arena relocation, verified preconditions and result semantics; a `const` annotation alone is insufficient. Do not discard overflow or divide-by-zero obligations during simplification. Introduce symbolic affine sizes only with typing, lowering, monomorphization and proofs working together. Defer arbitrary symbolic functions, nonlinear arithmetic, bitwise reasoning and symbolic equality syntax until separately designed.
