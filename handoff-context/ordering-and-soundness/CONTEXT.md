# Ordering Traits, V1 Proof Independence, and Standalone Soundness Fixes — Handoff Context

**Snapshot date:** 2027-01-01 04:00 UTC  
**Primary implementation base:** `bd19105eeb26c6e784b4e0b801ab94f9c917b471` (with `s4`/`s6` prerequisites developed on `526acf470ce0ae4d7d5f9184537eee7d806fb590` and `MT-587` staged on `cfac5589b63c3d702e460a4d4b2509705af0a932`).  
**Companion documents in this directory:**
- `tersus-ordering-traits-implementation-plan.md` — master plan for `PartialEq`, `Eq`, `ExactEq`, `PartialOrd`, `Ord`, typed `axiom`/`proof` declarations, and staged V1 proof independence.
- `tersus-v1-experiment.md` — decision record freezing `R11` and `C2` (`no-go`) and establishing the typed-axiom + staged-V1 architecture.

---

## 1. Branch and Commit Map

All branches below are pushed under `handoff/` on `weirdev/tersus` (no PRs opened, no CI triggered).

| Track / Slice | GitHub Branch | Commit SHA | Base SHA | Review & Gate Status |
|---|---|---|---|---|
| **`s2`** (proof callee arg-type mismatch) | *(already on `master`)* | `4b0f9ee28` | — | **Landed on `master`.** |
| **`s5`** (`MT-587`, builtin rule name shadowing) | `handoff/mt/MT-587-fix-proof-rule-builtin-name-shadowing` | `cec985131f0a1ffea3ebc073f2de8f975da85bbe` | `cfac5589b63c` | **2/2 APPROVED; full Stage A passed on `526acf47`; Lean Stage B passed on `cfac5589b63c` (+380 B seed, 47/47 new cases, `check-alloc` 19/19, `protected_payload_units`).** Needs rebase onto current `master` before opening PR. |
| **`s3` prereq 1** (`with`-block assignment scan v4) | `handoff/work/0e9b7049/s3-prereq-with-block-scan-v4` | `89f5358d48157f286a97759731136d47e5bcf9a0` | `bd19105eeb26` | **2/2 APPROVED (0 blockers).** −6,785 B frontend IR, 9,447/9,447 corpus, 14/14 mutants. **In-flight:** full Stage A (16-shard corpus, 10 integration buckets, `ab`, verified 4-CPU cold/warm RSS) running now. |
| **`s1` narrow v3** (user proof-only generics) | `handoff/work/0e9b7049/s1-proof-only-generics-v3` | `116bd363f0b55d57c1b70a888f0e6f3cfb811156` | `bd19105eeb26` | **2/2 APPROVED (0 blockers).** 0 B frontend IR delta, 9,532/9,532 corpus, 10/10 CI integration buckets. **Next:** full Stage A (16-shard corpus, `ab`, verified 4-CPU RSS — watch warm emitter RSS headroom). |
| **`s3` prereq 2** (associated-size identity v2) | `handoff/work/0e9b7049/s3-prereq-assoc-size-identity-v2` | `3b3f09d63baaa8e27cd15985dbdf3cb0b75f1586` | `bd19105eeb26` | **1/2 approved on v2 (−104,509 B frontend IR, 9,459/9,459 corpus).** **In-flight (v3):** fixing 4 blind-review edge cases (cycle guard on `T: Sz<Array<Int, T::W>>`, `const n` in bounds, body-local `let b: Array<Int, T::W>`, nested lifetime key parity & fail-closed MIR decoding). |
| **`s4` prereq** (trusted-clause cast & call checks v2) | `handoff/work/0e9b7049/s4-prereq-trusted-clause-casts-v2` | `971c1ca2b2a1eea032af68da2698054e56c8a90c` | `526acf470ce0` | **1/2 approved on v2 (0/224 call-in-clause false accepts; 0/180 false, 42/42 true, 69/69 `s4` cases in scratch composition with `s4`).** **In-flight (v3):** emit Boolean `IsVariant(e) = true` alongside `AssumeVariant` (matching `checkForallGuard`), add `instanceTargets` call detection, run full corpus incl. `variadic.tests:518`. |
| **`s6` prereq** (proof-call method bounds v2) | `handoff/work/0e9b7049/s6-prereq-proof-call-where-v2` | `389f26c895c4560bd97d59388b8d8afe56f6337e` | `526acf470ce0` | **v2 resolved both v1 blockers (9,350/9,350 corpus, 39/39 mutants, 22,494 B frontend headroom).** **In-flight (v3):** unconditionally freshen all method binders (type/size/lifetime) before normalization to close `Base<E = P>` capture, and fail closed on any unresolved pending equality on both generic and non-generic `ghostCall` paths. |
| **Typed `axiom` & `proof` declarations v2** | `handoff/work/0e9b7049/typed-axiom-and-proof-declarations-v2` | `d7a758d04f96c4857d924d4000138163d73ef85e` | `bd19105eeb26` | **v2 passed 9,468/9,468 corpus, 13/13 mutants, +50 B frontend over v1, 0 weakened migrated assertions across 365+ tests.** **In-flight (v3, emitter-only):** refuse any cycle through `rewrite` even with `shrinks`, reject non-function-constant local shadowing in `ruleTarget`, and stop `quantifiers.tersus` from hoisting `push` cap assumptions out of vacuous `forall 0..0`. |
| **V1 Slice 1** (direct proof independence v1) | `handoff/work/0e9b7049/v1-slice1-direct-proof-independence-v1` | `8a3aa8f2257a188de34ca9ac5ad55664e2be86f4` | `bd19105eeb26` | **v1 passed 9,423/9,423 corpus + 10/10 integration + flat RSS, but adversarial probing discovered a real measure-laundering exploit on `bd19105ee` (8/8 pure-typed false twins with `shrinks 2 -> 1` across generic/stub edges promise 7 and print 8).** **In-flight (v2):** retain `checkedDecrease` edges in the SCC graph and keep induction only when every edge inside the SCC is a verified strict decrease between concrete measured frames. |
| **`s3` R5** (contract proof-var types) | `handoff/work/0e9b7049/s3-contract-proof-var-types-r5-frozen` | `f85223ba51d916458a9c48b2a3eb3ca3f25da7e3` | `80517113cef8` | **Frozen reference.** Restack only after `with`-block scan + associated-size identity land and frontend IR headroom is verified. |
| **`s4`** (enum field projection) | `handoff/work/0e9b7049/s4-enum-field-projection-blocked` | `cde1a60078341fa5f472143a84be3c206ab0e501` | `526acf470ce0` | **Blocked on `s4` prerequisite.** Standalone `cde1a600` introduced 16 false accepts (incl. 2 checked-runtime segfaults) when `appendAssumedPrefix` dropped `RequireVariant`; scratch composition with `s4` prerequisite cuts false accepts to 0/180 and passes 69/69 `s4` cases. |
| **`s6`** (trait contract param unification) | `handoff/work/0e9b7049/s6-trait-contract-params-blocked` | `40e0994672fe80f90a22edbeb1f4d34d9de5817d` | `526acf470ce0` | **Blocked on `s6` prerequisite.** Restack strict trait-contract argument unification on top of `s6` prerequisite v3 once it clears 2/2 reviews. |
| **`MT-455` (`S0`)** (array equality) | *(no staged bundle on disk; parked)* | `8b93ffdd` *(blocked)* | `f0e77606` | **Parked / blocked.** Independent review found an unsound array-length inference rule; independent of ordering traits. |

---

## 2. Active In-Flight Work (continuing; branches will be updated as each settles)

1. **`with`-block scan v4 (`89f5358d`):** running full local Stage A (16-shard corpus, all 10 integration buckets, `ab`, verified 4-CPU cold/warm RSS).
2. **Associated-size identity v3:** fixing the 4 blind-review findings above on `bd19105ee` (preserving the ~104 KB frontend IR savings).
3. **Typed `axiom` & `proof` declarations v3:** fixing the 3 emitter-only findings above on `bd19105ee`.
4. **V1 Slice 1 v2:** fixing measure laundering across generic/stub SCCs on `bd19105ee` and adding the 8 measure-laundering twins as corpus regressions.
5. **`s4` prerequisite v3:** mirroring `assumeVariantPredSteps` + `instanceTargets` + full corpus on `526acf47`.
6. **`s6` prerequisite v3:** unconditional method-binder freshening + fail-closed `settleCallProjs` on `526acf47`.

---

## 3. Separate Tracked Follow-Ups (Not Started)

- **Preexisting `by { ... }` lemma resolution soundness bug:** Spotted during blind review of `s1` v3. `resolveProofByCallee` → `resolveProofCalleeNameInTable` (`lib/mir/encode/checks.tersus:1491–1517`) resolves a lemma call inside `by { ... }` to a sole monomorphized instance by base name without type/size matching. A real caller creating an `Array<Int, 1>` instance lets `by { len(a); }` borrow `size(a) = 1` for an `Array<Int, 3>` argument and prove `1 = 2`. Fix by resolving lemma calls through type-directed `monoByBase` or checking exact parameter types.
- **V1 Slice 2 (`V1b`):** Specialization/invariant provenance and positive elision marks (after Typed rules + V1 Slice 1 land).
- **V4 (`g2n`):** Non-circular pruned library generics (`--std-root` proof ownership) kept separate from per-program std revalidation.
- **Ordering traits (`0a`, `0b`, Diffs 1–5):** `PartialEq`, `Eq`, `ExactEq`, `PartialOrd`, `Ord`, primitive impls, and `< <= > >=` operator integration (gated on V1 proof independence).

---

## 4. Recommended Resumption Order

1. **Land the 3 already 2/2-approved fixes first:**
   - `s5` (`MT-587`, `cec98513`) — rebase onto current `master` and run Lean Stage B.
   - `with`-block scan v4 (`89f5358d`) — finish Stage A, rebase onto `master`, and submit.
   - `s1` narrow v3 (`116bd363`) — run Stage A (verify 4-CPU warm/cold emitter RSS), rebase onto `master`, and submit.
2. **Finish 2/2 review + Stage A for the 5 in-flight v2/v3 revisions** (associated-size v3 first among frontend commits to lock in ~104 KB of frontend IR headroom, then typed `axiom`/`proof` v3, V1 Slice 1 v2, `s4` prereq v3, `s6` prereq v3).
3. **Restack blocked follow-ons** (`s4` projection on `s4` prereq, `s6` strict unification on `s6` prereq, `s3` on `with` + associated-size prereqs) and fix the `resolveProofByCallee` lemma-resolution bug.
4. **Proceed to V1 Slice 2 → Ordering Traits (`0a`, `0b`, Diffs 1–5)** per `tersus-ordering-traits-implementation-plan.md`.
