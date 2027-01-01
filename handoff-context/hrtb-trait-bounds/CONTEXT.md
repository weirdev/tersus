# Higher-Ranked Lifetime Bounds (`for 'a:`) — Handoff Context

- **Plan:** `handoff-context/hrtb-trait-bounds/hrtb-plan.md` (v4, approved after two adversarial reviews).
- **Approved syntax:** `for 'a:` / `for 'a, 'b:` (mandatory colon terminating the lifetime binder list; no angle brackets, no colonless alias).

## Status by PR

| PR | Scope | Status | GitHub Branch / Commit |
|---|---|---|---|
| **PR 1** (`MT-431`, PR #771) | AST, parser (`for 'a:`), interface wire codec, elaborator plumbing | **MERGED** on `master` | `f100d26710f25f856951a177fce2f55f41690ea6` |
| **PR 2** (`MT-438`, PR #784) | Isolated universal proof engine (`lib/elaborate/quantproof.tersus`) & fixed-point bound inference (323/323 proof-engine assertions, all Codex P1/P2 findings resolved) | **MERGED** on `master` | `b4ac2f3a16a50745234847ff9cac8e03582bc5fd` |
| **PR 3** (`MT-446`) | Generic functions, body assumptions, and call-site proofs | Certified on `f100d267` + ported in 4-PR Car | `handoff/mt/MT-446-hrtb-pr3-generic-fn-bounds` (`0703e590a43116d31248cc56e00f2fda255b71e2`) |
| **PR 4** (`MT-454`) | Structs, enums, conditional impls, supertraits, trait methods, and `async fn` | Certified on `f100d267` + ported in 4-PR Car | `handoff/mt/MT-454-hrtb-pr4-structs-enums-impls-traits-async` (`f97a76d2dd8846f0e6255942b2270e03a6fcb9a6`) |
| **PR 5** (`MT-508`) | Callable bounds and closures (`for 'a: Fn(...)`) | Certified on `f100d267` + ported in 4-PR Car | `handoff/mt/MT-508-hrtb-pr5-callable-bounds-closures` (`f8e74cd3aaac91ea294afef138dac83b7047cc55`) |
| **PR 6** (`MT-526`) | Direct named lifetime-generic functions for higher-ranked `Fn` bounds | Certified on `f100d267` + ported in 4-PR Car | `handoff/mt/MT-526-hrtb-pr6-direct-named-fn-args` (`8f5fbff2f8d87b600bf0e6dd889c342da78cc5e9`) |
| **4-PR Car (on `b4ac2f3a`)** | Combined PRs 3–6 ported onto `b4ac2f3a` (`177/177` `higher_ranked_bounds.tests`, `160/160` `closures.tests`, `18/18` `where_soundness_prereqs.tests`, `check-hrtb-pr1.sh`, `check-hrtb-pr2.sh`, `check_format.py`, `perf_guard.py lint --strict-base` 0 anti-patterns) | Test-green; `frontend.ll` over budget (`61.87 MB` vs `59.66 MB`) | `handoff/work/207bc49b/hrtb-car-pr3-pr4-pr5-pr6-b4ac` (`865458ab3747625b703f36179bcf19022ba863c3`) |
| **4-PR Car (on `7b2494b6`)** | Combined PRs 3–6 rebased onto `7b2494b6` (Merge #351, post-`a49e9c5d` `&mut St` helpers and linear-async Phases 2A–3A); elaborates and validates cleanly | Validated Stage-1 pre-trim snapshot (`frontend.ll = 61.12 MB` vs `59.66 MB`) | `handoff/work/207bc49b/hrtb-car-pr3-pr4-pr5-pr6-7b24` (`b44512fe7bf058b1f42a100b7db9fe1f1a46b373`) |
| **PR 7** (WIP) | Quantified lending GAT subjects, GAT `where`-domain checks, and MIR pipeline soundness (8 MIR modules + elaborator + 10 PR 7 corpus tests) | WIP on `8f5fbff2`: `6/10` passing; all 4 quantified lending GAT tests pass elaboration cleanly | `handoff/work/207bc49b/hrtb-pr7-quantified-lending-gats-mir-wip` (`66499dc50c9cf9aa6987a814805879222bbf773f`) |
| **PR 8** | Integration, adoption, documentation, and performance audit | Not started (depends on PR 6 & PR 7) | See `hrtb-plan.md` |

## Technical Notes & Findings for Resumption

### 1. `frontend.ll` IR Budget (`59,663,974 B` ceiling in `bootstrap/perf_budgets.json`)
- On `b4ac2f3a`, wiring PR 2's previously-unreachable `lib/elaborate/quantproof.tersus` (109 functions, ~0.85 MB) plus PRs 3–6 (~1.35 MB across ~440 functions) pushed `frontend.ll` to `61,865,507 B` (`+2.20 MB` over budget).
- On `7b2494b6` (after `a49e9c5d` shrank `master`'s `frontend.ll` to `56.1 MiB`), the cleanly rebased 4-PR Car stands at `61,121,087 B` (`+1.46 MB` over `59,663,974 B`; `compiler`, `emitter`, and combined `tersus` all pass `check-ir`, with `0` `clone.*` helpers).
- **Important measurement:** On `7b2494b6`, `builtintable.tersus` (`0.83 MB`), `invariants.tersus` (`0.81 MB`), and `derive.tersus` are already at or below the trimmed sizes from the old `f100d267` stack, so re-porting those trims yields little.
- **Recommended path forward for the 4-PR Car:**
  1. First check whether `master` has since landed additional `frontend.ll` IR reductions (e.g., the queued Native ABI Car's `-1.98 MB` `frontend.ll` trim). If so, rebasing `handoff/work/207bc49b/hrtb-car-pr3-pr4-pr5-pr6-7b24` onto newer `master` may immediately satisfy `check-ir 4/4 OK` with zero extra churn.
  2. Otherwise, continue trimming `frontend.ll` via a shared `Int`-indexed pool map (`data::poolmap::PMap<V>` using one `HashMap<String, Int>` index + `List<PEntry<V>>` pool, saving ~30–45 KB per `HashMap<String, X>` monomorphization on `St`), deduplicating `quantSuperAssocEq` / `quantProjDeclBoundInner` / `quantSupersWithBinders`, or splitting PRs 3–6 cleanly if needed.
  3. Never raise `bootstrap/perf_budgets.json` ceilings without explicit owner approval (`budget-increase-approved`).

### 2. Checked `Int` Overflow & Validator Diagnostics on Modern `master` (`>= b4ac2f3a`)
- Since commit `40dd32d0`, the formal validator requires proof that runtime `+`, `-`, `*` cannot overflow `i64`:
  - Use `+|` / `-|` / `*|` for unbounded runtime counters (e.g., `st.next = qid +| 1`).
  - Keep `+ 1` for loop counters bounded by the loop condition (`+|` breaks `affirm i >= 0` invariants).
  - Use wrapping `*%` / `+%` for hash digests (`fnContractDigest` products stay `< 2^56`).
  - Proof contexts (`affirm`, contracts, `ghost fn`) remain exact arithmetic.
  - All 177 cases in `tests/corpus/higher_ranked_bounds.tests` and the `LANGUAGE.md` example on the `b4ac` and `7b24` branches already include this adaptation.
- **Diagnostic note:** When a frontend validation proof fails on the full ~6,900-function `lib/elaborate` unit, `E0`'s `readRecord` caps MIR text lines at `1,000,000 B` while `frontend`'s `shared` record is `~1.2 MB`, causing `fetchFailureNote` to report `"validation note worker failed or returned malformed output"`. Temporarily raising the `1,000,000` line limit in a local diagnostic binary reveals the exact failing function name and obligation.

### 3. PR 7 WIP Remaining Work (`handoff/work/207bc49b/hrtb-pr7-quantified-lending-gats-mir-wip`)
- All 8 MIR modules (`analysis/types`, `moves/domain`, `encode/{program,request}`, `validationmono/mono`, `erase/erase`, `ownership/{common,reachrows}`, `full/names`, `copies/calls`) and elaborator GAT `where`-domain + quantified lending GAT changes are implemented and compile cleanly.
- `6/10` PR 7 tests pass (`pr7: GAT where T: Permit accepted`, `pr7: reject GAT where T: Permit violation in annotation`, `pr7: reject GAT where violation in unannotated return`, `pr7: reject stricter impl GAT where bound`, `pr7: reject static-only Measure impl for quantified lending GAT`, `pr7: reject overlapping mutable loans through Wrap<I::Item<'a>>`).
- All 4 remaining tests (`sumTwo`, `sumQual`, `readBoth`, `badProof`) already pass elaboration cleanly; only 2 small fixes remain:
  1. **`lib/mir/ownership/common.tersus:906` (`typeHasMutRefStep`) / `lib/mir/moves/domain.tersus:1033` (`mutableHolderLoan`):** Adding `|| t is Type::TProj` unconditionally to `typeHasMutRefStep` made MIR `moves` treat a `TProj` returned from `&self` (`lend(&'a self) -> Self::Item<'a>`) as holding a `&mut` loan on `it`, triggering a false move error on `it.lend().measure()`. Scope mutable-holder-loan classification for `TProj` to loans whose source borrow is actually mutable (`&mut` / `q.hasMut`), keeping overlapping `&mut` loans through `Wrap<I::Item<'a>>` rejected while allowing successive `&self` loans.
  2. **Test #10 (`pr7: reject unsound proof preservation across opaque GAT mutation`):** Change `affirm *x = before;` to `affirm *x === before;` (generic `I` has no `Eq` bound).
- After fixing those 2 items, rebase PR 7 onto the landed 4-PR Car (applying `b4ac` checked-Int overflow conventions), run full Stage A certification (`T1 == T2`, `validate-self`, integration suites, 16-shard corpus, `check-ir`, `check-alloc`, `ab`, `check_format.py`, `perf_guard.py lint --strict-base`) and 2 independent cross-family reviews, then proceed to **PR 8** (docs, adoption, diagnostics, performance audit).

## Next Steps on the New Machine
1. Fetch `origin/master` and check current `frontend.ll` headroom.
2. Rebase `handoff/work/207bc49b/hrtb-car-pr3-pr4-pr5-pr6-7b24` (or the subsequent `PMap`-trimmed snapshot if pushed) onto latest `origin/master`, ensure `check-ir 4/4 OK`, run Stage 2 (`T1 == T2`), `check-alloc`, `ab`, `validate-self`, and full corpus/integration certification, and merge the 4-PR Car (PRs 3–6).
3. Apply the 2-line PR 7 MIR fix on `handoff/work/207bc49b/hrtb-pr7-quantified-lending-gats-mir-wip`, rebase onto the merged Car, run full Stage A certification + 2 independent reviews, and merge PR 7.
4. Implement, certify, review, and merge PR 8 per `hrtb-plan.md`.
