# Left-Right Port, Synchronization Redesign, and Mathematical Collections — Handoff Context

**Snapshot date:** 2027-01-01 · **Plan:** Revision 6 (57 slices across Phases 0–7, 83 dependency edges, 3 terminal exits `D6d1`, `D6e`, `D7e`) · **Base commit:** `5186d6db692fe6fe4bc59dfb5d91ca5155f69162`.

This directory preserves the full design, implementation plan, Round-4 adversarial review, original assumption-bearing prototype, and exact branch/commit map for resuming the Tersus synchronization and `left-right` port effort on fresh machines.

## Files in this directory

- `CONTEXT.md` — this status and branch-mapping guide.
- `tersus-synchronization.plan.md` — Revision 6 master implementation plan (57 slices, Phases 0–7).
- `SYNCHRONIZATION.md` — synchronization proof architecture design.
- `GHOST_COLLECTIONS.md` — mathematical ghost collections design (finite sets, partial maps, sequences).
- `round4-adversarial-review.md` — Wave-1-informed Round-4 adversarial review of Phases 1–7.
- `left_right_prototype.tersus` — original unsafe/assumption-bearing `left-right` prototype (`1 Block::assumeRaw + 3 assume`).

## Branch & Commit Map (`weirdev/tersus`)

All code branches below are rooted at `5186d6db692fe6fe4bc59dfb5d91ca5155f69162`.

### Completed & locally certified slices (12)

| Slice | GitHub handoff branch | Commit SHA | Parent / stack | Verification status |
| --- | --- | --- | --- | --- |
| **D0a** | `handoff/work/7c267985/sync-d0a` | `aabce71b62b6a2790863c0d961e6a12f3d3a8e86` | `5186d6db6` | Complete. 24 SC schedules, 14/14 mutants, 1M-cycle non-pinning sweep (2 slots / 0 probe pins vs. 1,000 slots / 1,997 probe pins for pinning mutant). |
| **D0b** | `handoff/work/7c267985/sync-d0b` | `910ac16ec50317a9cde6203940caa523b47fe9cd` | `5186d6db6` | Complete. 382 trust-defining bodies inventoried, indirect-authority test, LLVM controls, 65-ceiling bootstrap measurement (63/65 pass on unmodified base; `frontend.rss` -186 MiB, `compiler.val_run` -11.4 s, `link_prune` 171 allocs left). |
| **D0c** | `handoff/work/7c267985/sync-d0c` | `20bf0038f65ac6d08a29cfe0d4e91687481c5a04` | `5186d6db6` | Complete. 31/31 compiler probes, 11/11 refusal mutants, 34,650 3-reader orderings. Confirmed `transferGhostPermLoans` breaks specifically when `returnRight(&mut Frozen, ReadRight) -> ()` lands. |
| **D0d** | `handoff/work/7c267985/sync-d0d` | `32b9753a2f3b957f12a54a11c86496daec462cba` | `5186d6db6` | Complete. Live compiler probes + 8,850 valid / 70,350 rejected existential-view model. Verified `{ root: Box<Pair>, view: &'h Int }` already lowers to 16 bytes dropping only root. |
| **D0e** | `handoff/work/7c267985/sync-d0e` | `7133a6139193f24a5c9b92a2f731ac99bcb9ce19` | `5186d6db6` | Complete. 4/4 mutants reproduced. Selected one-word state selector + 2 inline `Option<Waker>` banks + segmented append-only log (250x fewer burst `Arc` clones at n=1000). |
| **D0f** | `handoff/work/7c267985/sync-d0f` | `b684a5b025e21d2c931292cf31eec2a7afc275c7` | `D0b` (`910ac16e`) | Complete (`budget-increase-approved`). Re-baselined `bootstrap/perf_budgets.json` to `5186d6db6` + ~20% coexistence headroom; 65/65 ceilings pass. |
| **D1a1** | `handoff/work/7c267985/sync-d1a1` (also `handoff/mt/MT-588-sync-d1a1`) | `01c5bf6edb71623721b9dfef8e53764bc95a4f60` | `5186d6db6` | **Stage A + A/B + 2/2 cross-family reviews clean.** Fixes 3 sequence-fact bugs + 2 P1 binder-capture bugs + 18 `std` two-range frames. `T1==T2==T3` (`5d000a86…`), `R1==R2==R3`, `validate-self`, 9,108/0 corpus, 10/10 integration, subprocess suites, `lint` 0, `check-ir` OK, A/B `-8.1%` wall / `-17.6% val_encode` / `-14.4% val_run`. |
| **D1a** | `handoff/work/7c267985/sync-d1a` | `a17a24622fdfdb063ae88a5864baa59d3fcae01e` | `D0f-base` (`e0657442`) | Stage A certified. `T1==T2==T3` (`33d8cb9c…`), `R1==R2==R3`, `validate-self`, 9,143/0 corpus (+60 `sync_math` cases), `lint` 0, `check-ir` +0.3%, `check-alloc` +0.0%, `summarize-unit` 3/3. |
| **D1b** | `handoff/work/7c267985/sync-d1b` | `bad0e4d77f4351f8d4a5c2b3aecde1ee3a996730` | `D1a` (`a17a2462`) | Stage A certified. Staged framed batch reader + closed collection-law summary schema. `T1==T2==T3` (`97ade3fb…`), `R1==R2==R3`, `validate-self`, 9,143/0 corpus, `wire_template_bounds`, `lint` 0, `check-ir` +0.2%, `check-alloc` OK, `summarize-unit` 3/3. |
| **D2a** | `handoff/work/7c267985/sync-d2a` | `6fd9ba0c4c4f46625c9d587c583036c42e80c7c5` | `D0f-base` (`60b4426b`) | Stage A certified. Typed atomic operation/order-pair table, pre-wrapper contracts, 1:1 IR emission. `T2==T3` (`7e2d2fd2…`), `R2==R3` (`06cedede…`), `validate-self`, 9,170/0 corpus (+87 `sync_events`), `sync_ir.py` 4/4, `check-alloc` +0.0%, `summarize-unit` 3/3. |
| **D2a1** | `handoff/work/7c267985/sync-d2a1` | `7c0a0487c981ef563ea2369a2d872e87a1061f39` | `D2a` + `D0b` `sync_baseline.py` | Stage A certified. Lineage/consumption checks + exhaustive per-body 387-std/12-compiler `sync_baseline.py` audit (adding `addrCopy`/`writeBytes`). `T1==T2==T3` (`f7d7bcdf…`), `R1==R2==R3` (`06cedede…`), `validate-self`, 9,194/0 corpus, `sync_ir`, `sync_baseline --full-compiler` OK, `check-ir`/`check-alloc` OK. |
| **D4a** | `handoff/work/7c267985/sync-d4a` | `ce9890ba77a05737fbd220c178d6fc0d7aba28fc` | `D0f-base` (`b3560483`) | Stage A built (`T2==T3` `e94043b9…`, `R2==R3`, `validate-self`, 18/18 new regressions pass, 85/85 integration, `summarize-unit` 3/3). **4 cases in `tests/corpus/async_await.tests` (lines 530, 618, 1687, 2058) still expect old delayed drop order** (`XY1XYZ2` vs. lexical `XY1XY2Z`); update those 4 expectations to hit 0 corpus failures. |

### In-progress WIP snapshots (2)

| Slice | GitHub handoff branch | Snapshot SHA | Base | Current state |
| --- | --- | --- | --- | --- |
| **D1b1** | `handoff/work/7c267985/sync-d1b1-wip` | `ffe3ecd7478f81918e293b5f6fcc61532b382e1c` | `D1b` (`bad0e4d7`) + `D1a1` (`01c5bf6e`) | **Passed `STAGE_A_FIXPOINT_OK summarize_fail=0`** (`T3=64393ff8…`, `R3=80847128…`); post-fixpoint `tests.sh` running when snapshotted. |
| **D2a2** | `handoff/work/7c267985/sync-d2a2-wip` | `a7f11d92ba58883c8aa967a6baef80257e62f48e` | `D2a1` (`7c0a0487`) | All 22 source/doc files implemented (`lib/mir/verify/sealed.tersus`, 32-round fixed-point implicit-drop discovery in `M/mono/mono` & `M/validationmono/mono`, `MIR.md`); dev test cases running prior to Stage A when snapshotted. |

### Remaining slices (43 of 57 not started)

- **Phase 1 remaining (5):** `D1b2` (after `D1b1` — unlocks `D2b`), `D1c`, `D1d`, `D1d1` (dedicated symbolic-coverage gate), `D1e` (two-log simulation theorem).
- **Phase 2 remaining (8):** `D2a3` (after `D2a2`, starts fixture confinement in isolated internal entry point), `D2b` (joins `D2a3` + `D1b2`), `D2b1`, `D2c`, `D2c1`, `D2d`, `D2e`, `D2f`.
- **Phase 3 (5):** `D3a → D3a1` (needs `D2e`, `D1d1`), `D3b → D3b1` (needs `D2e`), `D3c`.
- **Phase 4 remaining (7):** `D4b` (needs `D2a3`), `D4c` (needs `D0c`, `D2f`, `D4a`, `D4b`, `D1c`), `D4c1`, `D4d` (needs `D0d`, `D4c` + external parser/elaborator HRTB), `D4e`, `D4f` (needs `D4c1`, `D5d`), `D4f1` (needs `D4f` + external Send/Sync).
- **Phase 5 (5):** `D5a`, `D5a1`, `D5b`, `D5c`, `D5d`.
- **Phase 6 (5):** `D6a`, `D6c`, `D6d`, `D6d1`, `D6e`.
- **Phase 7 (8):** `D7b`, `D7d`, `D7a1`, `D7a`, `D7b1`, `D7c`, `D7d1`, `D7e`.

## Resume Order on New Machines

1. **Land `D1a1` (`sync-d1a1`) and `D0f` (`sync-d0f`, `budget-increase-approved`) first** (plus `D0a`–`D0e` whenever convenient; each needs 2 independent reviews before landing — `D1a1` already has 2/2).
2. **Finish `D1b1` → implement `D1b2`** (`sync-d1b1-wip` already passed bootstrap fixpoint).
3. **Finish `D2a2` → implement `D2a3`** (`sync-d2a2-wip` has the implementation ready for Stage A).
4. **Once `D1b2` and `D2a3` finish**, run **`D2b → D2f`** (and **`D4b`**) in parallel with **`D1c → D1d/D1e → D1d1`**.
5. **On `D4a` (`sync-d4a`):** update the 4 delayed-drop expectations in `tests/corpus/async_await.tests` (lines 530, 618, 1687, 2058) and re-verify 0 corpus failures.
6. **Pre-existing follow-up noted in `D1a1` review:** `inAssume` evaluating `push(a, 0)` unconditionally under an empty `forall i in 0..0` range (`lib/mir/encode/proofs.tersus:1005–1020`, `sequence.tersus:56–73`) and narrowing `LANGUAGE.md:1917` literal-exclusion wording to pairwise equality.
