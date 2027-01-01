# Tersus synchronization: Wave-1-informed Round-4 adversarial review (Phases 1–7)

**Pause Phase 1–2 compiler expansion until two prerequisites land: (1) targeted performance-headroom reclamation (`link_prune`, intrinsic tables, `frontend.rss` / `compiler.val_run` diagnosis) and (2) Revision 5 folding the concrete compiler, validator, and algorithm adjustments below.** None of the five architectural decisions failed, and Wave 1's chosen algorithms (`D0a` non-pinning sweeps, `D0c` frozen-owner lending, `D0d` 16-byte projected views, `D0e` two-bank + segmented log) remain viable — but the actual measurements and live probes from Wave 1 exposed five concrete obstacles that Revision 4 did not anticipate.

Reviewed 2026-12-31 against Revision 4 (`991b3b97…`), [Wave 1 status](CONTEXT.md), and baseline `5186d6db6`. Paths are relative to `tersus/`. Five independent read-only reviewers (Claude + GPT) examined Phases 1–7; Revision 4 remains unchanged.

## 1. Performance & Budget Survival (`D0b` empirical crunch)

D0b's fresh-cache bootstrap measurements show Revision 4 **cannot survive `bootstrap/perf_budgets.json` as sequenced**. The tightest limit is the validator-compile workload (`llvm lib/validation/driver.tersus`), not frontend IR:

| Binding ceiling | Actual remaining (`5186d6db6`) | First slices to break it |
| --- | --- | --- |
| `frontend.rss_kb` | **−186 MiB** (`8,586 / 8,400 MiB`) | Already failing on unmodified base (blocks Merge Train preflight) |
| `compiler.val_run_s` | **−11.4 s** (`191.4 / 180 s`) | Already failing on unmodified base (blocks Merge Train preflight) |
| Driver `link_prune` | **171 allocs** (`786,829 / 787,000`) | **D1b** (~46 allocs / validator line → ~4 lines!) |
| `fe_elaborate:validation` | **945k allocs** (and `opt_inline` 7,286) | **D1c–D1e** (~650 validator lines), then **D2c** |
| `ir.frontend.bytes` | **1.10 MB** (`58.57 / 59.66 MB`) | **D1a–D2b** (~225 avg functions; `D4c` alone ~65 KB in builtin tables) |
| Corpus `fe_elaborate` / `fe_lower` | **2,115 / 2,581 allocs** | **D1a**, **D2c**, **D4a** |
| `ir.emitter.memcpy` | **1,982** | **D2d** (18 `M/` files) |

D0b's proposed 80%-share table in `PERFORMANCE.md` gives Phase 1 only **17 `link_prune` allocs** and **109 KB frontend IR**, so splitting remaining margin by phase share is unworkable.

**Concrete reclamation slices to insert BEFORE `D1a`/`D1b`:**
1. **`link_prune` sink rewrite (`M/reachability/prune:81,484–502,523,1046,1154,1223,1320,1461`):** push reachable names directly into the work queue (cloning only unseen names) instead of building and re-cloning intermediate lists in `addTexts`, `typeNames`, `ownerNamesWith`, `reachableFunctionTypesWith`, `functionImagesWith`, and `constantRootsWith`, plus removing whole-set `clone(fns)`. Estimated saving: **~250k–400k allocations (30–50% of 787k)**.
2. **Intrinsic-table deduplication (`lib/data/intrinsics/intrinsics:664,1781,2060,2690`, `E/builtintable:1033–1307`):** replace duplicated `astPrimFromStr` (234 KB × 3 units) and `mirIntrinsicFromStr` (149 KB × 2 units) string matchers with tag decoders + lookup, and make `uninitWordIntrinsicEntries` (250 KB) table-driven. Estimated saving: **~0.45–0.55 MB frontend IR** and **~0.3 MB each in compiler & emitter** (also making new builtins cheap!).
3. **Phase-level RSS + CI-class 3-run median diagnosis** for `frontend.rss` and `compiler.val_run`, plus `fe_elaborate` allocation-site profiling.
4. **Ratchet hazard:** never run `perf_guard.py ratchet --write` today — it resets every ceiling to `measured + 8%`, which would *raise* `link_prune` (~850k) and `fe_elaborate:validation` (~26.8M), violating the one-way ratchet. Tighten reduced metrics by hand only.

## 2. Phase 1–3 Validator, Templates & Proof-Call Realities (after `D1a1`)

- **Collection laws silently disappear across helper/proof calls (`D1b`–`D1e`).** Three real barriers in `5186d6db6`: (1) `M/encode/quantifiers:126–145,243–244` drops ordinary bound templates at positive inline depth (incremented by proof calls at `calls:1145–1146`); (2) `calls:1127–1146` and `loops:281–292` can omit nested postconditions; (3) `proofs:910–938,1095–1103` silently discards unmatched builtin quantified postconditions. **Fix:** `D1b`/`D1b2` must carry **typed, closed collection-law summaries with explicit witness instantiation independent of inline depth**, refusing unsupported required summaries with a diagnostic.
- **Binder hygiene before collection identities (`D1a1`–`D1b2`).** Predicate substitution (`lib/parser/syntax/proofs:1457–1515`) and canonical models (`M/encode/models:1433–1565`) both suffered binder capture. Fix both in `D1a1` (in progress) and require one resolved lexical binder representation across checking, dependency analysis, and retention before `D1b2`.
- **Guarded definedness before materialization (`D1b2`/`D1d`/`D1e`).** `V/saturation:112–164,193–207,393–416` materializes applications and builtin consequences before testing instance guards. Validate guards in dependency order against previously established facts first; never let a partial lookup justify its own membership.
- **Saturation is not an induction engine (`D1c`/`D1d`/`D3a1`/`D4c`/`D6e`).** Real limits are **32 nonconstant guard seeds**, **96 matched templates**, **240 instances/round**, and **12 rounds**, triggering only on direct indexed reads or qualifying guard symbols (`V/saturation:287–356`). Restore a dedicated symbolic-coverage gate (one-step prefix extension + reverse registration→slot coverage keyed by generation) rather than relying on saturation, separate mathematical append completely from physical `2^48` push (`M/encode/sequence:56–73`), and prove a reusable one-step two-log simulation theorem that `D6e` instantiates instead of rediscovering.

## 3. Phase 2 Authority Isolation vs. D0b's 382 Trust Bodies (`D2a1`–`D2e`)

- **P0 — `D2a2` is infeasible as one slice.** D0b found **382 trust-defining bodies** reaching **1,205 functions** via `S/sys/linux`, **545** via `S/sys/mem`, plus `S/fs/fs:598–629` (`readFileWithHint`, omitted from `D2a1`/`D2a2`!) mixing allocator reconstruction, raw callbacks, and `refAddr(&probe)`. Symbolic byte-range inference over all 382 bodies would break legacy callers and blow the remaining budget.
- **Minimal sound replacement for `D2a2` (split into 3 testable steps):**
  1. **Closed-world effect summaries for registration-bearing programs only** (covering *all* concurrently reachable code — sibling threads, callbacks, generated drops, shutdown — while leaving unrelated legacy programs unchanged; unknown ops or unresolved calls refuse admission).
  2. **Seal a small audited runtime interface** pinned to exact defining bodies, dependency identities, and runtime/ABI digests, requiring typed linear lineage/generation/range/mode at crossings (no module-name exemptions). Also fix `sync_baseline.py:142–146`, which currently omits `AddrCopy` and byte-output intrinsics (`M/emit/operations:286–300,742–748`) and checks aggregate counts rather than per-body identity.
  3. **Initially admit only fresh, stable, whole `System` allocations** (deferring custom allocators and bulk region frees in `S/alloc/alloc:133–188,866–878`).
- **P0 — Start fixture confinement at `D2a3`, not `D2c`.** Keep registration inside a separately built internal test entry point (private disposable workers/catalogs, guarding physical & logical pre-encode hits, partial-success marker publication, standalone emission, and fixed-point/refusal drop discovery beyond 4 rounds in `M/mono/mono:1200–1252`, plus banning legacy ghost ops from carrying new authority until `D2f`).
- **P0 — Complete `D2e`'s LLVM gate.** Cover loan-ending stores, nested calls, `&mut`, in-place drops, and `readonly` (not just RMW `&T` params); enforce the clang version range inside `compiler/bootstrap/toolchain:46–75,203–220` (not just `bootstrap/build.sh`) before object-cache reuse; verify optimized objects; pull SC `inttoptr` provenance/alignment checks forward from `D3b1`.

## 4. Phase 4 Lending & Projection Compiler Mechanics (after `D0c`/`D0d`)

- **`D4c` — The borrow-escape hole opens in TWO places, and `Frozen`/`ReadRight` must be flat builtin types.**
  1. Moving a borrowed right succeeds because `M/moves/engine:571–577` exempts `(lIsGhostPerm && !row.mutable)` on every ghost callee (`enginecalls:887`) and every ghost merge (`engineassign:1632–1642`), *before* `transferGhostPermLoans` (`:601–633`) drops the loan on a unit return. **Fix:** make `returnRight`/`thaw` `MirIntrinsic`s outside `isGhostMerge`, and make `transferGhostPermLoans` refuse non-perm destinations.
  2. Keep `Frozen` **out** of `isCellOrPermType` (`enginecalls:632–639`, `types:1042`) — otherwise `&mut Frozen` silently skips reference-store escape checks!
  3. Make `Frozen<P>` and `ReadRight<T>` **builtin types** (so even the defining module cannot mint duplicates), adding explicit rows in `types:1269–1292`, `moves/operands:216–232`, `verify/intrinsics:320–330`, and `erase/erase:1661ff`. Make `k` and `i` ghost observer functions (`encode/specs`) so `ReadRight<T>` is **flat over `T` only** (`Frozen<ReadRight<T>>` → `ReadRight<T>`, avoiding unbounded polymorphic recursion!).
  4. `D4c1` cannot call `issue(&mut Frozen)` through `enter(&'rh self)` directly (D0c probe 3); state explicitly that reader-local invariant state relies on `D2f` local invariants and add a `&self` refusal probe.
- **`D4d`/`D6d1` — Loan packing belongs in `MirMoves`, NOT `ownership/refwrites`, and must test a `ReadRight` root.**
  - D0d's two refusals come from `lentAndMoved` (`moves/engine:736–770`, prefix `overlaps` at `base:418`) and `checkReturnTerminator` (`enginecalls:1070–1088`). Implement packing as a self-rooted `FieldLoanEntry` on `dest.view` (`domain:176`, `enginecalls:334–395`), plus (a) deref-stability non-overlap on `Box` and `ReadRight` roots, (b) **unpacking on `takefield`** moving the view's loan onto the unpacked right local so `returnRight` refuses until the view is dead, (c) a **`ReadRight` root test** in `D4d` (not only `Box`), (d) explicit parser+elaborator HRTB dependency (`traits:2851–3101`), and (e) a dedicated `&self`-revocation check. Replace `ownership/refwrites` in `D4d` with `M/moves/{engine,engineassign,domain,base}`.
- **`D4f` — Do NOT rely on `'rh` alone to delete `trap(104)`.** `Rc<T>` (`S/rc/rc:662`) has no `'static` bound, so an `Rc`/`RefCell` cycle holding a `ReadGuard<'rh>` could end the `'rh` NLL borrow with `enters != 0`. Prove `enters == 0` at `ReadHandle::drop` from **`D4c`'s linear `thaw` (empty outstanding set)** owned by the handle, and add an `Rc`-cycle negative probe.

## 5. Phases 5–7 Concrete Wave-1 Algorithms (`D0a`/`D0e` selections)

- **3 BLOCKERS in `D0e`'s selected two-bank + segmented-log notification (`D7a1`):**
  1. *Non-atomic bank extraction:* two-bank survives the overwrite attack under exclusive `&mut self` receiver ownership **only if** native extraction is separated from the atomic selector RMW (disjoint `Option<Waker>` bank permissions, strong slot ref through extraction, strong CAS repoll instead of unconditional exchange, testing pauses between RMW/extraction/callback and A→B→A reuse).
  2. *Weak-memory visibility:* SC checking missed a real lost wakeup if `Taken` RMW / repoll CAS failure are Relaxed (changed-waker repoll observes `Taken`, discards B, and its SC readiness load still sees open!). Require AcqRel/Acquire cursor install, AcqRel close exchange, AcqRel/Acquire selector pub, AcqRel sender take, and weak-memory litmus mutants.
  3. *Shared-tail mutation in segmented append-only log:* Python `list.append` + GC hid relocation and ownership when a builder appends while `send` traverses the prefix. Require fixed-capacity nonmoving segments, split immutable-prefix / exclusive-suffix permissions, strong predecessor links, explicit rollback of an initialized unpublished suffix if close wins, and concurrent cancellation accounting (reconciling `>= 32 canceled` vs. `>= 32 total & 50% canceled`).
- **3 HIGH items (`D5d`/`D4f`/`D6c`/`D7b1`/`D0b`):**
  1. Non-pinning `strong.load(Acquire) == 0` expiry is sound (borrowed `Weak` protects both 64-bit count words, zero is absorbing, every strong write is an RMW; note zero does *not* prove destructor completion). Make **pre-pinning mandatory** unless post-swap CAS-contention recovery is proved, and note D0a's 2-slot churn result is SC (stale-positive weak probes can delay slot reuse).
  2. `D7b1`'s durable queue owner needs an **explicit exactly-once typed terminal release owner** after admission drain + daemon/worker joins (since `S/sys/exit:91` avoids `std::sync` imports), plus timer init/shutdown completion coordination before heap teardown (`exit:213–228`).
  3. `sync_baseline.py` hardcodes legacy lock APIs, `Option` upgrade, exact IR counts, 54 generated invariant bodies, and Parker callbacks — assign same-slice updates at every Phase 5–7 cutover.

## Recommended sequence before starting Phase 1

1. **Finish & queue `D1a1`** (in progress — folds the 2 P1 binder-capture bugs + std two-range frames).
2. **Land 2–3 focused headroom-reclamation PRs** (`link_prune` sink rewrite, intrinsic-table deduplication, and `frontend.rss`/`compiler.val_run` diagnosis) so `bootstrap/perf_budgets.json` has healthy margin before `D1a`/`D1b`.
3. **Fold Sections 1–5 into Revision 5** of the plan, then launch `D1a` / `D2a` / `D4a`.

All five unedited Round-4 reports are archived in the five individual Round-4 reviews.
