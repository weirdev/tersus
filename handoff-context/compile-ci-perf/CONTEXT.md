# Compiler, CI & Lean Recertification Performance — Handoff Context

Base `master`: `e88b9a2eeb94c244a289ebdaa3e56a18b91c4b53` (`tersus.sha256`: `89513e36d7d4`).

## 1. Published Branches & Exact Commits

| Track | GitHub Branch | Base SHA | Head SHA | Status |
|---|---|---|---|---|
| **Wave 43 (`MT-603`)** — >50% faster lean rebuild & recertification | `handoff/mt/MT-603-perf-v43-fast-lean-recert` | `e88b9a2eeb94c244a289ebdaa3e56a18b91c4b53` | `04e9d990c6c296d2f4e015cc57d071427ef78938` | Fully certified (`T2 == T3`, seed `48c8cc0afadee59c221f4855d7cecbf5d77d301a4b53a5229d419621e79f8fa4`); 2/2 independent reviews approved; all 3 Codex P1s resolved in `lean_recert.py` (`16/16` unit tests passing). Ready to open PR and land. |
| **Wave 43b** — CI lock-in tests, unit-marker IR invariant & 18 downward budget ratchets | `handoff/work/88bf2aec/perf-v43b-lock-in-lean-recert-and-ratchet` | `04e9d990c6c296d2f4e015cc57d071427ef78938` (stacked on Wave 43) | `e73bbcdd169a35d8335e869e5936b3ae88f3b52e` | 0-seed PR stacked directly on Wave 43. Verified `18/18` `test_perf_guard`, `17/17` `test_lean_recert`, `20/20` `test_run_integration`, `check-ir`, `check-alloc`, and 18 strictly downward ratchets (0 increases). Ready to land right after Wave 43. |
| **Context & Roadmap** | `handoff/context/compile-ci-perf` | `e88b9a2eeb94c244a289ebdaa3e56a18b91c4b53` | *(this branch)* | Complete handoff status, measured timings, and next-wave roadmap. |

## 2. Recently Merged Waves (on `master`)

- **Wave 38** (PR #814, `526acf470ce0`): Fixed `6.5x-12.7x` `val_encode` regression (`frontend F1` `20m09s -> 7m20s`, `emitter E1` `11-13m -> 6m55s`) and added `bootstrap_max_val_encode_s` guardrail.
- **Wave 39** (PR #832, `f63beb2f8d53`): Cached `tools/testrun.tersus` (`testrun-v1-*`), parallelized `proof_program_cache.py` and `mir_passes_cli_subproc.tersus`, and rebalanced all 10 integration buckets.
- **Wave 40** (PR #834, `961b63703d78`, 0-seed): Added diff-scoped static lint in `perf_guard.py` for duplicate `ModelKind` string dispatch lists outside `lib/data/defs/defs.tersus` and silent `depth`/`fuel` cutoffs, plus `test_perf_guard.py`.
- **Wave 41** (PR #838, `cd3ecb160990`, 0-seed): Empirically rebalanced `proof-cache`, `heavy-b1`, and `runtime-a` into `heavy-a` and `patterns-b2` (`Prepare` `0m25s`, all 7 corpus shards `6m48s-9m54s`, 9/10 integration buckets `8m09s-13m50s`).
- **Wave 42** (PR #847, `d9e60aeea45a`): Split 32-loop `reconcileAndFilterObligations` and 20-loop `collectGlobalContributions` in `compiler/nativeabi/obligations.tersus` (replacing duplicate string dispatch with `modelKindFromWord`) and split `runLibBuildCommand` in `compiler/libbuild.tersus` (`-10.83s` matched cold `compiler` `val_run`: `184.48s -> 173.65s`; live CI `compiler C1` `3m52s` on fast runners), and offloaded 6 testing suites from `runtime-a` to `proof-helper` Lane 0 (`proof helper & provenance`: `9m08s` live).

## 3. Wave 43 Details (`handoff/mt/MT-603-perf-v43-fast-lean-recert`)

### Changes
1. **`tersus/compiler/bootstrap/toolchain.tersus` & `tersus/compiler/validate.tersus` (`clangFileDigest`)**:
   - Preserves exact byte-for-byte `sha256FileStd` for wrapper scripts (`<= 1 MiB`) so script edits always invalidate caches.
   - Keys large native `clang` binaries (`> 1 MiB`) on `(absPath, dev, ino, size, mtimeSec, clangIdentity)` (`clang-meta-v2`), eliminating ~13-14s/invocation hashing of ~818 MiB compiler binaries on network filesystems.
2. **`tersus/bootstrap/build.sh` (`boot-obj-v2` + `ThinLTO` cache)**:
   - When `TERSUS_CACHE_DIR` is set, defaults `TERSUS_THINLTO_CACHE_DIR=$TERSUS_CACHE_DIR/boot-thinlto` and caches `runtime.o` / `entry.o` under `$TERSUS_CACHE_DIR/boot-obj/` keyed on `(boot-obj-v2, label, PROFILE_BUILD, PROFILE_CFLAGS, CLANG, resolved path, <=1MiB wrapper sha256, full clang --version, src_ll sha256)` with `.sha256` sidecar verification on read.
   - Measured `build.sh`: `49s -> 6.6s` warm (`22.3s` cold).
3. **`tersus/compiler/bootstrap/abi.tersus` (unit-sliced unified seeds)**:
   - Emits zero-cost `; @tersus-unit-begin <unit>` / `; @tersus-unit-end <unit>` comment markers around `compiler`, `frontend`, and `emitter` in `combineUnifiedSeed`, enabling `~0.5s` verbatim extraction of unchanged units from a certified base seed.
4. **`tersus/compiler/bootstrapcmd.tersus` (`unit-ir-v1` cache)**:
   - Content-addressed `<cache>/unit-ir-v1-<unit>-<key16>.ll` + `.sha256` sidecar, gated on `eW.inproc && fW.inproc && binImg.running && binImg.digest == val.e0Sha` and bypassed under `TERSUS_NO_UNIT_CACHE=1`, `TERSUS_PROFILE=1`, `TERSUS_DUMP_PASS_DIR`, or `TERSUS_TRACE_PACK_ORIGINS=1`.
   - Measured cold -> warm hit: `94s -> 2s` (`47x` faster), byte-for-byte identical to cold emission.
5. **`tersus/scripts/lean_recert.py` & `tersus/scripts/test_lean_recert.py`**:
   - Verifies `--base-seed` against `<base>:tersus/bootstrap/tersus.sha256` by default (opt-out `--allow-uncertified-base-seed`).
   - Collects tracked (`--no-renames -z`) and untracked files; matches CI's `needs_bootstrap` rules (flagging `lib/std/sys/` and `bootstrap/runtime.sha256` for full `R1 == R2`, `lib/validation/` for `validate-self`).
   - Extracts unchanged units from `--base-seed` during `T1`, prewarms validator + `std-cache` once per binary, auto-scales `TERSUS_VAL_WORKERS` up to 16, verifies `T1 == T2` (and automatically falls back to `T2 == T3` when `T1 != T2`), runs `check-ir` / `check_format.py` / `perf_guard.py lint --strict-base` in parallel, automatically runs `perf_guard.py check-alloc` when `compiler/` or `lib/` changed, runs changed corpus/unit/manifest-listed integration tests (refusing unmapped test files unless `--allow-unmapped-tests` is passed), and restores `tersus.sha256` in `finally:` on any error or mismatch.

### Measured Lean Stage B Timings (Matched Linux Hardware)
- **Before Wave 43 (baseline)**: `24m 14s` (`1,454s`: `build_base 49s` + `T1 11m04s` + `build_t1 23s` + `T2 9m43s` + `checks 2m15s`).
- **After Wave 43**:
  - `build.sh`: `49s -> 6.6s` warm / `22.3s` cold
  - `T1` (single changed `compiler` unit + `0.5s` extraction of `frontend`/`emitter`): `11m04s -> 1m35s` (`95.5s`)
  - Full cold 3-unit `T2` at auto-scaled `16w` (`TERSUS_NO_UNIT_CACHE=1`): `473s` (`7m53s`); independent fresh-cache `T3`: `488s` (`8m08s`)
  - **Real single-unit `compiler/` PR end-to-end**: `~9m 53s` (`-59%`, `2.45x` faster)
  - **Warm re-check end-to-end (`lean_recert.py` measured)**: `6m 58s` (`418.4s`, `-71%`, `3.5x` faster)

### Certification Record (Wave 43 on `e88b9a2eeb94`)
- Independent `T1 -> T2 -> T3` (`TERSUS_NO_UNIT_CACHE=1` + fresh `c3`): exact `T2 == T3` (`48c8cc0afadee59c221f4855d7cecbf5d77d301a4b53a5229d419621e79f8fa4`).
- `check-ir`: ALL OK (`0` `clone.*`; `compiler 18.7 MiB`, `frontend 56.1 MiB`, `emitter 59.7 MiB`, `tersus 134.5 MiB`).
- `check-alloc` (4w): ALL OK (`driver 39.8s`, `corpus 12.4s`).
- Full Stage A gates verified on base `a49e9c5de699` (identical `.tersus` diff): `validate-self` PASS, `test --unit` `8/8` PASS, `cache_and_seed_refusal:checked` PASS, `native_build_options.py` OK, full 16-shard corpus `9,552/9,552` PASS; plus `68/68` delta corpus cases (`symbolic_products`, `variant_implies`) PASS on `e88b9a2eeb94`.
- `test_lean_recert.py`: `16/16` PASS; `check_format.py`: PASS; `perf_guard.py lint --strict-base`: 0 anti-patterns.

## 4. Wave 43b Details (`handoff/work/88bf2aec/perf-v43b-lock-in-lean-recert-and-ratchet`)

0-seed follow-up stacked directly on Wave 43 (`04e9d990c6c2`) to permanently lock in Wave 43 and prior allocation wins:
- `.github/workflows/ci.yml`: runs `test_run_integration.py` (`20/20`), `test_perf_guard.py` (`18/18`), and `test_lean_recert.py` (`17/17`) in CI (`integration-runtime-a`).
- `tersus/scripts/perf_guard.py` & `test_perf_guard.py`: enforces exact canonical 6-line LF `; @tersus-unit-begin/end` invariant on `tersus.ll` inside `cmd_check_ir` (marking the `tersus` row `FAIL` and exiting 1 if broken; strips `GITHUB_STEP_SUMMARY` in tests); fixes `test_tags_stay_in_sync_with_canonical_defs_table` to parse `defs.tersus`'s `table = "..."` format.
- `tersus/scripts/test_lean_recert.py`: adds `BuildShBootObjCacheTest` exercising `bootstrap/build.sh` `compile_cached_obj` cache hit, `.sha256` tamper rejection, and `<= 1 MiB` wrapper invalidation.
- `tersus/scripts/lean_recert.py`: triggers `test_perf_guard.py` and `test_lean_recert.py` when those scripts change on both 0-seed and seeded paths.
- `tersus/bootstrap/perf_budgets.json`: 18 strictly downward ratchets (0 increases across all 68 `max_*` / `bootstrap_max_*` keys).
- `AGENTS.md`: documents `scripts/lean_recert.py` Stage B workflow, `TERSUS_NO_UNIT_CACHE=1`, and `boot-obj-v2` / `ThinLTO` caching.

## 5. Next Steps After Resuming

1. **Land Wave 43 (`handoff/mt/MT-603-perf-v43-fast-lean-recert`)** first (re-certify seed if `master` moved past `e88b9a2eeb94`; note Wave 43's first merge transitions `tersus.ll` to include `; @tersus-unit-begin/end` markers, so `T2 == T3` applies once).
2. **Land Wave 43b (`handoff/work/88bf2aec/perf-v43b-lock-in-lean-recert-and-ratchet`)** immediately after Wave 43 (0-seed, locks in CI tests, unit-marker invariant, and 18 downward ratchets).
3. **Wave 44 — Eliminate remaining slow-runner `compiler C1` `val_run` flake (`183.8s > 180s` ceiling) & rebalance `runtime & perf A`**:
   - Even post-Wave 42 (`3m52s` on fast CI runners), slow GitHub runners occasionally hit `compiler val_run 183.80s > 180s` (a ~2m runner CPU variance swing). Profile `compiler` cold `val_run` to split the next 3-5 heaviest compiler-own validation frames (targeting `-30s to -40s`, keeping even slow runners safely under `155s` with zero `perf_budgets.json` raises).
   - Check `runtime & perf A` (~21m on cold seed bumps after `layout_offsets_step1` was added to Lane 2) and offload/rebalance into lighter buckets (`runtime & perf B` ~7m29s, `compiler & MIR B2` ~8m26s, `proof helper` ~9m08s).
   - Check tight non-ratcheted ceilings noted during review: `fe_lower:validation` `max_large` (`7/7`), `emitter.ll` size (`59.7/59.9 MiB`, 0.4% headroom), and `opt_inline` `max_allocs` (`356.6k/357.0k`, 0.1% headroom).
   - Optional further lean-recert speedup: per-module `finish-lowered` cache (`mod-fin-v1`) in `compiler/pipeline.tersus` (`finish_lowered_e0` is `69s`/stage across the 3 units, with `moves_check` taking `~32s` on `frontend`).
