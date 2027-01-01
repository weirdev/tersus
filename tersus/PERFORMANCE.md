# Tersus Compiler Performance Guidelines

This document captures concrete compiler and runtime performance rules for Tersus (`compiler/`, `lib/elaborate/`, `lib/mir/`, `lib/std/sys/alloc.tersus`) and how performance regressions are guarded locally and in CI.

## 1. Large Struct Updates (`St`, `LowSt`, `MoveState`, `Program`, `FullProgram`)

**Avoid `S { f: v, ..s }` struct-update syntax on large structs.**

- **Why:** `lib/elaborate/lowerexpr.tersus` currently lowers `S { f: v, ..s }` by emitting `N` `takefield` statements into `N` fresh temporary locals followed by an `N`-argument `makedata`. For `St` (`167` fields, `7,848` bytes), a single `St { ty: t, ..st }` update expands to ~919 LLVM IR lines and ~274 `llvm.memcpy` calls, inflating every downstream MIR pass (`moves_check`, `e0_link`, `val_encode`, `val_run`, `emit_mono`, `emit_ownership`, `ir_opt`, `ir_fns`) and runtime `memcpy` overhead. An in-place field write (`st.ty = t;`) compiles to ~33 IR lines and 1 `llvm.memcpy`.
- **Rule:**
  - Mutate fields in place (`st.field = val;`) instead of `st = St { field: val, ..st };`, and `st.field = val; return st;` instead of `return St { field: val, ..st };`.
  - When `val` is a non-trivial expression (anything other than a bare identifier, integer literal, or bool literal), bind it to a local first (`tmp = expr; st.field = tmp;`) so the lowered `assignref` stays `Rvalue::Use` and does not trigger `expandRefWrites`.
  - Pass `&mut St` to hot leaf helpers (`emitIn`, `addTyIn`) instead of taking and returning `St` by value.
  - Only keep `St { ..., ..st }` when a field was previously partially moved out of `st` and is being restored (annotate the line with `// perf-lint: allow` so `perf_guard.py lint` permits it).

## 2. Zero-Clone Traversal in MIR and Elaborator Passes

- **Iterate lists by index with borrows**, not by value or via `clone(get(xs, i))`:
  ```tersus
  for i in 0..size(&p.functions) {
      f = &get(p.functions, i);
      ...
  };
  ```
- **Read `HashMap` entries without cloning**: use `m.lookupRef(&k)` (guarded by `m.contains(&k)`) or iterate `ks = m.keys();` with `m.valueRefAt(i)` instead of `HashMap::lookup` (which clones the stored value on every hit).
- **Avoid O(N²) linear scans**: build `HashMap` / `HashSet` indexes once per pass (`ctorOwner`, `fnIdx`, `defTypeIdx`, liveness bitsets/sets) rather than scanning `p.types`, `p.functions`, or `locals` inside per-statement or per-function loops.
- **Process only the affected subset**: when a rewrite only applies to a few functions (e.g., `expandRefWritesInProc` via `hasExpandableWritesFn`), serialize/transform only matching functions and splice results back into `prog.functions` while preserving `defs`, `types`, `protocols`, `ownership`, `checked`, `arena`, and `shared`.

## 3. Threaded Parallel Passes (`std::sync::parallel`)

Heavy per-module and per-function passes run on 4-way borrowing OS threads via `std::sync::parallel::parallel` (`lib/elaborate/units.tersus`, `lib/mir/moves/moves.tersus`, `lib/mir/verify/verify.tersus`, `lib/mir/opt/opt.tersus`, `lib/mir/ownership/rewrite.tersus`, `lib/mir/erase/erase.tersus`, `lib/mir/encode/program.tersus`, `lib/mir/emit/assembly.tersus`) — with zero `fork()`-without-`exec` and zero `memfd` serialize/re-parse IPC.

Every parallel pass must preserve these invariants:

1. **Worker count & scheduling:** Default to `workers = 4` (matching 4-vCPU `ubuntu-latest` GitHub CI runners and `TERSUS_VAL_WORKERS=4`). Schedule functions largest-first (`lptFnOrder` / `lptMoveFnOrder` / `lptEncodeOrder` / `lptEmitOrder` / `lptVerifyOrder`). In `F0` (`lib/elaborate/units.tersus`), `feRunPool5` / `feRunDagCoord` runs a barrier-free 4-worker Kahn's DAG pool over `MpmcChannel::bounded(64)` with heaviest-ready-first dispatch (`fePopHeaviestReady`) and worker-side MIR pre-lowering (`withMir`), flushing stdout strictly in `ls.order`.
2. **Read-only borrows & zero-clone scatter:** Worker closures borrow immutable shared state (`&Program`, `&Ctx`, `&MoveCache`, `&OptIndex`, `&OwnIndex`, `&FunctionIndex`, `&ProgramEnv`, `&LS`, `&Ifaces`) directly in memory (preserving all `defId`s without text round-tripping) and scatter owned results into deterministic `0..n` output slots via `listPopValue`.
3. **Deterministic fixpoint & error output:** Reassemble outputs in exact original order (`0..nFns` / `ls.order`). Use worker-unique constant/symbol prefixes (`@"<sym>w<w>_const.ro.<i>"`) so emitted LLVM IR is byte-identical across runs (`T1 == T2`). Fall back to serial error reporting on error in checking passes (`moves_check`, `verifyProgram`, `insertOwnership`) or scan `s0..s3` deterministically.
4. **Allocation scope & atomic stderr:** `profEnd` writes one newline-terminated line under `slotStderrLock()`. Use `profWorkerStart` for overlapping leaf work (`moves_build_prog`, `moves_parse_fns`, `moves_cache`, F0 pool elaboration and lowering). `profJoinedStart` includes the caller and all children spawned and joined inside one structured invocation (`moves_check`, including its serial fallback). This is not a pool task counter: do not use it across a join of pre-existing workers. Keep `profStart` for process-wide passes including `opt_fns` and `ir_fns`; do not infer a request's work by subtracting process snapshots while unrelated requests run. Coordinator timings and other processes' work are not allocation totals.

## 4. Allocator & Memory Discipline (`lib/std/sys/alloc.tersus`)

- Size classes `1..39` (`<= 64 KiB`) use per-thread TLS caches when multi-threaded (`mt-alloc-cache`, batch refill/drain `4..128x`: `128` for classes `1..24`, `64` for `25..32`, `16` for `33..36`, `8` for `37..38`, `4` for `39`); size classes `40..43` (`128 KiB..1 MiB`) use global pools (`rtState` words `58..61`).
- Under `TERSUS_ALLOC_STATS=1`, TLS fast paths record `allocCalls`, `allocBytes`, and `freeCalls` in per-thread cache page header slots (`cache + 24/+32/+40`, relaxed atomic stores — zero `LOCK XADD` cache-line contention), flushing to global counters under `slotAllocLock()` on `allocThreadExit` and summing atomically under `slotAllocLock()` in `rtAllocStatsTotal`.
- Allocations `> 1 MiB` bypass pools and hit raw `mmap`/`munmap` (reported as `large=<count>/<bytes>` under `TERSUS_ALLOC_STATS=1`). Avoid repeatedly allocating and freeing `> 1 MiB` scratch buffers in hot loops.
- Keep active-thread lock-skip (`rtHasActiveThreads()`), cache-line-isolated `slotAllocLock()` (word `1832`) / `slotActiveThreads()` (word `1824`), batched per-slab `refillThreadBin`, and disabled-stats fast paths (`rtAllocStatsEnabled()`, one atomic load and zero test) on hot allocation paths.
- Persistent `F0` worker caches (`std.fileDecls` in `lib/elaborate/units.tersus`) must only be reused when `eligible && (hit || loaded.ok)` so ineligible (`<std>` entry) or failed-load requests never see stale declarations.

## 5. Move-Checker & Dataflow Discipline (`lib/mir/moves/`)

- **Prune dead locals at block exits (`pruneDeadMoveState`):** compute per-block liveness (`localLiveness`, imported from `lib/mir/analysis/liveness.tersus`) and prune temporaries outside the transitive closure of `liveOut` + return local `0` + params + held roots across `parents`, `through`, `reborrowedThrough`, `loans`, `extraLoans`, `fieldLoans`, `views`, `may`, and `exact`.
- **Compare full state at control-flow joins:** always gate successor updates on `sameState` (which includes `consts` and `fnAlias`), never a shape-only comparison that could retain stale index constants or callee aliases across merging branches.
- **Preserve `modelled` on fast paths:** any `assignStmt` fast path bypassing `assignLoanRule` (such as `use const`, `binary`, `isvariant`, `packclosure`, or constant `clone`/`asvariant`) must set `lrModelled = true` to match `makeNoneRule`, otherwise empty reference-bearing arrays (`Array<Wrap<'a>, 0> = #[]`) are wrongly rejected.

## 6. Profiling, Replay, and Regression Guards

### Profiling & Pass Isolation
- `TERSUS_PROFILE=1`: per-phase `[PROF]`, `[PROF:F0]`, and `[PROF:E0]` timings.
- `TERSUS_ALLOC_STATS=1`: adds `(allocs=... bytes=... frees=... large=.../...)` for System allocation events. Bytes are requested, not rounded; a free belongs to the freeing thread. Worker snapshots combine the small TLS counters with a private mirror of global events (cache offsets 704–743). A child publishes its inclusive counts before cache drain; join adds them to a separate bank (744–783), never to process totals. Reset clears both banks; use it only with workers quiescent. Disabling and re-enabling stats invalidates open spans without clearing totals. Repeated enables keep the current interval. Hosted, checked, old-runtime and invalidated spans report `allocs=n/a` instead of partial results. Rebuild and pin **both** seeds together; old parallel `moves_*` rows included unrelated work. Compare one and four finish workers on identical warmed inputs using the multiset of five-counter rows per label and exact output bytes, not row order or a speedup over old counters. Run `python3 tests/integration/alloc_attribution.py ./tersus` for the controlled overlap and nested-join checks.
- `TERSUS_PROFILE_BUILD=1`: validated `build` and `llvm` output include source line tables. Source paths are relative to the build working directory; use that directory when resolving them. Nested bodies without a recorded file origin and sources outside that directory may have no line attribution. Native profile builds also keep frame pointers. Use `build --opt-remarks=REGEX` to print LLVM pass remarks to stderr.
- For matched profiling comparisons, select the same explicit LTO mode and check the linker inputs in `--build-info` to see whether both builds split. The 2 MiB threshold counts debug records even with explicit `--lto=off` or `--lto=thin`. If both builds split, equal object counts alone do not prove the functions were partitioned the same way.
- `TERSUS_DUMP_PASS_DIR=<dir>`: dumps standalone `<pid>_<seq>_<fe|em>_<label>.req` files replayable with `./tersus replay-pass <fe|em> <req>`.
- Always benchmark with `TERSUS_VAL_WORKERS=4` to match GitHub CI runners.

### Automated Regression Guards (`scripts/perf_guard.py`)

CI enforces **deterministic** ceilings from `bootstrap/perf_budgets.json` (zero runner-timing flakiness):

1. **IR size & `llvm.memcpy` budget (`bootstrap-verify`):**
   ```sh
   python3 scripts/perf_guard.py check-ir compiler.ll frontend.ll emitter.ll t1.ll
   ```
2. **Deterministic allocation & large-`mmap` budget (`integration-runtime`, `driver.tersus` + single-module corpus per-invocation check):**
   ```sh
   python3 scripts/perf_guard.py check-alloc ./tersus
   ```
3. **Bootstrap unit `[PROF]` summary & peak RSS guard (`bootstrap-*`):**
   ```sh
   python3 scripts/perf_guard.py summarize-unit frontend /tmp/boot-unit/prof.log
   ```
4. **Static anti-pattern lint (<1s):**
   ```sh
   python3 scripts/perf_guard.py lint --base origin/master --strict-base
   ```
5. **Local matched-hardware A/B benchmark (~60–75s default, opt-in `--bootstrap`):**
   ```sh
   python3 scripts/perf_guard.py ab --base-bin /path/to/master-tersus --head-bin ./tersus
   python3 scripts/perf_guard.py ab --base-bin /path/to/master-tersus --head-bin ./tersus --quick
   python3 scripts/perf_guard.py ab --base-bin /path/to/master-tersus --head-bin ./tersus --bootstrap
   ```

### Native Groups Benchmark & Release Gate (`scripts/bench_native_groups.py`)

`scripts/bench_native_groups.py` benchmarks `--experimental-native-groups` against whole-program builds on a deterministic multi-package DAG (`leaf0..leaf{W-1} -> mid0, mid1 -> app`) under matched hardware and worker budgets (`TERSUS_VAL_WORKERS`, `TERSUS_FINISH_WORKERS`, `TERSUS_THINLTO_JOBS`, `--jobs`, scrubbed ambient profiler/override env vars, and `taskset -c` CPU pinning). When `--cpu-list` is omitted and `taskset` is available, both modes are auto-pinned to the same `min(jobs, available)` CPUs from `os.sched_getaffinity(0)` so nested `lib-build` workers share the exact same hardware CPU budget.

```sh
python3 -B scripts/bench_native_groups.py --gate --width 4 --jobs 4 --runs 2 --tersus-bin ./tersus
python3 -B scripts/bench_native_groups.py --gate --width 4 --jobs 4 --runs 2 --cpu-list 0-3 --json-out bench.json
```

Key flags: `--width <W>` (leaf package count, default `4`, yielding `W + 2` provider groups), `--runs <N>` (trials per scenario, default `2`), `--jobs <J>` (matched worker budget `1..8`, default `4`), `--cpu-list <spec>`, `--build-timeout <sec>` (default `600`, kills the full session process group on expiry), `--json-out <path>`, `--gate`, `--tersus-bin <path>`, `--seed <path>`, `--runtime-seed <path>`, and `--cache-dir <dir>` (default `$TERSUS_CACHE_DIR` or `$XDG_CACHE_HOME/tersus-native` / `~/.cache/tersus-native`).

- **Scenarios:** (1) cold wide build (fresh per-run cache seeded only with prebuilt validator/std-cache/runtime objects), (2) provider body-only edit on `leaf0` preserving contract/effects/ABI, (3) warm no-op rebuild, and (4, under `--gate`) transitive inferred-effect edit where `leaf0`'s private helper starts reading `argCount()` plus a positive control removing `affirm a1 = a2;` from `app`.
- **RSS reporting:** Reports both whole-build simultaneous process-tree peak RSS (`whole_tree_peak_rss_kb`, walking `/proc/<pid>/task/*/children` with `/proc` scan fallback on a 20 ms poll cadence and skipping zombies) and single-process max RSS (`single_proc_peak_rss_kb` via `/usr/bin/time -v`), explicitly labeled in both table and JSON output. Note that 20 ms polling can miss shorter transient spikes and summing per-process `VmRSS` double-counts shared read-only mappings across concurrent worker processes.
- **Release-gate invariants (`--gate`, verified via `TERSUS_NATIVE_GROUPS_TRACE=1` and binary execution):**
  - Default builds (without `--experimental-native-groups`) emit zero `native_groups:` trace lines and maintain exact runtime parity (`stdout`, `stderr`, exit code) across cold, body-only edit, and warm builds.
  - Cold wide build: `fallback=0`, `built == groups`, `cached=0`, `consumer_proof_reused=0`, `consumer_obj_reused=0`, `max_inflight >= 2` and `parallel_levels >= 1` when `--jobs >= 2` and `--width >= 2` (else `max_inflight >= 1`).
  - Body-only edit rebuild: `fallback=0`, `built=1`, `cached == groups - 1`, `consumer_proof_reused=1`, `consumer_obj_reused=1`, and the edited binary produces the updated output.
  - Warm no-op rebuild: `fallback=0`, `built=0`, `cached == groups`, `consumer_proof_reused=1`, `consumer_obj_reused=1`.
  - Transitive inferred-effect edit: both modes fail with `rc=1` and `"Validation failed:"` naming `main` (no executor/crash errors), `fallback=0`, exact `built == (3 if width == 1 else 2)`, `cached == groups - built`, `consumer_proof_reused=0`, `consumer_obj_reused=0`; the positive control without `affirm a1 = a2;` builds with `built=0`, `cached == groups`, and exact runtime parity.
- **Unit tests:** `python3 -B scripts/test_bench_native_groups.py` (also wired into `scripts/run_integration.py` under `integration-runtime-b`).

### F0 unit lowering

`lowerUnit` returns System-owned MIR to a worker. `lowerUnitAndPrint` formats and reorders in the caller's Arena, prints the whole frame, then resets it. Both consume the joined System node list. When changing this path, check both writer and `reorderArena` specializations in emitted frontend IR and the System list drop in each writer. An empty Arena after reset alone cannot detect a switch to System formatting.

Run `bash scripts/check-f0-lower-arena.sh ./tersus` for the typed rejection cases and two exact streamed replies. The optional second argument selects another `tersus/` source root for comparison.

### Updating `bootstrap/perf_budgets.json`
- When an optimization reduces IR size or allocations `> 15%` below baseline (flagged by `RATCHET NOTICE`), tighten the baselines/ceilings with `python3 scripts/perf_guard.py ratchet ./tersus --write` (passing `--ir compiler.ll frontend.ll emitter.ll tersus.ll` when IR shrank). Standard headroom: +8% on IR bytes/`llvm.memcpy`/driver allocs & bytes, +10% on corpus per-invocation allocs & bytes, +15% with a +2 floor on `large`.
- If a feature PR legitimately needs a higher budget, update `bootstrap/perf_budgets.json` in the same PR and explain the increase in the PR summary.

## In-Process `F0`/`E0` Worker Threads

Same-binary compiler runs (`startWorker` when `exe == currentExe()` and `TERSUS_INPROC_WORKERS != 0`) run `@__tersus_unit_frontend` (`F0`) and `@__tersus_unit_emitter` (`E0`) on dedicated in-process OS threads rather than `fork`/`exec` pipes:

- `bootstrap/entry_fast.ll` spawns `mode = 2` worker threads via `@tersus_inproc_worker_trampoline`, storing the thread's private 4 KiB futex `IoCtx` mailbox pointer in freestanding `%fs:16` (`ctrl + 64`) before calling the unit entry point and clearing it on exit (`@tersus_inproc_worker_exited`).
- `runtimeAbiIr()` gates inline `%fs:0` / `%fs:16` TLS reads on `@tersus_rt_state[slotThreadsStarted()] != 0` **and** `@tersus_rt_state[slotThreadBackend()] == 0` (freestanding Linux x86-64 only), so hosted (`extern fn`) glibc binaries keep using `hostedEntryShimIr`'s `@tersus_tls_cache_slot()` without touching glibc's `tcbhead_t`.
- `lib/std/sys/console.tersus` (`rtReadByteIo` / `rtWrite*Io`), `lib/std/sys/io.tersus` (`rtArgCountIo` / `rtArgByteIo`), and `lib/std/sys/runtime.tersus` (`rtSymPrintF64Io` / `rtSymPrintF32Io`) capture stdout/stderr/floats in-memory with `pageAlloc`/`pageRemap`, validate the `"tersus-worker 1\n"` banner, record OOM/overflow failures in `mb + 88`, and reclaim `> 1 MiB` capture buffers after each request.
- `closeWorker` stops and joins the thread (draining its TLS allocator cache via `tersus_alloc_thread_exit()`), unmaps the mailbox, and calls `systemTrimHeap()` to return empty slabs to the OS. Cross-binary Stage-2 fixpoints (`exe != currentExe()`) and `TERSUS_INPROC_WORKERS=0` fall back transparently to `std::process::Command` pipes.

## Zero-Copy In-Process `C1 <-> E1` Handoff & Synchronous One-Shot `F0`

Same-binary compiler runs bypass MIR text rendering, re-parsing, `IoCtx` buffer copies, and `E0` worker threads completely:

- Shared structs (`E0DirectUnit`, `E0EncodedEntry`, `E0DirectReq`, `E0DirectResp`, `E0DirectPair`, `CheckedErasure`, `ParsedMir12`, `ErasureProjection`) live in `lib/mir/full/handoff.tersus` and `lib/mir/full/runtimewire.tersus` and are compiled identically into both `C1` and `E1`.
- `lib/mir/emit/emit.tersus` exports `@export("__tersus_unit_e0_direct")` taking and returning `Box<E0DirectPair<System>, System>` (invoked via `mode = 10` in `bootstrap/entry_fast.ll`) for `finish-lowered`, `check-spawns`, `link-merge-copies` (`runFusedUnitsDirect`), `val-encode` (`encodeValidationDirect`), `fused-emit` (`prepareFusedEmitDirect`), `pack-origin-replay`, `check-ownership`, `check-erasure`, `expand-ref-writes`, and `prune`, removing the `link_render` phase and keeping duplicate MIR passes out of `C1`.
- Single-compile `F0` (`@export("__tersus_unit_f0_oneshot")`, `keepStdCache = false`) and fallback text `E0` (`@export("__tersus_unit_e0_oneshot")`) run synchronously on the caller's thread via `mode = 11 / 12` over `%fs:16` gated on `slotInprocIoActive()` (`1821`, atomic monotonic load) + `slotThreadBackend() == 0`, keeping single-threaded startup and single-module allocations on the zero-lock allocator fast path until a parallel wave or pool runs. `tersus test` uses `startPersistentWorker` for persistent `F0` caching, `TERSUS_DUMP_PASS_DIR` routes `E0` to the text worker, and `TERSUS_INPROC_WORKERS=0` / cross-binary Stage-2 fixpoints fall back to `std::process::Command` pipes.
