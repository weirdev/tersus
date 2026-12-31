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

### Synchronization baseline (D0b, `5186d6db6`)

Run `python3 tests/integration/sync_baseline.py ./tersus` with the usual warmed CI cache. Add `--full-compiler --verbose` to elaborate the entire compiler and list individual origins. For the separate bootstrap measurement, use `python3 tests/integration/sync_baseline.py ./tersus --measure-bootstrap --out /tmp/sync-baseline`. Keep the `.ll` files, unit profiles, guard reports, `alloc.json` and `headroom.json` together. The command reports all measured gaps before failing on any overrun.

#### Trust by defining body

The audit reads the installed library's unpruned proof MIR, including ghost statements and generated-function metadata. It follows direct calls, concrete closure construction and function-valued operands across imports. Indirect calls stay visible as boundaries: the graph is not a proof that every dynamic dispatch or implicit destructor has been resolved. CI elaborates `compiler::os` and checks every compiler source for changes to the direct sites, including the two in `pipeline.tersus`. The full run below checks those two against MIR as well. The fixture's linked `assumes` row is empty, yet `clean → relay → authority` reaches a raw atomic load and `installed → AtomicInt::load → load64Ord` reaches three. Reporting just `tersus assumptions` would miss both.

Counts below are static sites, not executions. The first two columns count distinct defining bodies and the union of those bodies with their transitive callers, respectively. Caller sets overlap. Raw and integer-address atomic columns include generated operations. The allocator includes `System`, `std::alloc`, `sys/alloc` and `sys/allocstats`; runtime excludes the three `sys` rows shown separately.

| Origin | Bodies | With callers | Raw loads / stores | Atomic loads / stores / RMW / CAS | Syscalls |
|---|---:|---:|---:|---:|---:|
| Synchronization, atomic, Arc, thread, async, pool, task | 124 | 844 | 0 / 0 | 33 / 8 / 86 / 38 | 0 |
| Allocator | 73 | 309 | 124 / 131 | 23 / 22 / 11 / 3 | 1 |
| `sys/mem` | 14 | 545 | 10 / 15 | 2 / 1 / 2 / 0 | 0 |
| `sys/linux` | 57 | 1,205 | 2 / 5 | 0 / 2 / 2 / 3 | 67 |
| `sys/exit` | 6 | 13 | 4 / 0 | 20 / 6 / 9 / 5 | 0 |
| Remaining runtime | 53 | 263 | 52 / 36 | 6 / 5 / 0 / 0 | 2 |
| Other std | 43 | 672 | 49 / 27 | 0 / 0 / 2 / 0 | 0 |
| Compiler | 12 | 163 | 22 / 24 | 5 / 6 / 1 / 1 | 0 |
| Total | 382 | — | 263 / 238 | 89 / 50 / 113 / 50 | 70 |

- `readFileWithHint` owns both `assume` statements and one `Block::assumeRaw`. The allocator owns the other nine `assumeRaw`, all nine explicit `assumeResized` and nine `retire` sites. A tenth `blockResized` is the result of `Addr::resize`, not another explicit assumption. Zero axioms, `extern fn` or `assumeShared` sites.
- Raw loads are 206 Int and 57 Byte; stores are 215 Int and 23 Byte. There is one `addrFillRaw`, 21 `addrFromInt` and 18 `refAddr` sites (five allocator, one filesystem, twelve generated local-invariant). Syscall arities 0–6 have 4 / 7 / 17 / 16 / 19 / 1 / 6 sites. The runtime also has 31 `runtimeProvided` bodies and seven `runtimeState` sites.
- 32/64-bit atomic sites: loads 33/56, stores 18/32, RMW 53/60, CAS 28/22, plus five fences. Seven atomic invariants produce 54 bodies: seven each of new, load, CAS and drop; four each of attach, raw word address and share; three into-inner; eleven peek. These account for **10 loads, 12 RMWs and 7 CASes** already in the 64-bit counts. Keep the 18 local-invariant bodies separate. Across both kinds there are 29 ghost deposits, 14 reads and seven swaps.
- One `Waker::fromRaw`, 14 indirect calls, three `spawnTask`, four `joinTask`, three `threadSpawn` and eight `threadJoin` sites. The last count includes the compiler's direct worker dispatch; it does not mean eight threads are joined per operation.

#### Static LLVM instruction sites

Each cell is **current / control**. Count each reachable helper definition once per root, including callbacks, branches for both parking backends and slow paths. Calls include LLVM intrinsics, inline assembly and allocator calls. Allocations count heap allocation/resize calls, not stack `alloca`. These are not dynamic operation counts or timings. Lock controls use the same raw lock/unlock pairs without the payload protocol. Count controls cover only the strong-word operations: relaxed increment, release decrement with an acquire fence at zero, and an acquire load plus nonzero acquire CAS. They do not model destruction, reclamation or retries.

| Root (`Int`) | `atomicrmw` | `cmpxchg` | `load atomic` | `store atomic` | Fence | Alloc | Call |
|---|---:|---:|---:|---:|---:|---:|---:|
| `Mutex::withLock` | 3 / 3 | 3 / 2 | 4 / 3 | 0 / 0 | 0 / 0 | 0 / 0 | 42 / 25 |
| `RwLock::withRead` | 1 / 1 | 2 / 1 | 4 / 3 | 0 / 0 | 0 / 0 | 0 / 0 | 50 / 25 |
| `RwLock::withWrite` | 0 / 0 | 4 / 3 | 4 / 3 | 1 / 1 | 0 / 0 | 0 / 0 | 51 / 24 |
| `Arc::clone` | 0 / 1 | 1 / 0 | 1 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 13 / 0 |
| `Arc::drop` | 0 / 1 | 1 / 0 | 1 / 0 | 0 / 0 | 0 / 1 | 0 / 0 | 28 / 0 |
| `Weak::upgrade` | 0 / 0 | 1 / 1 | 1 / 1 | 0 / 0 | 0 / 0 | 0 / 0 | 14 / 0 |

#### Measured compiler headroom

**Two of 65 ceilings failed on the unchanged base.** Compiler validation ran 11.355 s over budget and frontend RSS peaked 185,932 KB over budget. The tightest passing driver count, `link_prune`, has just 171 allocations left. The historical `baseline_commit` (`7317d9d5`) is stale. For example, its frontend IR gap is 5,021,917 bytes; the measured gap is only 1,095,829. Do not spend the historical gaps printed by the fast check.

One local Linux x86-64 run on `5186d6db6`, four validation workers, LLVM 21. Each sequential `bootstrap --emit-unit` used a fresh cache, `TERSUS_PROFILE=1` and `/usr/bin/time -v`. `summarize-unit` sums all `val_run` records, including cold validation. RSS and elapsed validation time are host-sensitive observations, not a matched regression estimate. `--combine-seed` reproduced the pinned `tersus.ll`; `check-ir` found no structural clone helpers. `check-alloc` passed both workloads. No ceilings changed.

Each triple below is **measured / ceiling / remaining**. Negative remaining means failure. IR uses exact bytes and occurrences of `llvm.memcpy`, as in `perf_guard.py`.

| Unit | IR bytes | `llvm.memcpy` | Peak RSS (KB) | `val_run` (s) |
|---|---:|---:|---:|---:|
| `compiler` | 18,392,380 / 22,963,814 / 4,571,434 | 23,023 / 28,100 / 5,077 | 4,355,924 / 4,600,000 / 244,076 | **191.355 / 180 / -11.355** |
| `frontend` | 58,568,145 / 59,663,974 / 1,095,829 | 74,226 / 76,800 / 2,574 | **8,585,932 / 8,400,000 / -185,932** | 219.031 / 420 / 200.969 |
| `emitter` | 59,979,137 / 62,809,702 / 2,830,565 | 71,118 / 73,100 / 1,982 | 6,989,412 / 7,200,000 / 210,588 | 259.193 / 300 / 40.807 |
| `tersus` | 136,942,479 / 145,332,633 / 8,390,154 | 168,367 / 177,900 / 9,533 | — | — |

Driver: `llvm lib/validation/driver.tersus`. Large counts are allocations over 1 MiB.

| Driver phase | Allocations | Bytes | Large |
|---|---:|---:|---:|
| `fe_pkg_decls` | 249,130 / 268,000 / 18,870 | 13,774,096 / 14,800,000 / 1,025,904 | 1 / 3 / 2 |
| `fe_elaborate:validation` | 24,854,829 / 25,800,000 / 945,171 | 1,480,455,164 / 1,555,000,000 / 74,544,836 | 9 / 11 / 2 |
| `fe_lower:validation` | 3,317,314 / 3,670,000 / 352,686 | 220,238,317 / 240,000,000 / 19,761,683 | 6 / 7 / 1 |
| `link_merge` | 2,179,733 / 2,310,000 / 130,267 | 121,570,294 / 132,000,000 / 10,429,706 | 1 / 3 / 2 |
| `link_copies` | 14,989,717 / 15,660,000 / 670,283 | 709,102,984 / 826,000,000 / 116,897,016 | 4 / 6 / 2 |
| `link_prune` | 786,829 / 787,000 / 171 | 52,286,620 / 53,500,000 / 1,213,380 | 0 / 2 / 2 |
| `emit_mono` | 10,906,010 / 12,720,000 / 1,813,990 | 790,986,804 / 805,000,000 / 14,013,196 | 10 / 12 / 2 |
| `emit_prune` | 2,329,060 / 2,440,000 / 110,940 | 153,788,606 / 159,000,000 / 5,211,394 | 1 / 3 / 2 |
| `opt_index` | 85,567 / 96,000 / 10,433 | 6,463,455 / 8,200,000 / 1,736,545 | 0 / 2 / 2 |
| `opt_borrow` | 765,586 / 838,000 / 72,414 | 148,281,879 / 156,000,000 / 7,718,121 | 4 / 6 / 2 |
| `opt_inline` | 349,714 / 357,000 / 7,286 | 103,123,773 / 106,000,000 / 2,876,227 | 1 / 3 / 2 |
| `opt_arith` | 509,942 / 605,000 / 95,058 | 147,581,780 / 167,000,000 / 19,418,220 | 1 / 3 / 2 |
| `ir_helpers` | 44,243 / 48,000 / 3,757 | 12,553,548 / 14,600,000 / 2,046,452 | 0 / 2 / 2 |

Corpus: `test --shard 1/16 tests/corpus/control.tests`, one worker. Divide each phase total by its own invocation count, rounding down. The guard flagged `emit_mono` allocations/invocation for ratchet review (24.6% below the historical baseline, two invocations).

| Corpus phase | Invocations | Allocations/inv | Bytes/inv |
|---|---:|---:|---:|
| `fe_pkg_decls` | 18 | 133,596 / 139,000 / 5,404 | 5,833,638 / 6,000,000 / 166,362 |
| `fe_elaborate` | 19 | 270,885 / 273,000 / 2,115 | 41,758,329 / 42,600,000 / 841,671 |
| `fe_lower` | 19 | 134,419 / 137,000 / 2,581 | 21,437,836 / 26,000,000 / 4,562,164 |
| `link_merge` | 18 | 395,875 / 406,000 / 10,125 | 27,378,608 / 28,100,000 / 721,392 |
| `link_copies` | 18 | 777,737 / 810,000 / 32,263 | 38,018,113 / 39,400,000 / 1,381,887 |
| `emit_mono` | 2 | 89,620 / 131,000 / 41,380 | 16,159,725 / 18,000,000 / 1,840,275 |

#### Proposed incremental phase budgets, not increases to CI limits

Resolve the two cold-profile overruns before admitting growth. Allocate at most 80% of each positive measured gap, reserving 20% for overlap and drift. Apply the phase share independently to **each** IR byte, memcpy, driver allocation/byte and corpus per-invocation allocation/byte gap above, rounding down. Do not pool savings across rows. Budget zero new large mappings in every phase, and no growth in RSS or validation time. The table gives the IR byte caps and two tight allocation examples. Phase 2 gets the largest share because it adds both event encoding and checking.

| Phase | Share | Compiler B | Frontend B | Emitter B | Combined B | Driver `link_prune` allocs | Corpus `fe_elaborate` allocs/inv |
|---|---:|---:|---:|---:|---:|---:|---:|
| 0 Models and measurement | 0% | 0 | 0 | 0 | 0 | 0 | 0 |
| 1 Sequence and math | 10% | 457,143 | 109,582 | 283,056 | 839,015 | 17 | 211 |
| 2 Authority and SC events | 20% | 914,286 | 219,165 | 566,113 | 1,678,030 | 34 | 423 |
| 3 Registry and ordering | 15% | 685,715 | 164,374 | 424,584 | 1,258,523 | 25 | 317 |
| 4 Lending and cleanup | 15% | 685,715 | 164,374 | 424,584 | 1,258,523 | 25 | 317 |
| 5 Locks and counts | 10% | 457,143 | 109,582 | 283,056 | 839,015 | 17 | 211 |
| 6 Protocol | 5% | 228,571 | 54,791 | 141,528 | 419,507 | 8 | 105 |
| 7 Notification and retirement | 5% | 228,571 | 54,791 | 141,528 | 419,507 | 8 | 105 |

Record deltas per slice. Charge shared `lib/data` changes to all three consumers and the combined seed. Measure the peak while both encodings coexist; do not credit future deletions. Before Phase 3 and each cutover, if measured or projected peak exceeds any ceiling, certify a reduction slice first. Keep every guard and workload enabled.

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
