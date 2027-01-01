# Repository Guidelines

## Language Evolution and Compatibility
Tersus is in alpha. Breaking changes to syntax, semantics, APIs, and internal
representations are fully allowed when they improve the language or implementation.
Do not preserve compatibility through aliases, legacy paths, or extra complexity
unless the task explicitly requires it. Update affected library code, examples,
tests, documentation, and bootstrap artifacts as appropriate, and explain the
resulting behavior and migration when a change is user-visible.

## Writing Tersus programs and proofs

Read [Writing Tersus](tersus/WRITING_TERSUS.md) first. For syntax, check [the language reference](tersus/LANGUAGE.md) and a working `.tersus` example on this branch. Run commands from `tersus/`.

- State what callers need in the output contract. Keep the intended inputs, guarantees, termination and arithmetic semantics intact. Don't make a proof pass by dropping an assertion, adding an assumption or axiom, narrowing inputs, switching to wrapping arithmetic, or adding `~`. If the claim is false, show a failing input.
- Start with `./tersus check <entry>`. For the first failed obligation, use `./tersus proof explain <entry>`. Check what changed at the last call, write, branch or loop. Use a local `affirm` to connect known facts, or correct the contract or invariant that should carry them. See [proof diagnostics](tersus/PROOF_HELPER.md).
- Recheck the full entry at the ordinary budget. Compare `./tersus assumptions <entry>` before and after. A deep result, one observed visit and a clean assumptions list do not replace validation.
- Run `./tersus test <file>` on files with test declarations. `check` skips test bodies. Pair a meaningful `proof test` with a `reject test` for the wrong result or missing precondition when practical. For standalone guide examples, use [executable Markdown fences](tersus/compiler/fixtures/README.md#markdown) and run `./tersus test <guide.md>`.

## No Implicit Clones Invariant
Every clone of a non-`Copy` value in Tersus must be explicit (`clone(x)`, `x.clone()`, `..clone(base)`, `Array::filled`, `BoxSlice::filled`, or stdlib cloning methods).
- Never insert compiler-synthesized `Rvalue::Copy` fallbacks in `lib/mir/ownership/`, `lib/elaborate/`, `lib/mir/copies/`, or `lib/mir/pack/`. Reaching the fallback paths in `ownership/rewrite.tersus` is a hard error.
- Never generate structural `clone.*` helpers in `lib/mir/emit/`. Runtime copies dispatch to checked `Clone::clone` impls (or bitwise `copyWords` for `Copy`/non-`Clone`-dispatch types); `tersus.ll` must contain zero `define .*@.*clone\.` helper definitions.
- Views of non-`Copy` values must be `Peek`ed in place with undisturbed owners enforced uniformly by `MirMoves` (`viewsDisturbed`) and `ownership` (`viewErrors`), never silently copied.

## Anti-Special-Casing & Soundness Invariants
Compiler, validator, and stdlib behavior must follow from typed identity, never from how a name or message renders. On newly added lines in `compiler/` and `lib/`, `perf_guard.py lint` rejects comparisons against mangled `"std$..."` literals (`eqStr`/`same`/`startsWith`/`endsWith`/`contains` or `=`/`!=`, in either operand order), prefix/substring matching of English diagnostic text (`"Type error:"`, `"Parse error"`, `"Lowering failed:"`, `"Move error:"`, `"internal:"`), duplicate `ModelKind` string dispatch lists outside `lib/data/defs/defs.tersus`, and silent `depth`/`fuel` cutoffs returning degraded fallbacks. The test harness (`compiler/{nativetests,testbatch,testselection,corpus}.tersus`, `compiler/fixtures/`, `compiler/testrunner/`, `lib/std/testing/`) and `tests/` directories are exempt; mark an unavoidable case with a `// perf-lint: allow` comment.
- **Typed keys and single tables over string dispatch**: dispatch builtins, intrinsics, lang items, model tags, and closure modes on typed enums (`AstPrim`, `MirIntrinsic`, `LangItem`, `ModelKind`, `ClosureMode`) or on an integer `defId` (declaration identity) resolved through one canonical table (`lib/elaborate/builtintable.tersus`, `langItemAt`).
  - Never branch on rendered type or symbol strings (`"std$core$types$Option"`, `"Box<"`, `"Slice"`), and never keep a parallel name list beside the table: add a row, not a second matcher.
- **Fail closed, never silently degrade**: an unknown tag, malformed wire or metadata record, unmaterialized generic variant, or exhausted budget returns an explicit error or diagnostic.
  - Never fall back to `false`, empty facts, a `1`-word size, `clone(rec)` pass-through, or silent truncation.
  - Guard recursive structural walks with an explicit active `seen` set, not a `fuel = N` cap that silently returns uncanonicalized output on deep inputs.
- **Canonical names across module boundaries**: never bake unresolved inference variables (`?0`, `?l0`, `?r0`) into rendered names stored in AST, MIR, or ownership rows. Metadata emission and MIR lowering share one canonicalizer.
- **Exact identity over prefix or substring sniffing**: classify user vs. std items, diagnostics, and vtable slots by typed definitions and structured statuses, never by bare names, `startsWith`/`endsWith`/`contains`, or English error text (`"Type error: "`, `"Lowering failed:"`, `"internal:"`).
- **Delete retired paths completely**: removing a builtin, opcode, flag, or legacy representation removes its table row, wire tag, helpers, and dead tests in the same PR.

## Project Structure & Module Organization
Tersus is self-hosted in Tersus under `tersus/`. There is no Haskell implementation or MIR interpreter (`MirEval` and `TERSUS_PARSER=interpreted` are retired; the only non-lowered MIR evaluation is the validator in `lib/validation/`).

- `tersus/compiler/`: the single freestanding native `tersus` compiler binary (`compiler.tersus` and root CLI/pipeline/proof-assistant sibling files `bootstrapcmd`, `cliargs`, `clioutput`, `corpus`, `fmt`, `nativetests`, `pipeline`, `proofassist`, `proofedit`, `proofreplay`, `selectedcheck`, `singlefile`, `stdcache`, `testbatch`, `testselection`, `validate`, plus submodules `backend`, `bootstrap`, `capture`, `elf`, `fixtures`, `handoff`, `nativeabi`, `os`, `proof`, `proofbatch`, `receipt`, `stddeps`, and `testrunner`). It embeds filesystem/package/stdin capture, SHA-256 seed verification, `prlimit64` stack raising, persistent `F0` and `E0` workers, proof gating with per-function verdict caching, 3-side validator self-certification, freestanding ELF64 static audit, sealed-`memfd` `execveat(AT_EMPTY_PATH)` execution, source formatting (`tersus fmt`), and the native test runner (`tersus test`).
- `tersus/lib/`:
  - `lib/std/`: the installed standard library package (`core`, `word`, `eq`, `prelude`, `string`, `map`, `set`, `thread`, and freestanding `sys/{mem,linux,console,alloc,io,sha256,directory,runtime}`).
  - `lib/validation/`: the formal validator written in Tersus (`driver.tersus` entry). Certified by a fresh 3-side self-check (physical `std::core` storage, validator's own unpruned source, and freestanding runtime support) before caching or trusting.
  - `lib/elaborate/`: the elaborator (type checker, resolver, module loader, and MIR lowerer) written in Tersus (`elaborate.tersus` entry, importing `lib/parser/syntax/` and `lib/data/`).
  - `lib/mir/`: the 21 native MIR modules (`abi`, `analysis`, `copies`, `emit`, `encode`, `erase`, `full`, `instances`, `link`, `mono`, `moves`, `opt`, `origins`, `ownership`, `pack`, `reachability`, `reader`, `support`, `validationmono`, `verify`, `writer`) dispatched from `lib/mir/emit/emit.tersus`.
  - `lib/data/`: shared token, type, and AST codecs.
  - `lib/parser/`: parser grammar (`syntax/`), imported in process by `lib/elaborate/`.
- `tersus/bootstrap/`:
  - `tersus.sha256`, `runtime.sha256`: SHA-256 pins of the 2 pinned LLVM IR seeds (release assets tagged `bootstrap-<first 12 hex>`). `tersus.ll` combines the separately compiled compiler CLI (`c1_`, `@__tersus_unit_compiler`), elaborator/parser (`f1_`, `@__tersus_unit_frontend`), and MIR passes/emitter (`e1_`, `@__tersus_unit_emitter`) — each emitted natively by `mir/emit` with explicit `symbol-prefix`/`entry-symbol`/`external-rt-state`/`no-decls` options and concatenated directly with the `@tersus_get_argc`/`@tersus_get_argv`/`@tersus_set_args`-backed multi-mode dispatcher — into a single freestanding binary that dispatches same-binary internal `F0`/`E0` workers to in-process threads over a freestanding `%fs:16` TLS `IoCtx` futex mailbox (gated on `slotThreadBackend() == 0`, falling back to `__tersus_fe`/`__tersus_em` subprocesses when targeting another binary or when `TERSUS_INPROC_WORKERS=0`); `runtime.ll` is the freestanding `@tersus_*` runtime built from `std::sys::runtime` via `@export` entry discovery (`runtime-unit` emission).
  - `entry_fast.ll`: single-source freestanding Linux x86-64 `_start` entry shim (`@tersus_entry_checked_flag = weak dso_local global i64 0`, overridden at link time by a 1-line strong flag object for `--freestanding-checked`).
  - `build.sh`: cold-builds the freestanding static `tersus` executable from verified `tersus.ll` + `runtime.ll` + `entry_fast.ll` using only `clang`.
- `tersus/tools/test/`: freestanding parallel test supervisor (`tools/testrun.tersus` and `tools/test/`) used by `tersus test` for `-j`, timeouts, replay, structured reports, weighted sharding, and integration bridging.
- `tersus/examples/`: example programs. When editing a program with an embedded `SOURCE` in `tests/corpus/examples.tests`, keep the copy and its byte count in sync. Test the source as well as the corpus case.
- `tersus/tests/`:
  - `tests/corpus/*.tests`: 131 byte-counted declarative test suites (format in `tests/FORMAT.md`).
  - `tests/unit/*.tersus`: native `test`, `proof test`, and `reject test` unit suites run by `./tersus test --unit` (see `LANGUAGE.md#tests-in-source-files`).
  - `tests/fixtures/`: source fixtures (`// test:`), diagnostic `.stderr` snapshots, Markdown doctests, and supervisor fixture programs (see `compiler/fixtures/README.md`).
  - `tests/integration/*.{tersus,py,sh}`: integration suites driven in CI order by `scripts/run_integration.py` (freestanding allocators/SHA-256/memfd, ELF audit, Unicode parser classifier, formatter, `E0`/`F0` pass contracts, test runner/supervisor, and CLI/seed-mismatch refusal).

## Build, Test, and Development Commands
Work from `tersus/`.

### Cold build (zero Haskell, `clang` + 2 verified seeds only)
Provide verified seed files via `TERSUS_SEED_FILE` (`tersus.ll`) and `TERSUS_RUNTIME_SEED_FILE` (`runtime.ll`) (or place them under `bootstrap/`):
```sh
sh bootstrap/build.sh ./tersus
```

### CLI commands
Global flags before the subcommand: `--std-root <dir>`, `--package-root <name=dir>`, `--no-prelude`, `--freestanding-checked`, `--cache-dir <dir>`, `--repo-root <dir>`.
- `./tersus check <file|->`: elaborate, link, validate, and verify ghost erasure.
- `./tersus proof <explain|suggest|probe> <file>`: inspect proof state, retry a check with a larger budget, or replay an `affirm` in memory. See `tersus/PROOF_HELPER.md`.
- `./tersus run <file|-> [args...]`: validate, compile to native code, audit, and run in a sealed immutable `memfd`.
- `./tersus build <file|-> -o <output>`: validate, compile, audit, and write a freestanding static ELF executable (or hosted binary when foreign `extern fn` is declared).
- `./tersus llvm <file|->`: print validated LLVM IR.
- `./tersus mir [--ghost-data] <file|->`: print validated MIR.
- `./tersus owned <file|->`: print ownership-annotated MIR1.
- `./tersus assumptions <file|->`: list the user's unproved assumptions (`assume`, `Block::assumeRaw`/`assumeShared`, `axiom`, `extern fn`) with their positions; the installed std's own are not listed.
- `./tersus validate-self`: rebuild the validator from `lib/validation/driver.tersus` and run a fresh uncached 3-side self-check.
- `./tersus bootstrap [--check-fixpoints] [--emit-seed <path>] [--parallel] [--emit-unit <compiler|frontend|emitter|runtime> <path>] [--combine-seed <c.ll> <f.ll> <e.ll> <out.ll>]`: rebuild `C1`, `F1`, `E1` from source (optionally in parallel or one unit at a time, including `runtime` for `runtime.ll`), combine into unified `T1` (`tersus.ll`), and optionally write it or verify `T1 == T2` and `R1 == R2`.
- `./tersus fmt [--check | --write] [--package <name>] <file|->`: format or check a Tersus source file or `package.tersus` marker (`python3 scripts/check_format.py ./tersus <base>` checks all changed `.tersus` files in a diff).
- `./tersus test [--corpus | --unit | --integration | --all] [--list] [--bless] [--filter <substr> | --exact <id>] [--skip <substr>]... [--shard k/n] [--allow-empty] [-j N] [--format text|jsonl|json|junit] [--slowest N] [--failed] [--repeat N] [--shuffle SEED] [--weights FILE] [--timeout-ms MS] [paths...]`: list IDs or run `.tests` corpus suites, native `test`/`proof test`/`reject test` declarations, source fixtures, Markdown doctests, standalone `.tersus` tests, or integration suites. See `tests/FORMAT.md` and `tools/test/README.md`.

### Self-hosting rebuild
```sh
./tersus bootstrap --parallel --emit-seed /tmp/tersus.ll && ./tersus bootstrap --emit-unit runtime /tmp/runtime.ll && TERSUS_SEED_FILE=/tmp/tersus.ll TERSUS_RUNTIME_SEED_FILE=/tmp/runtime.ll sh bootstrap/build.sh ./tersus.new && mv ./tersus.new ./tersus
```

### Running tests
```sh
./tersus test tests/corpus
./tersus --freestanding-checked test --unit
./tersus test -j 4 --all
python3 scripts/run_integration.py --compiler ./tersus --bucket integration-runtime-a
python3 scripts/check_format.py ./tersus origin/master
python3 tests/integration/clone_elision.py ./tersus
python3 tests/integration/opt_replay.py ./tersus
python3 tests/integration/thread_launch_ir.py ./tersus
./tersus --freestanding-checked run tests/integration/freestanding_sys.tersus
./tersus --freestanding-checked run tests/integration/fs_freestanding.tersus
./tersus --freestanding-checked run tests/integration/pool_freestanding.tersus
./tersus --freestanding-checked run tests/integration/thread_launch_failure.tersus
./tersus --freestanding-checked run tests/integration/async_fs_freestanding.tersus
./tersus --freestanding-checked run tests/integration/os_threads.tersus
./tersus run tests/integration/os_threads.tersus
./tersus run tests/integration/os_threads_posix.tersus
./tersus --freestanding-checked run tests/integration/io_pool_teardown.tersus
./tersus --freestanding-checked run tests/integration/io_pool_teardown_posix.tersus
./tersus run tests/integration/io_pool_teardown_posix.tersus
./tersus --freestanding-checked run tests/integration/native_threads.tersus
./tersus run tests/integration/native_threads.tersus
./tersus --freestanding-checked run tests/integration/mt_alloc_cache.tersus
./tersus run tests/integration/mt_alloc_cache.tersus
./tersus --freestanding-checked run tests/integration/parallel_passes_regression.tersus
./tersus --package-root compiler="$PWD/compiler" --freestanding-checked run tests/integration/elf_audit_test.tersus
./tersus --package-root data="$PWD/lib/data" --package-root parser="$PWD/lib/parser" --freestanding-checked run tests/integration/parser_unicode.tersus
./tersus --package-root data="$PWD/lib/data" --package-root mir="$PWD/lib/mir" --package-root compiler="$PWD/compiler" --freestanding-checked run tests/integration/mir_passes_and_cli.tersus
./tersus --package-root data="$PWD/lib/data" --package-root mir="$PWD/lib/mir" --package-root compiler="$PWD/compiler" --freestanding-checked run tests/integration/mir_passes_and_cli_p2.tersus
./tersus --package-root data="$PWD/lib/data" --package-root mir="$PWD/lib/mir" --package-root compiler="$PWD/compiler" --freestanding-checked run tests/integration/mir_passes_cli_subproc.tersus
./tersus --package-root compiler="$PWD/compiler" --freestanding-checked run tests/integration/cache_and_seed_refusal.tersus
bash scripts/check-out-serializer.sh ./tersus
python3 scripts/perf_guard.py check-alloc ./tersus
python3 scripts/perf_guard.py lint --base origin/master --strict-base
```

## Performance & Compiler Hygiene
See `tersus/PERFORMANCE.md` for full details and profiling workflows. When changing `lib/elaborate/`, `lib/mir/`, `lib/std/sys/alloc.tersus`, or `compiler/`:
- **Never use `..base` struct-update syntax on large structs** (`St`, `LowSt`, `MoveState`, `Program`, `FullProgram`): Tersus currently lowers `S { f: v, ..s }` to `N` `takefield`s + `N` temp locals + an `N`-arg `makedata` (for 167-field `St`, ~919 LLVM IR lines and 274 `llvm.memcpy`s per update vs 33 lines and 1 `llvm.memcpy` for in-place `s.f = v;`). Mutate fields in place (`tmp = expr; s.f = tmp;` when `expr` is non-trivial so `assignref` stays `Rvalue::Use`) and pass `&mut St` to hot helpers (`emitIn`, `addTyIn`). Only fall back to `..s` when a field was previously partially moved out of `s` (annotate with `// perf-lint: allow`).
- **Borrow instead of cloning in passes**: iterate by index (`for i in 0..size(&xs) { x = &get(xs, i); ... }`) and read maps via `.keys()` + `.valueRefAt(i)` / `.lookupRef(&k)` instead of `HashMap::lookup` (which clones). Build `HashMap`/`HashSet` indexes once rather than linearly scanning `p.types`/`p.functions`/`locals` inside inner loops.
- **In-process `F0`/`E0` worker threads**: same-binary `startWorker` dispatches `E0` passes (`finish-lowered`, `check-spawns`, `link-merge-copies`, `val-encode`, `fused-emit`) synchronously via zero-copy `@export("__tersus_unit_e0_direct")` (`Box<E0DirectPair<System>, System>`, mode 10 in `entry_fast.ll`), runs single-compile `F0` / fallback text `E0` passes synchronously on the caller's thread (`@export("__tersus_unit_f0_oneshot")` / `@export("__tersus_unit_e0_oneshot")`, modes 11/12 over freestanding `%fs:16` gated on `slotInprocIoActive()` + `slotThreadBackend() == 0`, keeping `slotThreadsStarted == 0` until a parallel wave or pool runs and hosted glibc `%fs` untouched), and uses `startPersistentWorker` (`mode = 2` thread) for persistent `F0` caching in `tersus test`; `compiler.tersus` raises its own stack limit to 256 MiB (`raiseSelfStack()`) at startup. Cross-binary runs (e.g. Stage-2 `T1` fixpoints) and `TERSUS_INPROC_WORKERS=0` fall back to `std::process::Command` subprocess pipes.
- **Threaded parallel passes (`std::sync::parallel`)**: default to `workers = 4` (`TERSUS_VAL_WORKERS=4` matches CI), schedule largest functions/modules first (`lptFnOrder` / `lptMoveFnOrder` / `fePopHeaviestReady`), share read-only program/index state via `&` borrows directly in memory (zero `nrFork` / `memfd` IPC), scatter owned results via `listPopValue` in deterministic slot order with worker-unique const prefixes (`<sym>w<w>_`), and use worker-local allocation spans for concurrent per-module `F0` work and `E0` finish setup. Use joined counters for structured `moves_check` and process totals for whole passes only (see `PERFORMANCE.md`).
- **Allocator & dataflow invariants**: allocations `<= 1 MiB` (`sizeClass 1..43`) are pooled and `> 1 MiB` hit raw `mmap` (`large=` in `TERSUS_ALLOC_STATS=1`); keep single-threaded / disabled-stats fast paths. In `lib/mir/moves/`, prune dead locals at block exits (`pruneDeadMoveState`), gate joins on `sameState` (never `sameShape`), and preserve `lrModelled = true` on fast paths matching `makeNoneRule`.
- **Verify performance before submitting**: run `python3 scripts/perf_guard.py lint --base origin/master --strict-base`, `python3 scripts/perf_guard.py check-alloc ./tersus` (checks both `driver.tersus` and corpus per-invocation allocations), and `python3 scripts/perf_guard.py ab --base-bin <master-tersus> --head-bin ./tersus` (~60–75s matched-hardware A/B at `TERSUS_VAL_WORKERS=4`) on all compiler/stdlib PRs. `bootstrap/perf_budgets.json` is a **one-way ratchet** enforced mechanically by the Merge Train preflight gate: do not raise `max_*`, `bootstrap_max_rss_kb`, `bootstrap_max_val_run_s`, or `bootstrap_max_val_encode_s` ceilings to get a PR past CI — fix the regression instead (explicit owner approval via `budget-increase-approved` is required for any ceiling increase). When a performance PR drops any budgeted metric `> 15%` below baseline (flagged by `RATCHET NOTICE`), tighten `bootstrap/perf_budgets.json` with `python3 scripts/perf_guard.py ratchet ./tersus --write` (passing `--ir compiler.ll frontend.ll emitter.ll tersus.ll` when IR shrank) so gains stay locked in.
- **Recertification discipline (Stage A vs. Stage B rebases)**: At initial certification (Stage A), verify bootstrap fixpoint (`T1 == T2`, or re-pin `T2` and check `T2 == T3` if `T1 != T2`; `R1 == R2` when `lib/std/sys/runtime.tersus` changes), `validate-self`, integration suites, 16-shard corpus, and `perf_guard.py`. On `master` / speculative rebases (Stage B), use `python3 scripts/lean_recert.py --base <master> --base-seed <master-tersus.ll> --runtime-seed <runtime.ll> --cache-dir <dir> --out-dir <dir> --pin`: it verifies `--base-seed` against `<base>:tersus/bootstrap/tersus.sha256`, extracts unchanged units from `--base-seed`'s `; @tersus-unit-begin/end` markers during `T1`, prewarms once per binary, auto-scales `TERSUS_VAL_WORKERS` up to 16, caches `runtime.o`/`entry.o` (`boot-obj-v2`) + ThinLTO under `TERSUS_CACHE_DIR` in `bootstrap/build.sh` and verified unit IR (`unit-ir-v1`, bypass via `TERSUS_NO_UNIT_CACHE=1`), verifies full 3-unit `T1 == T2` plus `check-ir`, `check_format.py`, and `perf_guard.py lint --strict-base` in parallel, and automatically runs `perf_guard.py check-alloc` (whenever `compiler/` or `lib/` changed) plus changed corpus, unit, and manifest-listed integration tests (refusing unmapped test files unless `--allow-unmapped-tests` is passed) before succeeding or pinning, automatically attempting `T2 == T3` if `T1 != T2`; if it exits 2 for `lib/std/sys/` or `runtime.sha256` changes, run full `R1 == R2` certification. Single-stage warm `T1` is only for `lib/validation/`, `tests/`, docs, or CI. Always run every corpus/integration file added or modified on `master` since the previous base (`git diff --name-only <old_base>..<master> -- ':(top)tersus/tests/corpus/' ':(top)tersus/tests/integration/'`), PR-touched tests, conflict smoke tests, and `perf_guard.py lint --base <master> --strict-base` + `check-alloc` (when touching `compiler/` or `lib/`).

## Documentation Guidelines
Update the relevant runnable examples when syntax, APIs or proof behavior changes. Mark intentional refusals with their stage and diagnostic, and label fragments that need surrounding code. Run `./tersus test WRITING_TERSUS.md LANGUAGE.md PROOF_HELPER.md TESTING.md examples/README.md compiler/fixtures/README.md` from `tersus/`.

Keep `tersus/WRITING_TERSUS.md`, `tersus/PROOF_HELPER.md`, `tersus/LANGUAGE.md`, `tersus/examples/README.md`, `tersus/README.md`, `tersus/REPLACING_HASKELL.md`, `tersus/PERFORMANCE.md`, and the design documents (`MIR.md`, `DATA_MODEL.md`, `POINTERS.md`, `DROPS.md`, `REFERENCES.md`, `ALLOCATORS.md`, `CONCURRENCY_PROOFS.md`, `ASYNC.md`, `STEP31.md`) in sync with implementation changes.
