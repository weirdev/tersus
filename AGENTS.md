# Repository Guidelines

## Language Evolution and Compatibility
Tersus is in alpha. Breaking changes to syntax, semantics, APIs, and internal
representations are fully allowed when they improve the language or implementation.
Do not preserve compatibility through aliases, legacy paths, or extra complexity
unless the task explicitly requires it. Update affected library code, examples,
tests, documentation, and bootstrap artifacts as appropriate, and explain the
resulting behavior and migration when a change is user-visible.

## Project Structure & Module Organization
Tersus is self-hosted in Tersus under `tersus/`. There is no Haskell implementation or MIR interpreter (`MirEval` and `TERSUS_PARSER=interpreted` are retired; the only non-lowered MIR evaluation is the validator in `lib/validation/`).

- `tersus/compiler/`: the single freestanding native `tersus` compiler binary (`compiler.tersus` plus `os`, `elf`, `capture`, `handoff`, `receipt`, `proof`, `backend`, `bootstrap`, and `testrunner`). It embeds filesystem/package/stdin capture, SHA-256 seed verification, `prlimit64` stack raising, persistent `F0` and `E0` workers, proof gating with per-function verdict caching, 3-side validator self-certification, freestanding ELF64 static audit, sealed-`memfd` `execveat(AT_EMPTY_PATH)` execution, and the native test runner (`tersus test`).
- `tersus/lib/`:
  - `lib/std/`: the installed standard library package (`core`, `word`, `eq`, `prelude`, `string`, `map`, `set`, `thread`, and freestanding `sys/{mem,linux,console,alloc,io,sha256,directory,runtime}`).
  - `lib/validation/`: the formal validator written in Tersus (`driver.tersus` entry). Certified by a fresh 3-side self-check (physical `std::core` storage, validator's own unpruned source, and freestanding runtime support) before caching or trusting.
  - `lib/elaborate/`: the elaborator (type checker, resolver, module loader, and MIR lowerer) written in Tersus (`elaborate.tersus` entry, importing `lib/parser/syntax/` and `lib/data/`).
  - `lib/mir/`: the native MIR passes (`emit`, `link`, `moves`, `lists`, `mono`, `validationmono`, `encode`, `ownership`, `opt`, `erase`, `verify`, `full`, `instances`) dispatched from `lib/mir/emit/emit.tersus`.
  - `lib/data/`: shared token, type, and AST codecs.
  - `lib/parser/`: parser grammar (`syntax/`), imported in process by `lib/elaborate/`.
- `tersus/bootstrap/`:
  - `tersus.sha256`, `runtime.sha256`: SHA-256 pins of the 2 pinned LLVM IR seeds (release assets tagged `bootstrap-<first 12 hex>`). `tersus.ll` combines the separately compiled compiler CLI (`c1_`, `@__tersus_unit_compiler`), elaborator/parser (`f1_`, `@__tersus_unit_frontend`), and MIR passes/emitter (`e1_`, `@__tersus_unit_emitter`) — each emitted natively by `mir/emit` with explicit `symbol-prefix`/`entry-symbol`/`external-rt-state`/`no-decls` options and concatenated directly with the `@tersus_get_argc`/`@tersus_get_argv`/`@tersus_set_args`-backed multi-mode dispatcher — into a single freestanding binary that spawns itself for internal workers (`__tersus_fe`, `__tersus_em`); `runtime.ll` is the freestanding `@tersus_*` runtime built from `std::sys::runtime` via `@export` entry discovery (`runtime-unit` emission).
  - `entry_fast.ll`: single-source freestanding Linux x86-64 `_start` entry shim (`@tersus_entry_checked_flag = weak dso_local global i64 0`, overridden at link time by a 1-line strong flag object for `--freestanding-checked`).
  - `build.sh`: cold-builds the freestanding static `tersus` executable from verified `tersus.ll` + `runtime.ll` + `entry_fast.ll` using only `clang`.
- `tersus/examples/`: example Tersus programs checked by `tests/corpus/examples.tests`.
- `tersus/tests/`:
  - `tests/corpus/*.tests`: 31 byte-counted declarative test suites (format in `tests/FORMAT.md`).
  - `tests/integration/*.tersus`: native Tersus integration tests (freestanding allocators/SHA-256/memfd, ELF audit, Unicode parser classifier, `E0`/`F0` pass contracts, CLI and seed-mismatch refusal).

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
- `./tersus run <file|-> [args...]`: validate, compile to native code, audit, and run in a sealed immutable `memfd`.
- `./tersus build <file|-> -o <output>`: validate, compile, audit, and write a freestanding static ELF executable (or hosted binary when foreign `extern fn` is declared).
- `./tersus llvm <file|->`: print validated LLVM IR.
- `./tersus mir [--ghost-data] <file|->`: print validated MIR.
- `./tersus owned <file|->`: print ownership-annotated MIR1.
- `./tersus assumptions <file|->`: list unproved assumptions (`assume`, `axiom`, `extern fn`).
- `./tersus validate-self`: rebuild the validator from `lib/validation/driver.tersus` and run a fresh uncached 3-side self-check.
- `./tersus bootstrap [--check-fixpoints] [--emit-seed <path>] [--parallel] [--emit-unit <compiler|frontend|emitter|runtime> <path>] [--combine-seed <c.ll> <f.ll> <e.ll> <out.ll>]`: rebuild `C1`, `F1`, `E1` from source (optionally in parallel or one unit at a time, including `runtime` for `runtime.ll`), combine into unified `T1` (`tersus.ll`), and optionally write it or verify `T1 == T2` and `R1 == R2`.
- `./tersus test [--shard k/n] [--filter <substr>] [paths...]`: run `.tests` corpus suites and `.tersus` integration tests over persistent workers.

### Self-hosting rebuild
```sh
./tersus bootstrap --parallel --emit-seed /tmp/tersus.ll && ./tersus bootstrap --emit-unit runtime /tmp/runtime.ll && TERSUS_SEED_FILE=/tmp/tersus.ll TERSUS_RUNTIME_SEED_FILE=/tmp/runtime.ll sh bootstrap/build.sh ./tersus.new && mv ./tersus.new ./tersus
```

### Running tests
```sh
./tersus test tests/corpus
./tersus --freestanding-checked run tests/integration/freestanding_sys.tersus
./tersus --freestanding-checked run tests/integration/fs_freestanding.tersus
./tersus --freestanding-checked run tests/integration/pool_freestanding.tersus
./tersus --freestanding-checked run tests/integration/async_fs_freestanding.tersus
./tersus --freestanding-checked run tests/integration/os_threads.tersus
./tersus run tests/integration/os_threads.tersus
./tersus run tests/integration/os_threads_posix.tersus
./tersus --freestanding-checked run tests/integration/native_threads.tersus
./tersus run tests/integration/native_threads.tersus
./tersus --package-root compiler="$PWD/compiler" --freestanding-checked run tests/integration/elf_audit_test.tersus
./tersus --package-root data="$PWD/lib/data" --package-root parser="$PWD/lib/parser" --freestanding-checked run tests/integration/parser_unicode.tersus
./tersus --package-root data="$PWD/lib/data" --package-root mir="$PWD/lib/mir" --package-root compiler="$PWD/compiler" --freestanding-checked run tests/integration/mir_passes_and_cli.tersus
./tersus --package-root compiler="$PWD/compiler" --freestanding-checked run tests/integration/cache_and_seed_refusal.tersus
```

## Documentation Guidelines
Keep `tersus/LANGUAGE.md`, `tersus/examples/README.md`, `tersus/README.md`, `tersus/REPLACING_HASKELL.md`, and the design documents (`MIR.md`, `DATA_MODEL.md`, `POINTERS.md`, `DROPS.md`, `REFERENCES.md`, `ALLOCATORS.md`, `CONCURRENCY_PROOFS.md`, `ASYNC.md`, `STEP31.md`) in sync with implementation changes.
