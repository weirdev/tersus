# Repository Guidelines

## Language Evolution and Compatibility
Tersus is in alpha. Breaking changes to syntax, semantics, APIs, and internal
representations are fully allowed when they improve the language or implementation.
Do not preserve compatibility through aliases, legacy paths, or extra complexity
unless the task explicitly requires it. Update affected library code, examples,
tests, documentation, and bootstrap artifacts as appropriate, and explain the
resulting behavior and migration when a change is user-visible.

## Project Structure & Module Organization
The active implementation lives in `tersus/`, a Stack-based Haskell package.

- `tersus/src/`: core language, MIR, proof, and utility modules (the shared
  definitions are split by concern: `Types` is the core type language,
  `Syntax` is the AST and proof terms, `Elaboration` the templates and import
  environments that interfaces carry, and `Solver` is the proof solver state).
  Type checking is the elaborator written in Tersus (`lib/elaborate/`); there
  is no Haskell checker. The CLI entry point is `tersus/app/Main.hs` (logic in
  `src/Cli.hs`).
  Packages and modules are loaded by the elaborator written in Tersus
  (`lib/elaborate/load.tersus`) from a snapshot the host captures
  (`src/Modules.hs`, with the module graph types in `src/PackageData.hs`).
  The other package modules are `src/Interface.hs` (what a checked module exposes to
  its importers), `src/LibPackage.hs` (the
  compiler libraries compiled once as the modules of the package `std`, from
  the `PreludeSource` texts) and `src/Link.hs`
  (transporting the lowered modules to the native linker in `lib/mir/link/`,
  which merges units, completes environments and prunes unreachable definitions); `src/ElaborateRequest.hs` is the elaborator's requests and responses: a load of
  a program, a package or the compiler libraries, and one module given as
  statements (`AST_DATA.md`), and `src/ElaboratorTool.hs` the executables that
  answer them (`bootstrapLoader`, the seed F0, for the compiler's own code;
  `sourceLoader` for the programs it is given); `src/Pipeline.hs` sends a
  program or a package's snapshot and the compiler libraries for the elaborator
  to load, parse, resolve, select libraries and check (the package path in
  `src/PackageCompile.hs`), then lowers and links the modules with the
  libraries the elaborator selected.
- `tersus/lib/` (Tersus sources the Haskell implementation depends on).
  `lib/std/` holds the standard library: the ordinary installed package `std`, whose
  modules are compiled via the ordinary `LoadPackage` path (`src/LibPackage.hs`) from
  their `PreludeSource` texts under canonical names (`std$core$types$List`). Its `package.tersus`
  sets `noPrelude = true;` and binds the protocol roles: `List` and `Box` to `core::types`,
  `Clone`, `Copy`, `Drop` and `Deref` to `core::ownership`, and `Eq` to `eq::Eq` (LANGUAGE.md,
  "Protocol bindings"); a module provides only the roles its package's marker binds. When a
  compilation unit's effective `noPrelude` is `false`, `lib/elaborate/load.tersus` inserts the
  fixed listed prelude imports from `std` into every file (packages, standalone files, and stdin)
  before import discovery and declaration seeding:
  - `core/ownership`: the traits `Clone`, `Copy`, `Drop` and `Deref`.
  - `core/types`: the structs `List` and `Box` that a list and a Box are values
    of, with their layout invariants and their Drop impls.
  - `core/clone`: the Clone impls of lists, arrays and Boxes.
  - `core/storage`: ordinary `List` and `Box` storage operations (`listNew`..`listFilled`, `boxNew`, `boxUnbox`) compiled in the single ordinary `std` `LoadPackage` pass (`src/LibPackage.hs`) alongside `core/types` and `core/clone`, validated by `ValidatorNative` before use, and linked by `MirLists` in ghost-erased form after user validation.
  - `word/word`: the ordinary byte and fixed-width integer helpers (`toByte`, `toInt`,
    and inherent `from`/`toInt` methods on `Byte`, `I8`, `I16`, `I32`, `U16`, `U32`) over
    the explicit `intrinsic::narrow*`/`intrinsic::widen*` machine intrinsics.
  - `eq/eq`: the trait `Eq` that `=` and `!=` call, and its impls for lists,
    arrays and Boxes.
  - `prelude/prelude`: the traits `Sequence`, `Growable` and `Hash` (with
    `hashCombine`).
  - `string/string`, `map/map` and `set/set`: `String` (and the trait `Format`),
    `HashMap` (and its `Entry`) and `HashSet`, each importing what it uses from
    `std` explicitly.
  - `thread/thread`: the linear `Thread`, selected for programs that mention it.
  - `sys/{mem,linux,console,alloc,io,sha256,runtime}`: zero-container freestanding OS, raw-page/fixed allocator (`System` with 16 B–2 MiB pooled free lists, `Checked`, `Arena`, `Fixed`), buffered I/O, diagnostics, and SHA-256 modules built over explicit `intrinsic::*` machine/kernel ABI intrinsics (`src/Native.hs`, `src/Freestanding.hs`, `test/TestFreestanding.hs`). Not in the default prelude; provides the default freestanding Linux x86-64 static ELF runtime pinned by `bootstrap/runtime.sha256` (`$TERSUS_RUNTIME_SEED_FILE`, `dev/runtime-seed/Main.hs`) with zero C runtime (`LlvmRuntime.hs` deleted), zero default libc/CRT linkage, and fail-closed target gating for non-`linux-x86_64` hosts. Programs with explicit foreign `extern fn` declarations link against host libc while keeping all `@tersus_*` runtime services in pure-Tersus `runtime.ll`.
  - `stdlib.tersus`: the standard library written in Tersus. Embedded by
    `PreludeSource` and parsed by `StdLibDefs`, which is where the builtins it
    declares get their contracts; it is not linked into user programs.
  - `validation/`: the validator package. Fourteen declarative sibling files
    separate the data model, relations, differences, context/linear reasoning, sequence facts,
    goal proofs, state/joins, evaluation/execution, saturation and control flow.
    They remain one root module. `driver.tersus` is the sole entry and imports
    each provider explicitly; reference queries call the same unpruned linked
    program without running the driver. `PreludeSource.validationPackageFiles`
    embeds all files and the package marker. `ValidatorNative` requires the
    full validator source and physical List/Box proofs before use.
  - `elaborate/`: the elaborator written in Tersus (`REPLACING_HASKELL.md`),
    the compiler's type checker: it answers an elaboration request
    (`AST_DATA.md`) for a program or a module, with the module's interface.
    It also resolves a package module's names to canonical names
    (`resolve.tersus`, `rewrite.tersus`), selects the compiler libraries a
    program or module is given (`libraries.tersus`), and lowers each module it
    accepts to its MIR (`lower.tersus` and the `lower*.tersus` files beside
    it), which its answer carries and the compiler finishes
    (`Lowering`, `MirMoves.finishLowered`).
    Its declarative sibling files are one root module with `elaborate.tersus`
    as the entry. `PreludeSource.elaboratePackageFiles` embeds it. The compiler
    runs the pinned seed F0 built from it (`ElaboratorTool`), or stage 1 built
    from the sources when they are not the seed's (`ElaboratorNative`).
  - `mir/`, `data/`, `parser/` and `ast_reader/`: the compiler's own programs,
    four packages beside `validation/` with their own `package.tersus`
    markers. `testHostValidation` validates the parser, the AST reader, the MIR
    reader, checker, eraser and emitter, and the elaborator, and says what running them with no input does.
    `mir/emit/emit.tersus` is the LLVM emitter written in Tersus, and
    `mir/mir_reader/mir_reader.tersus` / `mir/mir_verify/mir_verify.tersus` /
    `mir/mir_erase/mir_erase.tersus` are the standalone MIR reader, checker and
    ghost-erasure entries; the shared verifier and eraser modules live in
    `mir/verify/` and `mir/erase/` and are dispatched directly by the emitter
    (`pass verify`, `pass erase`) so `MirHousekeeping` builds no separate
    checker or eraser executables.
    `mir/ownership/` holds the ownership, reference-write, and fused backend
    passes; the emitter's executable runs `pass ownership`, `pass expand`,
    `pass prune-expand`, `pass mono-ownership`, `pass mono-ownership-emit`, and
    `pass ownership-emit`. `mir/mono/` specializes native generic functions over
    the complete `mir/full/` MIR3 codec; the emitter dispatches `pass mono`.
    The native seed contains this dispatcher. Validation encodes and
    serializes validator inputs solely through `mir/encode/` via
    `pass validation-encode` and `pass validation-mono-encode` (which runs
    `mir/validationmono/` in process when generic functions are present,
    keeping contracts and ghosts), and fetches refusal obligation notes on
    demand via `pass validation-note` and `pass validation-mono-note`.
    `SelfHostedMir.hs`'s Haskell encoder is retired: it now holds only the
    MIR view helpers (`validationView`, `sourceContainerView`,
    `needsValidationMono`, `retainValidationTemplates`), the wire
    deserializer (`deserializeWireFunction`), and the interpreted validator
    entry points (`validateMirSubset`, `validateByTersus`) backed by the
    native encoder. `pass validation-mono` and
    `MirMono.monomorphizeForValidation` remain only for standalone
    validation-mono parity tests.
    `mir/link/` uses the same complete MIR3 codec for `pass link`; the Haskell
    `Link` wrapper uses the pinned emitter seed to avoid cycling through stage 1.
    `TestLink` checks canonical MIR3 fingerprints and exact Link refusals.
    `mir/moves/` (`pass moves`, `pass finish-lowered`, `pass check-spawns`)
    and `mir/lists/` (`pass lower-lists`) are dispatched from the same pinned
    emitter seed; the retired Haskell move checker in `MirMoves.hs` and list/Box
    rewriter in `MirLists.hs` are deleted, leaving thin native-pass bridges
    (plus `MirLists`'s `hasLists` check and storage-unit linking).
    The emitter's declaration-only `types.tersus`,
    `values.tersus`, `operations.tersus`, `functions.tersus` and
    `helpers.tersus` files are siblings of `emit.tersus` in one `mir::emit`
    module; only `emit.tersus` runs. `data/` holds the shared token, type and
    AST codecs, the reader of AST data (`data::reader`, which the AST
    reader runs and the elaborator written in Tersus reads its requests with)
    and the renumbering of an arena into the order the data is written in
    (`data::arena`), `parser/parser.tersus` is the native parser (a driver of the grammar in
    `parser/syntax/`, which the elaborator imports to parse in process) and
    `ast_reader/ast_reader.tersus` the AST reader (`AST_DATA.md`). All are
    embedded by `PreludeSource` (`mirPackageFiles`, `dataPackageFiles`,
    `parserPackageFiles`, `astReaderPackageFiles`) and listed in
    `package.yaml`.
- `tersus/examples/`: example programs, all loaded and checked by
  `testExamples` (see Testing Guidelines).
- `tersus/bootstrap/emitter.sha256`: the SHA-256 pin of the seed IR the Tersus
  emitter is bootstrapped from; the seed itself is a GitHub release asset
  (see Build, Test, and Development Commands). An optional second word is the
  build association: an ordinary Stack or Cabal build that reaches it uses the
  published seed instead of making the emitter from source (`STEP31.md`). CI's
  run on a push to master commits the association it certified for that
  commit when it differs; a PR that reseeds writes the digest alone.
- `tersus/bootstrap/parser.sha256`: the SHA-256 pin of the native parser LLVM
  seed; `TERSUS_PARSER_SEED_FILE` supplies verified local bytes before release.
- `tersus/bootstrap/frontend.sha256`: the SHA-256 pin of the elaborator's LLVM
  seed (F0), then the fingerprint of the sources it was made from;
  `TERSUS_FRONTEND_SEED_FILE` supplies verified local bytes. The compiler
  type-checks with F0 (see the elaborator seed under Build, Test, and
  Development Commands).
- `tersus/test/`: regression tests. `TestTersus.hs` runs the test groups; the
  groups live in `TestBasics`, `TestValidation`, `TestProofs`, `TestControl`,
  `TestData`, `TestPipeline`, `TestNative`, `TestOwnership`, `TestTraits`,
  `TestArrays`, `TestBox`, `TestDeref`, `TestPointers`, `TestBorrow`,
  `TestCopies`, `TestEq`, `TestGenerics`, `TestSequence`, `TestStrings`, `TestBytes`,
  `TestConnectives`, `TestMirData`, `TestMirReader`, `TestMirVerify`,
  `TestMirEmit`, `TestBootstrap`, `TestFrontendBootstrap`, `TestParity`, `TestAstData`, `TestDifferential`
  (the request recorder of `test/Differential.hs`, which also compares another
  elaborator with the compiler's) and `TestElaborate` (the opt-in mutation
  control), with the shared harness in `TestHarness`.

## Build, Test, and Development Commands
Work from `tersus/`.

- `--package-root name=directory` maps an ordinary package name to an external
  root; `--std-root directory` supplies the installed `std` root without changing
  default prelude activation. Both use the normal resolver. `--no-prelude`
  disables implicit source declarations/interfaces for the entry unit; a
  `package.tersus` marker may instead contain `noPrelude = true;` for all files
  in that package, including dependencies. These options precede the command
  and also apply to standalone files and stdin. Validation and native tools'
  bootstrap proofs remain mandatory.
- `stack build`: compile the Haskell package and surface warnings. CI
  (`.github/workflows/ci.yml`) runs `stack build --test --no-run-tests` and
  then `stack test`, both from `tersus/`.
- The package builds the executable `tersus-exe`:
  `stack run tersus-exe -- <command> <file>`. Commands (`src/Cli.hs`):
  - `check <file>`: parse and validate a program.
  - `run <file> [args]`: validate, compile to native code and run (needs
    clang), passing any extra arguments to the program.
  - `eval <file> [args]`: run the validated MIR with the reference interpreter
    instead (what `testNative` compares native code with); no compiler needed.
  - `mir <file>`: print the validated MIR; `mir --data <file>` prints the MIR
    that native code is made from as data (`MirData`; the input of the emitter
    written in Tersus).
  - `owned <file>`: print the MIR that native code is made from, with moves,
    copies and frees.
  - `llvm <file>`: print the LLVM IR of a validated program (written by the
    emitter in Tersus, `lib/mir/emit/emit.tersus`, which is built with clang on
    first use from the seed (a release asset pinned by
    `bootstrap/emitter.sha256`, fetched and verified on first use; a seed at
    `$TERSUS_SEED_FILE` or `bootstrap/emitter.ll` is used instead when
    present) and cached; `Bootstrap`).
  - `build <file> -o <output>`: compile a validated program to an executable
    with clang (which `testNative` also needs to run the executables; it
    passes without).
  - `assumptions <file>`: print what the program takes on trust (`assume`,
    `Block::assume`, `extern fn` and `axiom`), which the validator does not
    prove.
  - Use `-` as the file to read the program from standard input.
  `testNative` runs native programs under the freestanding raw-page `Checked`
  allocator (guard pages, `0xCC` canaries, `0xDD` poison + `PROT_NONE` UAF
  quarantine, exit-time leak checks) and audits freestanding ELF binaries;
  the heap model of `testOwnership` needs no compiler.
- If a change alters what the emitter in Tersus produces (a change to
  `lib/mir/emit/emit.tersus` or to what it is built from), regenerate the seed
  into a temporary file only when that succeeds:
  `stack run emitter-seed -- emit /tmp/emitter.ll.new` (it checks that stage 0
  and stage 1 own and emit the emitter alike; after a change to what the
  ownership passes in `lib/mir/ownership/` write, run
  `stack run emitter-seed -- advance` first, pin its output, and `emit` from it,
  which must give the same bytes; `STEP31.md`),
  then `sha256sum /tmp/emitter.ll.new`, upload it as the `emitter.ll` asset of a
  new GitHub release tagged `bootstrap-<first 12 digits of that digest>`,
  put the digest in `bootstrap/emitter.sha256`, and let `TestBootstrap`
  check the stage 0 / stage 1 fixpoint. Do not write straight into a seed
  file the running compiler is using.
- The elaborator seed (F0): `bootstrap/frontend.sha256` holds the seed's
  SHA-256 and then the fingerprint of what it was made from (the
  `lib/elaborate` and `lib/data` files, the parser's grammar in
  `lib/parser/syntax/` with its Unicode classifier, the builtin
  table and the protocol headers; `stack run frontend-seed -- sources` prints
  it). The compiler uses
  F0 while the fingerprint matches and builds stage 1 from the sources when it
  does not, and `testFrontendBootstrap` fails on a mismatch: a change to any
  of those comes with a new seed in the same PR, as for the emitter. Run
  `stack run frontend-seed -- emit /tmp/frontend.ll.new "$(git rev-parse HEAD)"`
  (it builds F1, the elaborator elaborated by F0, and F2, elaborated by F1,
  requires F2 to be F1, and writes F1's IR); when the change makes the
  elaborator elaborate its own source differently, so that F2 is not F1, use
  `advance` instead (F2's IR) and `emit` again from it. A change to the
  request or response that the pinned seed cannot read has no bootstrap path
  of its own: make it in two PRs, the first teaching the elaborator to read
  both forms (with a new seed), the second dropping the old one. Then
  `sha256sum /tmp/frontend.ll.new`, publish it as the `frontend.ll` asset of a
  release tagged `bootstrap-<first 12 digits of its digest>`, put the digest
  and the fingerprint in `bootstrap/frontend.sha256`, and let
  `testFrontendBootstrap` check it: `emit` with `TERSUS_FRONTEND_SEED_FILE` set
  to the new seed and the same commit gives the same bytes. Never write into a
  seed file the running compiler is using.
- Production parsing is in process in the elaborator written in Tersus, which
  imports the parser's grammar (`lib/parser/syntax/`); the parser executables
  P1 (current sources) and P0 (pinned seed) answer the file protocol for the
  parser's tests and fixpoint. `StdLibDefs` and the snapshot's import prefixes
  use the pinned native P0 leaf;
  there is no Haskell grammar or fallback. Building Haskell needs no clang
  or network; the first language parse needs clang and verified parser/emitter
  seeds. The parser seed override is `TERSUS_PARSER_SEED_FILE` (the emitter's
  remains `TERSUS_SEED_FILE`). `AST_DATA.md` describes seed regeneration through
  the exact prepared parser package and its P0/P1/P2 fixpoint.
- `stack test`: run the custom Haskell test harness in `test/TestTersus.hs`,
  which runs each registered group in a process of its own, with its share
  of the processors (`-N1` when a runner has more groups than workers);
  `stack test --test-arguments='-j 1'` runs the groups one at a time, and
  `stack test --test-arguments='testBorrow testCopies'` runs only those groups.
  `testNative`, `testMirEmit`, `testMirVerify`, `testMirSelfHosted`,
  `testAstData`, `testParser`, `testAstReader`, `testSharedCache`,
  `testMirLowered`, `testModules` and `testDifferential` each
  register four batches named `<original>:1/4` through `<original>:4/4`. The AST/parser corpora partition
  samples without splitting package declaration contexts; all emitter
  helper files share one prepared-parser comparison.
  Selecting an original name selects all its batches; shard filters intersect
  the full-suite assignment. Self-hosted batches build the interpreted validator
  in each process to preserve sharing in its program; they can run on different
  shards. The linked emitter checks share one snapshot and worker. Native
  memory-limit cases stay ordered in one batch.
  `testBootstrap` remains one private cold group. Parser bootstrap registers
  `testParserBootstrap:1/2` for the genuine cold/refusal/reuse checks and
  `testParserBootstrap:2/2` for repair and fixpoint checks from independent
  private copies of the runner's ordinary tool cache. Ordinary preparation
  is counted in the latter group and never credited to the cold pair.
  `testParity` registers `testParity:validation:1/4` through `testParity:validation:4/4`
  (the compiled and interpreted validator compared over the corpus, split in
  four) and `testParity:mirReader` (the Tersus MIR reader's round trips), which
  build none of the same programs.
  `testFrontendBootstrap` builds the elaborator seed F0 and the stages F1 and
  F2 and checks their fixpoint (`REPLACING_HASKELL.md`, "The frontend seed").
  CI reserves one runner for each of these four bootstrap groups; the
  remaining groups use eleven runners, with four worker processes per runner.
  Native-storage helper, contract, parser and emitter checks are separate
  groups so their slow checks can run on different runners.
  Each group goes to the runner it lengthens least, by a simulation of how the
  harness runs a runner's groups (`TestScheduling.runnerSpan`: four workers,
  the memory budget, longest first), from `TestScheduling.groupWeight`, the
  median processor time of each group on CI, and `estimatedPeakMiB`, its
  measured peak memory (the harness prints it as `[CPU] <group> <s>s`;
  `dev/ci_weights.py` prints the rows from CI logs; refresh them when a
  group's time moves).
  `testHostValidation` validates the compiler's own programs (the parser, the
  AST reader, the MIR reader, checker and eraser, the emitter and the
  elaborator) in full: it registers one group per program
  (`testHostValidation:parser` through `testHostValidation:elaborator`), each
  checking every function of its program, several at once, and reporting every
  function that does not validate. Its groups run with the compacting collector
  (`+RTS -c`), which holds the elaborator's program in half the memory a
  copying collection needs. It runs only when named, and never in a
  shard (`TestScheduling.optInGroups`), as does `testElaborateMutant` (an
  elaborator whose unification is broken, which the differential against the
  compiler's elaborator has to catch; it builds an elaborator of its own). CI
  runs `testHostValidation` in three lanes: elaborator, emitter, and the other
  tools. A pull request reuses verdicts for unchanged functions (a function's
  data holds the contracts of what it calls; a new validator invalidates its
  verdict namespace). A push to master proves every function again.
  The required aggregate check requires every runner to pass. Ordinary PR
  shards stop a timed-out test step before the runner deadline so CI can
  retain its log. Live `[SLOW_CASE]` lines identify cases still running after
  30 seconds without changing the test summary.
- `ghci` then `:load Pipeline`: quick interactive workflow noted in
  `tersus/README.md`.

## Coding Style & Naming Conventions
Follow the existing style in `tersus/src`: 4-space indentation, explicit type signatures for top-level helpers when useful, and `CamelCase` for data constructors and module names. Use `camelCase` for functions such as `parseStatementBlock` and `evalReturningBlock`. Keep parser and proof code split by concern instead of growing monolithic files.

`tersus.cabal` is generated from `package.yaml` by hpack: edit `package.yaml`
and let Stack regenerate the `.cabal` file; do not hand-edit it. A new file
under `lib/` that the build depends on also needs an `extra-source-files`
entry in `package.yaml`, and a `PreludeSource` embedding if Haskell code has
to read it at compile time.

## Testing Guidelines
Add or update Haskell tests in the matching module under `tersus/test/` (and list a new group in `TestTersus.hs`) alongside the affected parser, evaluator, or validator behavior. Existing tests group cases with names like `testParseEval` and `testValidationFail`; follow that pattern and make failures readable. Run `stack test` before opening a PR.

Note: the Haskell test harness is custom. It prints `[PASS]`/`[FAIL]` per case and a final `Summary: N passed, M failed` line, and exits non-zero if any case fails, so the process exit code is reliable. It runs each group in a process of its own, several at a time (at most one process per group, and no more than the machine has processors), and prints a `[TIME] <group> <s>s` line per group so a slow group is easy to find; a group that dies without reporting a result is counted and printed as `[CRASH]`. Because the groups are separate processes, a test must not depend on another group having run, and anything global (a locale, `XDG_CACHE_HOME`, a fixed temporary file name) is per group rather than per run. Example programs in `tersus/examples/` are loaded and checked by `testExamples`, so a new or edited example needs a matching expectation in `tersus/test/TestPipeline.hs`.

## Documentation Guidelines
Keep `tersus/LANGUAGE.md` in sync with user-visible syntax (including comments), builtins, validation statements, rewrite rules, contracts, and known language limitations. Keep `tersus/examples/README.md` in sync with the programs in `tersus/examples/`. Update the interpreter-flow section in `tersus/README.md` when parser, concrete evaluation, validation, scope, function-call, or CLI behavior changes. Include small Tersus snippets when documenting grammar or proof behavior.

The design and status documents in `tersus/` are part of the documentation:
update whichever of `MIR.md`, `DATA_MODEL.md`, `POINTERS.md`, `DROPS.md`,
`REFERENCES.md`, `ALLOCATORS.md`, `ASYNC.md`, `STEP31.md` and `REPLACING_HASKELL.md`
describes the area a change touches, including its Status section when what
is built changes, and the roadmap in `tersus/README.md` when a step's state
changes.

## Commit & Pull Request Guidelines
Recent history uses short, direct subjects such as `Minor cleanup` and feature-focused summaries. Prefer concise imperative commits that describe behavior, not process; avoid `Checkpoint` for reviewable work. PRs should include a brief problem statement, the chosen approach, and exact verification commands. Link related issues when available and include example Tersus snippets when grammar or proof behavior changes.

## Contributor Notes
Keep experimental and development-only work out of the production Haskell
library and the `tersus-exe` CLI; put it under `tersus/dev/` or in examples, and wire it into `package.yaml` as its own
executable or test target rather than into the library.
