# Replacing Haskell with Tersus

**Status: Complete.** The Haskell compiler, MIR interpreter (`MirEval`), interpreted parser path (`TERSUS_PARSER=interpreted`), Haskell test suite (`test/`), and throwaway `dev/` micro-tools have been retired. Zero `.hs` files remain in the repository.

The compiler is now a single freestanding static Linux x86-64 ELF binary built from `tersus/compiler/` (`tersus`), cold-bootstrapped from 2 pinned LLVM IR seeds (`bootstrap/tersus.sha256` + `bootstrap/runtime.sha256` + single-source `bootstrap/entry_fast.ll` + `clang` via `bootstrap/build.sh`). Unified `tersus.ll` is assembled by direct concatenation of `C1` (`c1_`, `@__tersus_unit_compiler`), `F1` (`f1_`, `@__tersus_unit_frontend`), and `E1` (`e1_`, `@__tersus_unit_emitter`) emitted natively with `mir/emit`'s `EmitOpts`, `define hidden` linkage, and structured `; @tersus-hdr-*` / `; @tersus-fn` chunk markers plus the `@tersus_get_argc`/`@tersus_get_argv`/`@tersus_set_args` multi-mode dispatcher (zero LLVM IR line rewriting in `combineUnifiedSeed`, `assembleRuntimeCoreIr`, or `splitIrIntoChunks`); `runtime.ll` is emitted directly from `std::sys::runtime` via `@export("tersus_*")` entry discovery (`runtime-unit` mode), with `runtimeAbiIr()` reduced to the 11 true calling-convention/void/noreturn/`i32`/`i128` ABI adapters. Every user and compiler build passes through the 3-side self-certified validator (`lib/validation/driver.tersus`), unconditional post-validation ghost erasure (`checkPostValidateErase`), structured `DefKind::ExternFn` hosted detection, freestanding ELF64 static audit (`compiler/elf/elf.tersus`), and sealed-`memfd` `execveat(AT_EMPTY_PATH)` execution (`tersus run`). The test suite lives in `tersus/tests/corpus/` and `tersus/tests/integration/`, run directly by `tersus test`.

The historical survey below records the original Haskell baseline from GitHub master `a9e12e6cc8aa0337e1a44b6fff570e58ada5732b` (2026-11-05) before retirement.

## Survey baseline

At `a9e12e6`, `tersus/src/` had 45 Haskell files and 21,816 lines. The table
records that baseline; ownership is now a Tersus pass, `MirOwnership.hs` is
deleted, and its operand-role helpers for move checking are in `MirMoves`.

| Area | Main modules |
|---|---|
| Elaboration | `TypeCheck` (1,790), `TypeCheckCore` (1,663), `Types`, `Syntax`, `Solver` |
| MIR and passes | `MirLower` (1,247), `MirMoves` (719), `Mir` (698), `MirLists` (515), `MirMono` (276); the former 1,196-line ownership transform is deleted |
| Parser and data bridges | `AstData`, `DataCodec`, `ParsedFile`, `TersusParser`, `SourceParse`, `FileParserProtocol`, `ParserSeed`, `MirData` |
| Validation host | `SelfHostedMir` (3,090), `ValidatorNative` (349) |
| Packages and linking | `Modules` (1,362), `ModuleResolve` (535), `Link` (347), `Interface` (269), `PackageCompile` (268), `LibPackage` (164) |
| Runtime and host | `MirEval` (802), `MirHousekeeping`, `Native`, `Seed`, `Bootstrap`, `PreludeSource`, `LlvmRuntime`, `Pipeline`, `Cli`, utilities |

At the same baseline, `test/*.hs` had 17,682 lines and the CLI entry had 81.
They are separate from the source count. Reproduce current counts from
`tersus/` with `wc -l src/*.hs test/*.hs app/Main.hs`.

## Implemented replacements

### Linking

`lib/mir/link/` implements unit deduplication, declaration and extern merging,
environment completion and reachability pruning over the shared full-MIR3
codec. The Haskell wrapper retains transport through the pinned emitter seed,
the pure empty-unit refusal and the existing deferred copies stage. Complete
specifications and proof metadata remain available for validation; native
pruning processes each stable function/type edge source once. `TestLink`
checks frozen canonical MIR3 fingerprints and exact refusals, and verifies
metadata preservation on compiler inputs.

- **LLVM emission:** `lib/mir/emit/` is the production emitter.
  `LlvmEmit.hs` is deleted. *(Historically bootstrapped via `bootstrap/emitter.sha256`; now part of unified `bootstrap/tersus.sha256`, see status banner above.)*
- **Validation and proof encoding:** the `lib/validation/` package is the only
  validator, and `lib/mir/encode/` (dispatched from `lib/mir/emit/emit.tersus`
  via `pass validation-encode` / `pass validation-mono-encode`, with on-demand
  refusal notes via `pass validation-note` / `pass validation-mono-note`) is
  the sole validation encoder. `ValidatorNative` prepares the logical or
  physical MIR3 view, invokes the native emitter passes over pooled workers,
  and builds and runs the compiled validator; an unmodelled program is refused,
  not sent to a Haskell fallback. The old proof engine, validator,
  `SelfHostedProof`, and the ~4,100-line Haskell MIR encoder in
  `SelfHostedMir.hs` are deleted; `SelfHostedMir.hs` retains only the shared
  MIR view helpers, `deserializeWireFunction`, and the interpreted validator
  bridge (`validateMirSubset` / `validateByTersus`) backed by `lib/mir/encode/`.
- **Builtin contracts:** `lib/stdlib.tersus` supplies them through
  `StdLibDefs`. `StdLib.hs` still contains 207 lines of primitive signatures
  and metadata; this is not an 839-line pending contract rewrite.
- **MIR checking and ghost erasure:** `mir_verify` and `mir_erase` are
  production Tersus tools hosted by `MirHousekeeping`. `MirVerify.hs` and
  `MirGhost.hs` are deleted. The host restores metadata omitted by their
  runtime data views. The MIR executor runs only the recursive erasure of the
  List/Box library during tool construction. In production `mir::verify` and
  `mir::erase` dispatch inside the emitter executable (`pass verify` and
  `pass erase`), eliminating separate checker and eraser tool builds, while
  `pass prune-expand`, `pass mono-ownership-emit`, and `pass ownership-emit`
  fuse adjacent backend stages in one emitter process. Cold tool builds (E1,
  P1, and the unchecked validator) run concurrently; their prepared owned-MIR
  inputs are cached per compiler snapshot, entry and flags, and each
  executable's identity is the actual prepared bytes.
- **Parsing:** `lib/parser/` supplies native P1. `Parse.hs` and the
  Haskell-parser selector are deleted. P0 is the pinned native parser seed;
  the explicit interpreted selector executes the Tersus parser, not a
  different grammar. `AST_DATA.md` describes the P0/P1/P2 evidence.
- **Ownership and reference-write expansion:** `lib/mir/ownership/`
  contains both transformations, and the emitter executable dispatches their
  native requests. `MirHousekeeping` keeps the monomorphization adapter and
  `MirOwnershipData` preserves omitted metadata. The replacement is implemented;
  performance optimization and final verification are still in progress.
- **AST data:** `AstData` and `lib/ast_reader/` exchange parsed syntax
  and complete elaborated occurrence types, contracts and builtin metadata.
  Parsed data is a production boundary.
- **Elaboration and package resolution:** `lib/elaborate/` type-checks every
  program and module, resolves a package module's names and selects the
  compiler libraries it is given. `TypeCheck`, `TypeCheckCore` and
  `ModuleResolve` are deleted; production runs the pinned seed F0.

The validator keeps changing independently. PR #169 is on the survey base;
its loop-state anchors and closure reuse reduce work unrelated to a loop's
writes. PR #167 (test cleanup) and PR #168 (CI speed) landed after it; the
ownership replacement is built on `de36319b1d370cd17dcf5cca2188b2424d143268`.
Baseline counts above describe `a9e12e6`, not a current test total or
performance result.

## Validator package migration

The validator core and native driver are one ordinary package under
`lib/validation/`, with `driver.tersus` as the entry for native construction
and reference queries. Both preserve bare core type and function identities.
Reference queries call named functions without executing the driver main;
the unpruned linked program retains every helper and its proof metadata.

The core declarations share one root module:

- `model.tersus`: data declarations and their Clone/Copy implementations.
- `valint.tersus`: arbitrary-precision integer arithmetic.
- `relations.tersus`: equality/order facts, congruence closure and representatives.
- `differences.tersus`: difference constraints, constants and overflow-safe arithmetic.
- `context.tersus` and `linear.tersus`: context closure/analysis and linear entailment.
- `sequenceFacts.tersus`: finite and quantified facts about sequence reads.
- `validation.tersus`: goal entailment, proof-step checking and proof-flow queries.
- `state.tersus` and `joins.tersus`: values, boolean facts, branch joins and read/write splits.
- `evaluation.tersus`: concrete evaluation and builtin dispatch.
- `floatFacts.tersus`: floating-point classification, comparisons and arithmetic preconditions.
- `execution.tersus`: execution steps.
- `saturation.tersus`: quantified instances, frames and bounded proof search.
- `loopInference.tersus` and `flow.tersus`: loop candidates and execution-flow validation.

Every file imports the providers it uses explicitly. `driver.tersus` is still
the sole executable entry and imports the moved types and helper functions
from their actual owners. `JoinedFact`, its implementations, private bounded
`commonFacts` and its regular wrapper stay together in `joins.tersus`. Data
and Clone/Copy declarations retain their original relative order in
`model.tersus`: a derived clone needs its field types' clone implementations
already available when it is checked. No file-name ordering dependency or
compiler change is introduced. The package remains one build unit: the cycles between reasoning and execution
helpers do not become cross-module dependencies. Declarations, function
bodies, contracts and the driver wire protocol are unchanged; generated
source-coordinate names and declaration-placement metadata reflect the new
files. The fixed full-metadata regression is updated only after comparing
those differences with the landed baseline.

The entry module cannot be imported by a reachable dependency without a
cycle, so it uses the existing compiler-owned home interface. Private bounded
helpers stay inside that entry unit; bounded exports from ordinary imported
modules remain unsupported. Top-level functions after a main return are
lowered once at their declaration position, rather than consuming their
expression types once while skipping and again while lowering. Linked ghost
environments are completed with the existing `Compile.completeSpecEnvs`
contract, including private instantiated library functions. Existing local
bindings win over global function names; completing twice changes nothing.

Preparation uses the package's path/content manifest and the existing native
input, producer, runtime, flags and target keys. The checked validator still
requires uncached proofs of the full linked core/driver source and physical
native List/Box storage. No algorithm, wire format or bootstrap trust gate
changes with the move.

## Ownership replacement

`insertOwnership` and `expandRefWrites` now run in Tersus through the shared
MIR reader/writer and the emitter executable. The operand-role helpers move
checking needs are in `MirMoves`. The old Haskell transformation, kept for a
while as a frozen test oracle, is deleted with the comparisons against it.

The native order is a correctness constraint:

```
validate -> eraseGhosts -> expandRefWrites -> lowerLists
         -> monomorphize -> ownership -> verifyProgram -> emitter
```

The host's `insertOwnership` invokes native monomorphization before native
ownership through the selected emitter. The reference-write entry point runs
earlier. Reference-write expansion
rebuilds logical fields and sequences before list operations become helper
calls, while generic function bodies still contain symbolic types and sizes.
Assignments through reference-typed roots remain reference writes for the
emitter and retained Haskell adapters.

The data contract must follow those phases:

- Before list lowering, preserve symbolic `Type`/`Size` values, type arguments,
  function parameter metadata and declarations. The shared codec retains
  `TNamed`'s original base and argument tokens; do not replace them with a
  rendered-name-only representation.
- Ownership runs on the monomorphized program and needs `borrowed`,
  `mutBorrowed`, `from`, source local names, all type declarations and the
  concrete Drop/Clone functions. Removing an apparently uncalled implementation
  can change ownership or the code emitted for a clone/drop.
- `MirData` v1 is a runtime view, not a lossless replacement for `Program`:
  it omits `progGenerics`, `progInvariants`, function specifications and ghosts.
  A host adapter must keep untouched metadata on the original program and
  restore any ghost identities across statement expansion/block splitting.
  Do not use `forNative` as the new pipeline result. Only the existing
  normalization/erasure stages may discard metadata according to their contract.
- `monomorphize` has a no-generic fast path that returns the original program,
  including its proof metadata. Do not assume every ownership input has empty
  specifications merely because it crossed that call.

Bootstrap for this replacement combines ownership with the emitter executable.
The pinned stage-0 emitter seed runs `pass expand` and `pass ownership` on the
sources the host builds for itself (the emitter, checker, eraser, parser and
validator), so their prepared inputs need no stage 1 and are made concurrently;
stage 1 emits the tools and owns and emits user programs. The bootstrap
fixpoint makes stage 0 and stage 1 own the emitter alike. Ownership has no
interpreted cold path or Haskell fallback. `dev/emitter-seed` has `advance`
and `emit`; `emit` checks independent stage-0/stage-1 ownership and emission.
Publishing a PR requires a production-emitted seed that reproduces itself, its
release asset and pin, and the full test evidence below.

Gate: the independent heap model against the executor and native/reference
parity for the corpus and the reference-write fixtures; interpreted/native
parity of the ownership tool on MIR fixtures; metadata and malformed-input
checks; the complete suite and host validation; and independent
stage-0/stage-1 ownership and emitter/parser bootstrap fixpoints. Cold bootstrap
must also stay within the agreed performance budget against the same-host base.

## Next work, in priority order

### 1. Native monomorphization

`lib/mir/mono/` implements native specialization over the complete MIR3 codec
in `lib/mir/full/`. Linking and pruning use `lib/mir/link/`. The emitter accepts
`pass mono`; the host adapter is `MirHousekeeping.monomorphizeWith`.
The matching published seed runs this pass during cold bootstrap. The native
Haskell binding and finisher are removed; the separate validation pass
preserves the proofs.

The pass substitutes types and sizes, builds reachable instances and preserves
implicit Drop instantiation. Canonical declaration and selector keys are
separate from ordinary function-argument rendering, and final-name collisions
retain the Haskell structural-key precedence. The no-generic path preserves
all proof metadata; otherwise only function specifications and ghosts are
removed before completing erased declarations.

`TestMirMono` checks canonical raw output, raw and actual pre-native-stage
corpus inputs, metadata, refusals and mutation controls. The current
`testHostValidation:emitter` group validates its functions.
Validation runs `lib/mir/validationmono/` and `lib/mir/encode/` together via
`pass validation-mono-encode` / `pass validation-mono-note` (or
`pass validation-encode` / `pass validation-note` when no generic functions
exist) on the same producer as the compiled validator. The former Haskell
encoder in `SelfHostedMir.hs` is retired; `SelfHostedMir.hs` now deserializes
native encoder output for interpreted validation tests, while
`MirMono.monomorphizeForValidation` remains for standalone validation-mono
parity checks. `MirCopies` still runs before specialization at link time.

### 2. Elaboration and the package frontend

Move `TypeCheck`/`TypeCheckCore` over the elaborated AST bridge, including
interfaces, builtin typing, trait resolution and diagnostics. The parser is done;
this is not a second parser rewrite. Keep occurrence typing and declaration
ordering explicit (`AST_DATA.md`).

Package loading and linking are also compiler work, not incidental CLI glue.
The host captures the filesystem snapshot and caches compiled libraries. The
frontend resolves the graph, elaborates the units, and returns the library
units to link in order, with the first contributor for each unit's declaration
exclusions. The host finishes the returned MIR and applies those exclusions to
the cached library units; native Link merges the ordered units and the existing
copy and validation passes remain in place.

The loader's default `SourceProvider` reads the host's wire snapshot. The
`native-snapshot-test` development executable substitutes a filesystem provider
in a separately built overlay; it does not change production discovery or
worker request framing. The overlay validates the complete linked tool before
erasure and audits the freestanding executable before use.

```sh
stack run native-snapshot-test
stack run native-snapshot-test -- --overlay-build /path/to/tersus-exe +RTS -N8 -c -RTS
```

The development provider reads source bodies on demand during one loader pass.
It supports explicit normalized absolute physical roots, up to eight external
`--package-root` mappings, 65 listed directories (including package roots), and
128 demanded bodies on a trusted, stable filesystem. Package markers must set
`noPrelude = true;` and declare no protocol bindings. Nested-directory metadata
preserves the ordinary refusal of deeper imports; it does not create nested
modules. The probe refuses nested markers, unresolved directory entries, and
invalid source or path encodings instead of silently dropping inputs. It does
not resolve package-root symlink aliases or publish production cache entries.
The build check compares package replies, LLVM and audited execution with the
ordinary host route; a false imported contract must produce no executable.

#### Feasibility spike: findings

`dev/frontend-spike/` holds the feasibility spike for this item. It is not
part of the compiler and is replaced by the real elaborator package when that
lands. `elaborate/` is an elaborator written in Tersus (1,152 lines in five
files, 73 functions) for a slice of the language: Int, Bool, functions,
structs without parameters, `if`, `while`, blocks, calls, contracts and
`forall`, with single-file semantics (a struct is declared before its use;
package modules predeclare theirs, which the slice does not model). It reads
a program's `tersus-ast 1 parsed` data and writes the `tersus-ast 1
elaborated` data `TypeCheck.elaborateWith` would, or refuses. Anything
outside the slice, including a builtin used by name and a function named like
one, is refused as "not modelled". The `frontend-spike` executable builds it,
validates it, and compares it with the Haskell elaborator. Measured on master
`3cc441a`, on one shared 96-CPU devserver:

- **Agreement.** On every program measured, the two agree. 40 accepted
  programs give byte-identical data, which `readElaborated` and
  `MirLower.lowerModuleWith` accept: 8 from `examples/`, 26 from
  `examples/rejected/` (refused later, by the validator) and 6 from
  `dev/frontend-spike/corpus/`. So do 4 generated programs of 10 to 800
  functions (`synth.py`). 21 programs are refused by both with the same
  message: 20 in the corpus and `rejected/struct_field_type.tersus`. The other
  94 example programs are outside the slice (lists, strings, enums, traits,
  generics, builtins), and `rejected/for_assigns_counter.tersus` does not parse.
- **The data contract.** For the slice, elaboration changes nothing in the
  statement tree except `shrinks e` (to `Counting` or `Parts`, a record of the
  same shape). The elaborated data is the parsed records unchanged, then the
  occurrence types, last first, then the root. Elaboration that inserts
  calls (unsizing, clones, trait methods) changes the tree, so the real
  elaborator has to write a fresh arena in the writer's order.
- **Native time.** Medians of 7 runs, against the Haskell elaborator built
  with `-O1` elaborating and writing the data in-process. "Through the host"
  pipes the request in and reads the reply back as a Haskell `String`, as a
  host adapter would; "alone" reads the request from a file and discards the
  reply.

  | Program | Haskell | Tersus through the host | Tersus alone |
  |---|---|---|---|
  | 40 small programs, in total | 25-26 ms | 46 ms | 34 ms |
  | 10 functions | 22 ms | 9-10 ms | 7 ms |
  | 50 functions | 124-128 ms | 49-56 ms | 32-33 ms |
  | 200 functions | 618-634 ms | 195-230 ms | 130 ms |
  | 800 functions | 2.64 s | 0.81-0.82 s | 0.55-0.57 s |

  For a small program, starting the process (0.85 ms with empty input) is
  nearly all of the cost, so one run is about 1.8 times Haskell's; one
  elaborator process per package rather than per module spreads that cost.
  From 50 functions up the spike takes 0.3 to 0.45 of Haskell's time through
  the host and 0.2 to 0.26 alone; reading the reply back as a `String` is most
  of the difference.
- **Proof cost.** The production validator proves the spike with no
  `assume`, axiom or fuel-bounded recursion: 30 s with no verdicts in the
  cache (`validate --cold`), for 198 functions including the library code the
  spike instantiates (`HashMap<String, Int>`, `HashMap<Int, Int>`, lists of
  structs). The validator checks one function at a time. 35 of the 73
  functions are declared `~`, like the AST writer and the ownership passes:
  they walk the tree recursively. For comparison, on the same host
  `tersus-exe check lib/mir/mir_verify/mir_verify.tersus` (1,827 lines) was
  still validating after an hour, and the AST reader's 535-line `nodeAt` alone
  is known to take over two hours. The cost follows the size and branching of
  a function more than the length of the program: the spike keeps every
  function small, threads one state struct by value
  (`St { ty: t, ..st }`) instead of `&mut` fields, and guards every index.
  A full elaborator written the same way should stay within the budget, but
  one large dispatch function could cost hours, as `nodeAt` shows.
- **Seed shape.** The spike's LLVM IR, emitted twice, is byte-identical
  (2.4 MB, SHA-256 `096baa55...`), and an executable built from that IR alone
  gives the same results. The F0/F1 self-elaboration fixpoint had to wait
  until the elaborator covered its own source; it holds now ("The frontend
  seed" below).

So elaboration in Tersus is feasible on all four counts: identical data, less
time than Haskell once a process is started, a proof without assumptions in
seconds, and seed IR that is emitted reproducibly. Things found on the way:
a list literal holds only constants, so a list of strings is built with
`push`; `rewrite` is a keyword; and when a package file fails to parse,
`Modules.parseModuleFiles` reports the error the file gives without its
package's declarations ("a string literal needs the library String"), which
can hide the real error.

Reproduced from `tersus/` at the spike's commit (the flip removed `dev/frontend-spike`):

```sh
stack run frontend-spike -- build /tmp/elaborate
stack run frontend-spike -- compare --runs 7 /tmp/elaborate examples/*.tersus examples/rejected/*.tersus dev/frontend-spike/corpus/*.tersus
python3 dev/frontend-spike/synth.py /tmp/synth
stack run frontend-spike -- compare --runs 7 /tmp/elaborate /tmp/synth/*.tersus
stack run frontend-spike -- validate --cold
```

#### Data contracts and the differential harness

Built: what an elaborator written in Tersus needs from the host and gives back
is data (`AST_DATA.md`). Module interfaces and AST payloads use `tersus-ast 2`
(read in Tersus by `data::reader`), the builtins the checker knows live in
`lib/elaborate/builtintable.tersus`, and elaboration uses `tersus-elaborate 2`
requests answered by `tersus-elaborated 1` responses (the legacy v1 wire formats
were retired after Haskell retirement). Until the flip the compiler elaborated every program and
module through that request in process, with the Haskell `respond`, and
`test/Differential.hs` recorded the requests it made over the corpus and
compared another elaborator's responses with `respond`'s: agreement, a refusal
in other words, disagreement, not modelled (`testDifferential`; the
`frontend-diff` tool for an executable). A test holds the lowering to taking exactly the expression types the
elaboration gives (one more or one fewer is refused), and a test that expects a refusal in the checker's words
no longer passes when the validator refuses instead (`TestHarness`).

The checker accepts two top-level functions of one name and a function named
like a builtin (duplicate definitions were left to the validator,
`e35b571`); the validator written in Tersus refuses both as something it does
not model yet ("two functions with one name", "a function named like a
builtin"), and the tests say so. An elaborator written in Tersus has to accept
them too, or the differential reports a disagreement, until they become the
checker's errors.

#### Elaborator core

Built: `lib/elaborate/` is the elaborator written in Tersus, a port of
`TypeCheck`/`TypeCheckCore` function by function, so that it numbers fresh
type variables and words refusals as the Haskell checker does. It reads a
`tersus-elaborate 1` request (which carries the builtin table, so the
elaborator types builtins from data) and writes the `tersus-elaborated 1`
response. Types live in an arena of the checker's state; the output is the
request's parsed arena with the new records appended, renumbered into the order
`AstData` writes (`data::arena`, which the parser writes through too).

It covers the whole checker: types and their instances, finiteness,
unification and coercion, statements, functions and gathered signatures,
generic calls, termination, contracts and proof terms, the builtins of
addresses and permissions, references (places, borrows, `writes(...)`
footprints, `from` origins and aliases), `clone` (of a value of a type
parameter only under a `Clone` or `Copy` bound) and the Copy and Clone
markers, traits and impls (method resolution, `Type::f`, `Trait::f(x)`, `Eq`
behind `=`, Deref look-through and the functions that check an impl against
its trait), functions with bounds (each checked once against its bounds alone where it is
defined and given back with its type parameters, a call checked against the
signature and bounds alone and naming the copy it needs, with the sizes its bounds
name in the copy's name; the copies are made from MIR, MIR.md "The copy step"), and the modules of
packages and of the compiler libraries: a module predeclares its own types,
a library module sees a generic constructor's owner as a type, and the
elaborator gives back the interface the module exposes
(as the Haskell `Interface.extractInterface` and `extractLibInterface` did). It answers
`unmodelled` only for data it cannot read and for a builtin whose type only
the program's declarations give, which no request carries. Until the flip, `testElaborate` built the
elaborator from the embedded sources (`PreludeSource.elaboratePackageFiles`)
and ran the differential over every single-file corpus program and every
`testTypeCheck` source (with the clone, equality and list libraries in front
of it), the example package, the compiler libraries and four small packages
that try the edges of predeclaration and interfaces: every request agreed,
interfaces included, and `frontend-diff compare` covered the compiler's own
packages. `testElaborateMutant`, run only when named, checks that a mutant whose
unification lets Int and Bool stand for each other is caught. The
differential runs the elaborator with the largest stack the system allows,
as the validator is run: it recurses over the nesting of expressions.

The elaborator is validated (`testHostValidation:elaborator`, which CI runs
for every change) by the unmodified validator, with no `assume`, axiom or
fuel: all 2,337 functions of its program, with the grammar and the libraries
it links, validate (`tersus-exe check lib/elaborate/elaborate.tersus`, which
checks one function at a time and stops at the first it refuses). The test
checks every function, several at once, and reports each one refused; with no
verdicts cached, the seven host programs take about 20 minutes on a
four-CPU CI runner,
and CI keeps the verdicts, so a change proves again only the functions whose
data it changed. The
elaborator's own functions are `~`: they walk the program recursively, as
the AST writer and the ownership passes do, and a function that terminates
cannot call one that may not. What the validator needs, the code gives
locally: a list is read through `nth`, `firstText` and the like, which answer
-1 or nothing where the data has no such element; a record is cast only after
its variant is checked; and a search loop carries `i <= size` for the slice
that follows it. The validator's cost follows the size and branching of a
function, so the dispatchers are split: `data::reader` reads a record with
the reader of a group of at most five tags (found by its tag's number in a
table made once per block), `data::arena` renumbers through groups of node
kinds, and the elaborator's large functions (`checkStatement`,
`extractInterface`, `checkImpl`, `templateCall` and others) are made of
smaller ones.

Open: `emit` and `emitName` (`out.tersus`) have no contracts, so a caller
knows nothing of `st.nodes` after either. `throughTrait` (`expr.tersus`) therefore checks
`head` against the arena again after `emitName`; a postcondition such as
`size(return.nodes) >= size(st.nodes)` would let that check go.

Cost: the compiler elaborating and lowering a unit with the elaborator
written in Tersus (`frontend-diff pipeline`, one CPU, best of three) took
1.15 times as long as it does on master with the Haskell elaborator, over the
six compiler packages together (119.5 s against 103.7 s; 1.03 to 1.33 times
for each), and 0.05 to 0.37 s longer for a small program, whose whole build
(`tersus-exe build`, validation and native code included) takes 3.6 to 108 s. The elaborator's state is one struct, and what the compiler does
with it decides most of the cost:
- A state built as `St { f: e, ..st }`, where `e` reads `st`, copies every
  other field of the state before `e` runs; such an `e` is computed into a
  local first.
- A method called on a field of the state, `st.ctors.lookup(k, noCtor())`,
  copies the field (the whole map) when an argument needs a call to compute;
  the elaborator calls `HashMap::lookup(&st.ctors, k, noCtor())` instead.
- `zonk` of a type that is already resolved, and `withTy` of the type the
  state already has, leave the state as it is.

A request carries an interface for the module and again in the defining
context of every module that depends on it; the host writes each interface
once, and the elaborator parses a block whose records it has already read
once (it keeps the blocks it has read by their text). Since copies are made
from MIR, it takes from a defining context only what it declares under canonical
names (types, traits and impls), which the signature and bounds of an imported
function with bounds may name.

`holdsGhost` and `holdsRef` keep what they found for a named type until a
type, a linear type or a drop is declared. On the host's side, the request
and the response are put together and read as lines rather than as one text
split again, the writer reads back only the type and size records it wrote,
and numbers are read digit by digit rather than with `reads` (which also took
forms such as `0x1F` and `(5)` that no writer of the data writes).

#### The frontend seed *(historical; superseded by unified `bootstrap/tersus.sha256`)*

Built: the elaborator written in Tersus originally bootstrapped from its own
pinned seed, as the emitter and the parser did (`bootstrap/frontend.sha256`, the
`frontend.ll` asset of release `bootstrap-d4fde7289e78`, later unified into
`tersus.ll` / `bootstrap/tersus.sha256` in PR #384).
F1 is the elaborator as it is now, its modules and the compiler libraries
elaborated by F0 and the rest of the build done by the host as for its other
programs (`ElaboratorNative.frontendStage`); F2 is the same elaborated by F1.
A stage is kept in the cache under the program its executable is made of, with
the IR it was built from, so the fixpoint is F2 being F1. A stage whose IR is
the seed's (the seed's header comments aside) is the seed: it takes F0's
executable instead of building its own with clang, and the stage after it is F1,
as F0's elaboration is what it would give.

`testFrontendBootstrap` checks that the pin records the elaborator's sources as
they are, that F1 (and F2, when it is another executable) answers every request
of the elaborator's own build and of the compiler libraries as F0 does, that F2
is F1, that the host's programs (the emitter, the MIR checker and eraser, the
parser, the AST reader and the validator) elaborated by F1 are the ones F0
gives (when F1 is built from the seed's own IR, F1 is F0 and there is nothing to
compare), that a missing or corrupt seed is refused and an elaborator that fails
refuses the module, and that the seed and the stages are kept. CI runs it on a
runner of its own. `stack run frontend-seed -- emit` makes the same fixpoint
check and writes F1's IR.

#### The flip

Built: the compiler type-checks with the elaborator written in Tersus, and
`TypeCheck`, `TypeCheckCore` and the checker half of `Interface` are gone. The
data the rest of the compiler reads (templates, import environments) is in
`Elaboration`. Building F1 takes several minutes (owning its MIR is most of
it), longer than master's whole cold bootstrap, so the compiler runs F0 while
the pin's second word, a fingerprint of what the seed was made from (the
`lib/elaborate` and `lib/data` files, the builtin table and the protocol
headers), matches the sources (`ElaboratorTool.sourceElaborator`), and builds
F1 only when it does not; `testFrontendBootstrap` fails on a mismatch, so a
change to the elaborator comes with a new seed. The compiler's own code (its
tools, the compiler libraries, the List and Box helper units and the stages)
is always elaborated by F0 (`bootstrapElaborator`), as P0 reads the compiler's
own sources. A failure of the elaborator executable refuses the module. Before
the switch, the elaborator was brought up to the Haskell checker on imported
templates (since replaced by copies made from MIR: an imported function with
bounds is checked against its signature and bounds alone). The differential agreed on every
request of the corpus, the examples and the probes, and the `testPhase2Packages`
packages (168, 180 and 90 requests) on its last run.

Cost, against master on the same host: the full suite takes 1.15 times as long
(1,053 s against 917 s of wall time on seven shards; 1.11 times the summed group
time), most of it in the package tests, whose compiles now start an elaborator
process for each module. From an empty cache, `tersus-exe run
examples/basics.tersus` takes 1.10 times as long (257 s against 235 s, the mean
of three alternating pairs on eight pinned CPUs, 1.06 to 1.12 times each): F0's
build is the largest of the three seeds, so the first parse builds it beside the
parser and emitter seeds, before the parse runs.

#### Package resolution

Built: the elaborator resolves a package module's names and selects the compiler
libraries a program or module is given, and `ModuleResolve`,
`Modules.canonicalizeDeclarations`, `PackageCompile.prepareModule`,
`orphanCheck` and `moduleLibSelection`, `LibPackage.libSelectionFor` and
`Interface.withoutDeclaredNames` are gone. The compiler sends each module as it
was read, with every file of its package (each file's identity, what it
declares and its resolved imports, `Modules.fileDeclarations`) and every
compiler library with what it imports (`AST_DATA.md`, "Elaboration requests").
The elaborator names each file's declarations canonically, rewrites its
references through the spellings its imports give (`lib/elaborate/resolve.tersus`,
`rewrite.tersus`), orders the statements, refuses reserved helper names and
orphan impls, inserts the fixed listed prelude imports from the ordinary
installed `std` package when `noPrelude` is `false` (`load.tersus`), and
elaborates every package, standalone file, and stdin unit through one unified
`load package` path; it answers `unresolved` with the whole message where
Haskell refused. Privileged library selection (`librariesFor`, `viewOf`/`Hide`,
`LibParsed`, `LoadLibraries`, `LoadProgram`) is deleted.
links their units (`LibPackage.libSelection`, without the module's own type
names); the elaborator lowers the module with their interfaces, leaving out what
it declares itself. A single file's parse still selected the declarations it was
parsed with in Haskell (`SourceParse`) until parsing moved in process ("Loading and
parsing in process", below); the compiler refuses, as an internal error, a response that selects other libraries.
A module that impls Drop without the prelude still sees the prelude's Drop trait,
but the defining contexts its dependents get no longer carry that view.

Before the switch, a differential compared the two for every module of the
corpus (the examples, the example package, the compiler's packages and the
elaborator's own) and, with a hook in the compiler, every package and program
the full suite compiles. All 164 requests of the corpus (129 programs and the 35
modules of 8 packages) agreed, and so did the suite's 1,764 programs and 498
package compiles; the hook's only other record was the elaborator's own package
sent to the old seed, which cannot read the new sections. All 1,392 functions of `lib/elaborate` validate.

The pinned seed cannot read the new sections, and the compiler sends them to it
for its own packages, so the seed that comes with this change was made in two
steps: `frontend-seed emit` by the compiler before the switch (Haskell
resolution, the elaborator able to read the new sections) gave an intermediate
seed, and `emit` from that seed with these sources gave the pinned one, which
`emit` reproduces byte for byte.

Cost, measured before rebasing onto 63275c1, against master 8c9e324 on the same host, with a seed made from these sources:
the full suite takes 1.13 times as long (1,110 s against 985 s of wall time on
seven shards; 1.07 times the summed group time, 12,255 s against 11,491 s).
From an empty cache, `tersus-exe run examples/basics.tersus` takes as long
(271 s against 269 s, the mean of three alternating pairs on eight pinned CPUs,
0.94 to 1.06 times each).

#### Loading and parsing in process

Built: the elaborator written in Tersus loads programs and packages and parses
them in its own process, and the Haskell loader (`Modules`' graph walk, import
seeding and retry rounds), `LibParsed` and `SourceParse` are gone. The parser is
a declarations library, `lib/parser/syntax/syntax.tersus` (module
`parser::syntax`; an imported module may not run statements, so the grammar
moved below the driver), and `lib/parser/parser.tersus` a driver that runs its
request loop: P0 and P1 keep the file protocol and their fixpoint, and the
elaborator imports the library. The host captures a snapshot of what a load
reads (the directories it lists and the files it reads, as before) and sends it
in a `load` section, one request per program or package (`AST_DATA.md`,
"Loading"): one process then parses each file once and elaborates the modules in
the order it loaded them, where a request per module would parse the package
again for each, and the compiler libraries' sources travel with it so that the
elaborator parses them for the declarations files are read with. The loader
(`lib/elaborate/load.tersus`) is a port of the Haskell one, refusals word for
word; `units.tersus` answers each kind of load, and the package answer names the
interfaces each module is lowered with.

What stayed in Haskell, and why: `Modules` captures the snapshot (directory
listing and file reading are the host's) and reads its import prefixes with P0
to follow them. `std::sys::directory` is the Linux x86-64 enumeration
primitive, not a snapshot builder. The caller closes the fd from
`openDirectory`; batch and entry reads borrow it and use caller-owned buffers.
`readDirectoryBatch` returns zero at EOF, including when the open directory
was removed. `readDirectoryEntry` skips `.` and `..`, copies the raw name
with its NUL, and returns the name length (zero at batch end). A short buffer
returns `directoryBufferTooSmall()` without consuming the entry. Entry
classification uses stat relative to the fd, following symlinks and ignoring
`d_type`; failed stat is neither a file nor a directory. Use separate batch,
name, and stat buffers (`directoryStatBytes()` for stat scratch).

`PackageData` holds the graph types the compiler and the tests
read; `PackageCompile` sends the request, assembles the modules the answer
gives and finishes the units it lowered them to; `LibPackage` keeps the compiled
libraries, selection and catalog, filled from the `libraries` answer, because
`Link` links in Haskell; `TersusParser`, `ParserSeed` and `FileParserProtocol` run
P1 and F0's `parse` mode for the parser's own tests, snapshot import prefixes,
and `StdLibDefs` (there is no separate `parser.ll` seed or `dev/parser-seed`).
The module request's `package` section is gone on both sides. The CLI
compiles a package from one `package` load of its snapshot.

The parser's Unicode classifier (`lib/data/unicode/unicode.tersus`) is checked
in, pinned to Unicode 15.0 (`dev/parser-unicode/generate.py` refuses another
version), and the frontend fingerprint covers it: it was generated from the
tables of the GHC that built the compiler, so F0, now the parser of every
program, would have carried the classifier of whichever GHC made it.

Before the switch, a hook in the compiler (an environment variable, removed at
the switch) put every load the Haskell loader made to the Tersus loader and
compared graphs, package compiles, programs and the compiler libraries.
Over the corpus all 223 loads agreed: the compiler libraries, 206 programs (the
examples and the rejected examples, and those again without the prelude) and
the graph and package compile of 8 packages (`examples/modules` and the
compiler's parser, AST reader, emitter, MIR checker, eraser, validator and
elaborator). Under `testModules` and `testLibModules` 300 of 314 loads agreed;
the other 14 are the fixtures whose injected parser answers text that is not
Tersus (`@supplied-ast@` and the like) or refuses with a sentinel, which the
switch replaced with fixtures of real sources. All 2,316 functions of the
elaborator, the parser's grammar included, validate.

The production parser's bootstrap used to build the emitter and the checked
validator side by side; the source frontend now does that once per process
before its first load, since checking and validating what it loads need them,
and checks P0 first, which reads the builtin table every request carries.

Cost, against the branch base 1a9b4cce5 built on the same host, with the seed
made from these sources: the full suite takes 1.11 times as long (1,348 s
against 1,209 s of wall time on seven shards, the base's run beside it; the
base's three runs took 1,171 s to 1,248 s), and 1.10 times the summed group
time (14,563 s against a mean of 13,265 s); the longest shard is
`testFrontendBootstrap`, whose stage 1 now holds the parser too. From an empty
cache, `tersus-exe run examples/basics.tersus` takes 0.89 times as long (244 s
against 276 s, the mean of three alternating pairs on eight pinned CPUs, 0.87
to 0.91 times each): the seed is larger, but the compiler's own packages are
loaded and parsed in the elaborator's process, without a parser process per
file.

### 3. MIR lowering in Tersus

Done. The elaborator answers every module it accepts with the module's MIR, and
`MirLower` and the `Elaborated` handoff are deleted. What runs after lowering
did not change: in Haskell, `MirData`'s reader of the unit,
`MirMoves.finishLowered` (instances completed, moves checked, positions and
stubs taken out), `MirCopies`, `Link`, `MirLists` and monomorphization; then the
validator, ownership and the emitter, which are Tersus programs the host runs. Four phases, one PR each:

1. Contract and seam (done). `MirLower.lowerRaw` gives the raw unit
   (`Mir.Lowered`), `MirMoves.finishLowered` finishes it with the code that
   used to end the lowering, and every production lowering starts at
   `Lowering.lowerAccepted`. `MirData` writes and reads the raw unit as
   `tersus-mir 3` (`MIR.md`), and `testMirLowered` round trips every unit of
   the corpus through it.
2. The lowering written in Tersus beside the Haskell one (done).
   `lib/elaborate/lower.tersus` (statements, control flow, functions and the
   program), `lowerexpr.tersus` (operands, builtins, conditions),
   `lowerplace.tersus` (places and assignments through references),
   `loweriface.tersus` (what a module is lowered against: the types, marks and
   stub functions of its interfaces), `lowerout.tersus` (the `tersus-mir 3`
   writer) and `lowerstate.tersus`/`lowerbuild.tersus` (its types and state)
   port `MirLower.lowerRaw` function by function: the lowering walks the
   elaborated program and takes its types in `MirLower`'s order. The elaborator's answer carries the unit in a `mir`
   section (`AST_DATA.md`). `testMirDifferential` compares it with the
   Haskell lowering of the same answer for every unit of the corpus (equal
   units, refusals word for word) and checks that a changed unit is caught.
   Every function of the lowering validates with the elaborator
   (`testHostValidation:elaborator`). A new seed.
3. Performance (not needed): with both lowerings running, the suite took 1.22
   times and a cold bootstrap 1.03 times as long as master's.
4. The flip (done). `Lowering.lowerAccepted` reads only the elaborator's MIR,
   and a `mir refused` answer is the lowering error in its words. `MirLower`,
   `testMirDifferential`, `Syntax.Elaborated`, `AstData`'s elaborated writer
   and reader and the response's `data` block are deleted; the unit's
   `declared`, `nested` and `assumes` replace the walks of the statements in
   `Compile` and `PackageCompile`, and nothing the host lowers is given
   interfaces any more. The lowering checks the arenas it reads (the elaborated
   program, each interface and the builtin table, each on its own) as the
   reader of AST data would: references to earlier records of the kinds their
   fields hold, the roots, and the entry kinds and order of interface maps and
   sets, since no other reader sees them. The elaborated root stays in `data::ast`: the
   elaborator's lowering reads it.

### Deferred or coordinated work

Draft [PR #157](https://github.com/weirdev/tersus/pull/157) is deferred.
Move/linearity/spawn checking (`lib/mir/moves/`, `pass moves` /
`pass finish-lowered` / `pass check-spawns`) runs solely in Tersus through the
pinned emitter seed; the former Haskell implementations in `MirMoves.hs` and
`MirLists.hs` and the standalone `dev/mir-moves/` and `dev/mir-lists/` probes
are deleted, and in Phase 6b `lib/mir/lists/` (`pass lower-lists`) itself was
deleted entirely once `List<T, A>` and `Box<T, A>` became ordinary `Type::TNamed`
structs lowered directly via `@lang(...)` / `@model(...)` attributes.

Proof encoding and on-demand refusal notes now run solely in Tersus
(`lib/mir/encode/`, dispatched from `lib/mir/emit/emit.tersus` via
`pass validation-encode`, `pass validation-mono-encode`, `pass validation-note`,
and `pass validation-mono-note`); the former Haskell encoder in
`SelfHostedMir.hs` is deleted, leaving only the thin view/deserializer bridge
for `ValidatorNative` and interpreted validator tests. Retire
`MirEval` rather than port it: it is the reference executor and cold-bootstrap
runner until native replacements can build themselves without it.

## Final host and test replacement

`dev/seed-verify.tersus` is a standalone Linux x86-64 bootstrap verifier built
with the existing compiler:

```sh
stack run tersus-exe -- --no-prelude --freestanding-checked build dev/seed-verify.tersus -o /tmp/tersus-seed-verify
/tmp/tersus-seed-verify "$(awk 'NR == 1 { print $1 }' bootstrap/runtime.sha256)" /path/to/runtime.ll
bash dev/install-seeds.sh /tmp/tersus-seed-verify
```

The verifier streams the file through `std::sys::sha256`, needs no hash utility,
and returns 0 for a match, 1 for a mismatch, or 2 for invalid arguments or an
unreadable file. The [development handoff](dev/seed-handoff.md) additionally
returns the exact verified bytes for private LLVM staging (`--snapshot`) or
links a verified seed directly (`--link-seed`); the production bootstrap does
not use it. `dev/install-seeds.sh` takes an already trusted verifier, checks
staged downloads against the checkout's pins, and installs them in
`bootstrap/`. To point the compiler at verified local seeds from another project, set the two
seed environment variables to absolute paths (the earlier separate `emitter.ll`
and `frontend.ll` / `TERSUS_FRONTEND_SEED_FILE` layout was retired when the
toolchain unified into `tersus.ll`):

```sh
seeds=/absolute/path/to/tersus/bootstrap
export TERSUS_RUNTIME_SEED_FILE="$seeds/runtime.ll"
export TERSUS_SEED_FILE="$seeds/tersus.ll"
```

The current host bootstrap passes the bytes it checked to LLVM without
reopening the selected seed path. It still uses host hash tools and can fetch
missing seeds during the transition.

[`dev/stack-exec`](dev/stack-exec/README.md) probes a freestanding launcher
that raises its soft stack limit and replaces itself with a prepared executable.
It preserves the original argument and environment bytes without spawning a
shell. A checked launcher has matched the two production transports in
isolated replay, including cancellation and child reaping. The production
elaborator and validator still use the shell wrapper: neither can acquire a
verified launcher artifact before the current checked bootstrap needs it.

[`dev/stage-run`](dev/stage-run/README.md) probes a freestanding Linux x86-64
driver that orchestrates the post-`finishLowered` native pipeline (linking
finished MIR3 units through `E0` `pass link`, structural verification,
proof-batch encoding, certified validation optionally wrapped by `stack-exec`,
ghost erasure, `E1` emission, in-Tersus SHA-256 hashing, and `seed-verify --link-seed`)
without GHC, Python, or `/bin/sh`.

[`dev/component-rebuild`](dev/component-rebuild/README.md) starts at live
source capture and runs through checked MIR, proof validation, LLVM emission,
and a private ELF link. It uses separately prepared, audited tools and a
trusted validator. It does not replace the production driver or rebuild the
compiler from pinned seeds alone.

A Tersus entry point must load files and packages, run the compiler stages,
invoke clang and manage bootstrap/cache failures. The default Linux x86-64
runtime is already freestanding; the native driver must also eliminate the
host's shell wrappers, hash tools, and automatic seed downloads.

Port test groups alongside their replacements. Until the host is replaced,
keep the Haskell harness and independent native/heap-model checks. Done means:
no `.hs` files remain, the compiler builds itself from pinned seeds without GHC,
and the complete ported test suite passes. Check that state by enumerating the
repository, not by assuming a deleted module implies its callers are gone.
