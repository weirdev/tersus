# Tersus

Start with [Writing Tersus programs and proofs](WRITING_TERSUS.md), then use the [language reference](LANGUAGE.md) and [examples](examples/README.md). For a generic loop that proves termination without knowing the input length, see [finite iterators](LANGUAGE.md#finite-iterators).

Tersus is self-hosted in Tersus (`compiler/`, `lib/`). There is no Haskell
compiler, no MIR interpreter (`MirEval`), and no C runtime dependency for
freestanding programs (`REPLACING_HASKELL.md`).

## Networking

`std::net` provides blocking TCP and UDP over numeric IPv4 and IPv6 addresses
on Linux x86-64. IPv6 sockets are IPv6-only: a wildcard IPv6 listener does not
accept IPv4, and IPv4-mapped address literals can be parsed and formatted but
cannot be used to connect to an IPv4 endpoint through an IPv6 socket.
`TcpListener::bind` binds and listens. It does not set `SO_REUSEADDR`, so
rebinding a fixed port can fail while a previous connection is in `TIME_WAIT`.
`TcpStream` works with `std::io::{Read, Write}`. Call `shutdownWrite()` when you are done sending
but still expect to read a response. For UDP, `recvFrom` returns the sender,
copied length, and whether the datagram was truncated. An empty datagram is a
message, not EOF. A receive with a zero-byte limit still consumes one datagram;
it reports truncation if the datagram was nonempty. Sockets close on drop;
`close()` consumes the socket if you need to check the close result.

Socket operations return `std::io::IoError` and preserve the OS error code.
Import `socketErrorKind` with `import std::net { socketErrorKind };` and call
`socketErrorKind(error)` to distinguish socket-specific cases such as
`AddrInUse` and `ConnectionRefused` without changing generic I/O errors.

These loopback examples use kernel-assigned ports and don't need a network
service or name resolver:

```sh
./tersus run tests/integration/tcp_freestanding.tersus
./tersus run tests/integration/udp_freestanding.tersus
```

## Build and Tests

For runtime checks, temporary directories and allocation tests, see
[`std::testing`](TESTING.md) or run `./tersus run examples/testing.tersus`.

Cold-build the freestanding native `tersus` compiler from the two verified LLVM IR
seeds (`bootstrap/tersus.sha256` for `tersus.ll`, `bootstrap/runtime.sha256` for
`runtime.ll`) and `clang`. From `tersus/` on Linux x86-64, download the pinned
release assets if you don't have them yet. The build verifies both digests.

```sh
for seed in tersus runtime; do
    tag="bootstrap-$(cut -c1-12 "bootstrap/$seed.sha256")"
    gh release download "$tag" --repo weirdev/tersus -p "$seed.ll" -D bootstrap
done
sh bootstrap/build.sh ./tersus
./tersus test WRITING_TERSUS.md LANGUAGE.md PROOF_HELPER.md TESTING.md examples/README.md compiler/fixtures/README.md
```

If a pin changes, move the old seed out of `bootstrap/` before downloading its replacement.
To use existing seeds outside `bootstrap/`, export `TERSUS_SEED_FILE` and
`TERSUS_RUNTIME_SEED_FILE` with their paths instead of downloading them.

From `tersus/` on Linux x86-64, run the validator self-check, the corpus
(`tests/corpus/*.tests`), and the CI integration suites:

```sh
./tersus validate-self
./tersus test tests/corpus
python3 scripts/run_integration.py
```

Keep `TERSUS_RUNTIME_SEED_FILE` exported if `runtime.ll` is outside `bootstrap/`.
Use `--compiler PATH` to test another binary. The runner sets `TERSUS_ROOT` and
`TERSUS_BIN` for child processes and inherits `TERSUS_CACHE_DIR` if set.

See [Property tests](tests/PROPERTY.md) for seeded generators, failure replay,
shrinking, and stateful model checks with `std::property`.

[`scripts/run_integration.py`](scripts/run_integration.py) defines the CI buckets,
including the checked `property_models` suite. List the commands without a
compiler, select one or more exact names, or replay a GitHub Actions bucket:

```sh
python3 scripts/run_integration.py --list
python3 scripts/run_integration.py os_threads worker_wire
python3 scripts/run_integration.py os_threads:checked
python3 scripts/run_integration.py --bucket integration-proof-helper
```

A bare name runs all its variants in manifest order. Use `:checked` or `:fast`
for one variant. Unknown names, blank paths and repeated `--compiler` or `--bucket`
options fail before any tests run.

Every command must exit successfully. When `tersus run` prints the fixture's
return value, as it does for `property_models`, the last stdout line must also
be exactly `0`. For suites with a required marker, stdout must contain only the
marker line followed by `0` and a newline. Fixtures that call `rtEntryFinish`
signal failure through the exit status. The runner unsets `PYTHONOPTIMIZE` so
Python assertions remain active, including in scripts launched by the flat-pattern
checks.

Local runs take one bucket at a time. Each bucket warms the validator with
four workers. Heavy A, heavy B1, patterns B1 and B2, and both runtime buckets
then split into two parallel lanes of two workers each. The proof-helper bucket warms the diagnostic validator
before starting its three lanes: two single-worker Python lanes and flat-pattern
part C, which inherits four workers for setup and uses two for D3. The other
buckets run serially at the top level. A failure stops its lane; the runner
waits for the others and prints all lane logs before exiting. CI runs the
zero-Haskell check and base-relative performance lint separately.

Add new CI suites to `manifest()` and run `python3 -B scripts/test_run_integration.py`
to check coverage and runner behavior without a compiler. The F0 lower-arena
check and the handoff spawn-failure probe remain manual (see [PERFORMANCE.md](PERFORMANCE.md)
and [handoff_spawn_failure.py](tests/integration/handoff_spawn_failure.py)).

Use `./tersus test --list` to see the IDs a command would run, then `--exact` to rerun one:

```sh
./tersus test --list --filter testEvalIf tests/corpus/basics.tests
./tersus test --exact 'tests/corpus/basics.tests::testControlFlow / testEvalIf [run-eq 01]'
./tersus test --shard 1/2 --skip testControlFlow tests/corpus
python3 scripts/run_integration.py test_selection
```

See [test discovery and selection](tests/FORMAT.md#discovery-and-selection) for
how paths, filters, skips and shards interact. Negative cases now name the
[stage that must fail](tests/FORMAT.md#migrating-negative-cases). Run
`python3 scripts/run_integration.py failure_stages failure_workers` to check
how the runner distinguishes compiler refusals, runtime traps and normal exits.

The [test supervisor](tools/test/README.md) adds parallel workers, failure replay,
deadlines, timing weights and machine-readable reports. `--integration` uses the
same manifest and CI worker counts as `scripts/run_integration.py`. Use the full
ID, including `:checked` or `:fast` where applicable, with `--exact`.

```sh
./tersus test -j 4 --slowest 10 tests/corpus
./tersus test --failed tests/corpus
./tersus test --integration --filter worker_wire --format jsonl
./tersus test --integration --exact integration::os_threads:checked
./tersus test --all -j 4 --format junit > results.xml
```

Use `./tersus bootstrap --parallel --check-fixpoints` to rebuild and verify the
unified stage-1/stage-2 fixpoints (`T1 == T2`, `R1 == R2`).

Across a proof-MIR schema change, use one-stage emission rather than the
mixed-generation `--check-fixpoints` invocation. From the new source tree,
run the verified old compiler with `bootstrap --parallel --emit-seed T1.ll`
and materialize that seed after verifying its emitted digest. Run the T1
binary as the driver with its own workers to emit `T2.ll`, then materialize
and run T2 with its own workers to emit `T3.ll`. Give each driver a fresh
`--cache-dir`. Check `T2.ll` and `T3.ll` byte for byte, check the runtime IR
against the runtime pin, and run fresh `validate-self` before pinning the
new compiler. A fresh pinned build still needs the normal same-schema
fixpoint check.

### Optimized native builds

A native build can select Clang's optimization level, LTO, and CPU explicitly:

```sh
./tersus build app.tersus -o app -O3 --lto=thin --target-cpu=generic --build-info
```

The options below apply to the output program and its linked support objects. They do not change how Tersus builds its internal validator or bootstraps the compiler.

- `-O0` through `-O3` select the program optimization level. Defaults are unchanged: small programs use non-LTO `-O2`; large, splittable `-O2` programs use ThinLTO if LLD is available. The automatic path emits split bitcode at `-O0` without `optnone` and optimizes it at link time.
- `--lto=thin` requires LLD and uses the selected optimization level when compiling bitcode and running ThinLTO. It includes the verified runtime and entry shims, even for small programs. `--lto=off` disables LTO; `--lto=auto` keeps the size-based behavior.
- `--target-cpu=generic` selects baseline x86-64. Use `native` for the build host or give a Clang CPU name such as `x86-64-v3`. An explicit CPU applies to the program, runtime, and entry. With no CPU option, the driver chooses the target.
- `--build-info` prints Clang's version and resolved commands (including target triple, CPU and features), the linker's command and version, and any reason automatic ThinLTO was not used. It rebuilds the support objects so the report includes their actual toolchain. To reproduce a build on a different host, set `TERSUS_CLANG` to the absolute path of the same Clang version and use `generic` or a named CPU rather than `native`.

### Formatting source

```sh
./tersus fmt example.tersus         # print formatted source; leave the file alone
./tersus fmt --check example.tersus # exit 1 if the file needs formatting
./tersus fmt --write example.tersus # replace the file only if it changes
./tersus fmt --package myapp - < example.tersus
```

`fmt` reads one file or stdin (`-`), up to 16 MiB, without loading the
compiler toolchain. For files, the nearest enclosing `package.tersus`
identifies the package by its directory name. For stdin, pass `--package`
to group imports from that package; otherwise the input is treated as
standalone. `--check` and `--write` are mutually exclusive; `--write` needs
a regular file, not a symlink or stdin.

If the formatter cannot safely handle the input, it reports a skip on stderr
and exits 1. It prints the original bytes in the default mode and never
replaces a skipped file. `--write` stages the output next to the original
and preserves its read, write, and execute permissions when replacing it. It
rechecks the original contents just before renaming; this is a best-effort
check, not a lock against simultaneous saves.

The formatter sorts and wraps imports, lays out recognized proof clauses and
list literals, breaks long `where` and `impl` headers, compacts short `if`
expressions, splits supported same-line statements, and normalizes trailing
comment spacing. It preserves layouts outside those rules; `fmt --check` is not
a syntax or type check. Before reporting a change, it lexes its output again and
skips the file if the tokens or comments differ from the input in anything but
import order and the final comma it adds to a multiline list. A file named `package.tersus` uses the compiler's package
marker grammar and leaves marker fields and module order unchanged.

Pull request CI checks each added, modified, or renamed `.tersus` file. Run
`./tersus fmt --write path.tersus` before committing. Deleted files and embedded
source in byte-counted `.tests` fixtures are not part of the check.

### Developer tests

On Linux x86-64, with Python 3.10+ and the same absolute seed paths and Clang
as the cold build, run `python3 -B scripts/testing/differential.py ./tersus`.
Use `--suite optimizer`,
`--suite backends` or `--suite codec` to run just one comparison. The optimizer
suite runs the production request replay in `tests/integration/opt_replay.py`,
including its real-rewrite check, traps and intentional nontermination cases.
The backend suite needs a hosted C toolchain. It compares checked static and
hosted builds of deterministic programs against the same byte-exact oracle,
using a live `labs` call to select hosting and checking the ELF interpreter.
The codec suite parses those sources without imported declarations. It checks
one AST writer against a hand-written wire fixture, compares printed and buffered
bytes including the final newline, and reads the wire from both a buffer and
stdin. It rejects invalid source, bad wire and a valid AST with a changed name.
These are selected cases, not a claim that arbitrary programs are portable.
A missing toolchain, unexpected timeout, compiler refusal or mismatch fails the run.

### Execution coverage

```sh
python3 -B scripts/testing/ir_coverage.py -- test --filter 'field_mutation / basic struct field' tests/corpus/field_mutation.tests > compiler.json
python3 -B scripts/testing/ir_coverage.py --program lib/validation/driver.tersus --package-root data="$PWD/lib/data" --stdin batch.txt > validator.json
python3 -B scripts/testing/test_ir_coverage.py
```

Run from `tersus/` on Linux x86-64 with the verified cold-build inputs. The
first command measures the pinned compiler, not unbootstrapped source edits.
`check` and `llvm` after `--` each take exactly one source file. For `test`,
use existing test files or directories (default `tests/corpus`), optionally
with one `--filter TEXT` and one `--shard K/N` (1-based). The second command
measures a freestanding program emitted from current source. Source stdin (`-`)
is unsupported. `--stdin FILE` supplies runtime input only with `--program`;
pass program arguments after `--`. Use deterministic,
repeatable inputs: the tool runs the workload **twice**. Both executions must
succeed with matching stdout and stderr, ignoring only native test elapsed times.
An empty test selection fails. Leave timing and profiling diagnostics off.

The tool instruments temporary LLVM IR and links it at `-O0`. It counts distinct
entries and numbered `bbN` blocks in emitted `fn.` symbols, including compiler
unit prefixes, generic instances and library code. Threads mark a shared bitmap.
The JSON includes the IR digest, hit and total counts, and each symbol's missed
blocks. This is not source-line or branch coverage. It excludes top-level
statements in `@tersus_main`, separate binaries (such as the compiler's
validator), runtime and entry shims, helpers outside `fn.`, and code pruned
before emission. Compiler runs first check
`examples/hello.tersus` and clear the bitmap so a cold validator build doesn't
count toward the tests. This can take several minutes. Use the same IR and cache
conditions when comparing reports. Each target run has a 30-minute timeout.
`--min-block-percent N` fails below N after printing the report.
Missing measurements or build/run failures fail instead of reporting zero.
The test drives both sides of a branch and checks the threshold failure.

### Opt-in mutation tests

```sh
python3 -B scripts/testing/mutations.py                  # list only
python3 -B scripts/testing/mutations.py --run compiler   # CLI and lexer
python3 -B scripts/testing/mutations.py --run validator  # validator wire verdicts
python3 -B scripts/testing/test_mutations.py             # harness checks
```

`--run all` runs both groups serially. Use Python 3.10+ and absolute paths for
`TERSUS_CLANG` and `TERSUS_RUNTIME_SEED_FILE` if set. Each invocation uses a
private cache and builds checked programs from temporary source copies. The CLI
probe imports the argument parser without the executable entry. The lexer runs
`parser_unicode.tersus`. The validator driver receives proved, unproved and
malformed wire inputs. A mutant never replaces the compiler or the validator
that certifies builds. This tests specific modules, not a mutated bootstrap.

Each unmodified baseline and equivalent edit must pass. A fault counts as
killed only for its expected change in exit status and output, with every other
probe unchanged. The score excludes controls. Exit 0 means every fault was
killed (or list-only mode), 1 means a fault survived, and 2 means an invalid
run: source drift, broken control, build failure, timeout, crash or unexpected
output. Fix invalid runs before interpreting a score. A fresh cache and the
repeated builds take several minutes.

### Debugging proofs

Use [`tersus proof`](PROOF_HELPER.md) to see why an obligation failed or what facts
are in scope at a statement. It can retry selected goals with a larger budget
without changing what `tersus check` accepts.

### Profiling and Pass Replay

Opt-in compiler diagnostics (disabled by default with zero stderr output):

- `TERSUS_PROFILE=1`: prints top-level `[PROF]` timings plus sub-phase `[PROF:F0]` (`fe_pkg_decls`, `fe_elaborate:<mod>`, `fe_lower:<mod>`) and `[PROF:E0]` (`moves_*`, `link_*`, `emit_*`, `opt_*`, `ir_*`) timings to stderr.
- `TERSUS_ALLOC_STATS=1`: appends per-phase runtime allocation counts and bytes (`allocs=... bytes=... frees=... large=.../...`) to `[PROF:F0]` / `[PROF:E0]` lines.
- `TERSUS_PROFILE_BUILD=1`: native builds keep frame pointers. Validated `llvm` and `build` also emit DWARF line tables with function and inline-call locations where the compiler can identify the source file relative to the build directory. Some nested functions lack a recorded file origin. Default IR and executables do not include the source locations; cold bootstrap builds keep frame pointers without adding source metadata to the seeds.
- `--opt-remarks=REGEX` on `build` prints matching LLVM optimization remarks from Clang and, for ThinLTO, LLD. Combine it with `TERSUS_PROFILE_BUILD=1` to get Tersus source locations:
  ```sh
  TERSUS_PROFILE_BUILD=1 ./tersus build app.tersus -o app -O3 --lto=thin \
    --target-cpu=generic '--opt-remarks=loop-vectorize|loop-unroll'
  perf record -e cycles:u -- ./app
  llvm-symbolizer --inlines --obj=./app 0xSAMPLED_ADDRESS
  ```
- `TERSUS_THINLTO_JOBS=<1..64>`: overrides the ThinLTO link job count in native builds (default `8`) and `bootstrap/build.sh` (default `$JOBS`); invalid or out-of-range values fall back to the default.
- `TERSUS_THINLTO_CACHE_DIR=<dir>`: enables `ld.lld` incremental ThinLTO caching in `bootstrap/build.sh` (bounded to 128 MiB per invocation); combined with unit-partitioned (`c1`/`f1`/`e1`) chunking, single-unit compiler changes can usually reuse the other two units' ThinLTO objects.
- `TERSUS_DUMP_PASS_DIR=<dir>`: writes self-contained `F0`/`E0` wire requests (`<pid>_<seq>_<fe|em>_<label>.req`, expanding cached `data-use` and `unit-use` entries so dumped passes are standalone and unique across forked workers) into `<dir>`. Replay any single dumped pass directly with:
  ```sh
  ./tersus replay-pass <fe|em> <req-file> [-o <out-file>]
  ```

See [PERFORMANCE.md](PERFORMANCE.md) for compiler performance guidelines (in-place field writes on large structs, zero-clone pass traversal, forked COW worker invariants, allocator pools) and `scripts/perf_guard.py` (`check-ir`, `check-alloc`, `lint`, and matched-hardware `ab` benchmarks against `bootstrap/perf_budgets.json`).

**Future lowering roadmap:** lower owned `S { f: v, ..s }` struct updates directly to move + in-place `assignref` inside `lib/elaborate/lowerexpr.tersus` so large structs do not expand to `N` `takefield`s + `makedata` at the language level.

## Validator written in Tersus

`lib/validation/` is the production validator written in Tersus. Its
`driver.tersus` entry reads wire batches via `batch.tersus` and imports the
proof and execution providers in the same root module (while
`inspect/driver.tersus` serves `tersus proof` requests). `compiler/proof/`
compiles the package and uses it only after `./tersus validate-self` certifies
its complete unpruned source, physical `std::core` storage
(`lib/std/core/types.tersus` and `lib/std/core/storage.tersus`), and
freestanding runtime support. There is no interpreted validator fallback.

`hasEquality` treats integers as symbolic value identifiers and proves
reflexive, symmetric and transitive consequences of the supplied equalities.
`congruenceClosure` and `applicationFacts` additionally close equalities over
applications of any arity and treat the function as a term, so equal functions
applied to equal arguments are equal. The host must give each term a unique
identifier and distinguish different operators. A false answer means only that
the query did not find a proof. The bridge refuses MIR operations it cannot
model.

`hasOrder` and `hasOrderIn` follow chains mixing strict and non-strict
comparisons and substitute equivalent identifiers at either end of a
comparison. Neither query handles general arithmetic expressions.
`hasDifference` follows difference constraints with checked 64-bit intermediate
bounds, giving up on a path if a bound would overflow; it does not detect
negative cycles. `contradictoryOrders` detects contradictions formed by a cycle
containing a strict comparison so callers treat those premises as inconsistent.
`entailsApplicationDisequality` transports explicit disequalities through
equality, uses strict comparisons, and detects an equality contradicting a
disequality. `entailsRefinedOrder` also strengthens a non-strict bound to a
strict one when its endpoints are known to differ. Other forms of contradiction
are not yet covered.

`entailsGoal` combines these facts in a proof context. The context also
carries variant and constructor facts: values built with different variants
of one enum are different, equal constructor values have equal fields, a
field read of a constructor value is its corresponding argument, and a
`Within` goal asks whether a term is reached by field reads from another.
Scaling by a known factor, and division and remainder by a proved divisor,
give order facts around zero.
A size is known to be at least 0, so a loop bound
like `i <= size(xs)` holds on entry when `i` starts at 0.
The Tersus search is incomplete, so a negative answer does not establish that
the goal is false.

`validateExecution` tracks local bindings and sweeps each function's blocks
once, in an order where a block follows every block that can deliver to it.
The states that arrive at a block are merged before it runs, so a branch costs
its arms and not the paths through them. A merge keeps the facts both states
hold, gives a local bound to different terms a fresh one, and keeps the weaker
of the two sides' constant bounds and offsets for that term without asking the
search anything. A return block and a latch (a jump back to the loop header)
run once per arriving state and deliver nothing onward, and an empty block that
only jumps on forwards each arriving state unchanged. A loop is left with the
header's state under the failed test and with each state its body delivers to
the loop's exit (the false edge of a later `&&` conjunct of the test); these
reach the enclosing sweep only from a round in which every inferred invariant
held. One region round with N blocks run once, whose nested loops delivered B
states to their own exits, has at most 2N + 1 + B arrivals at blocks other than
forwarders and 2N + B merges, linear in the blocks of the nest for one round;
loop rounds still multiply with the nesting depth, and forwarding moves may be
quadratic in chain depth.
`lib/mir/encode/` translates typed MIR (copies, boxing, plain structs, pure binary operations, list and
array literals, empty and repeated-element arrays, length, indexed reads and updates,
first, last and list removal with known length, list append, assertions, jumps
and branches) to that representation. Reads require proof of their bounds, and literal sequence
elements have their known values. Append records the new length and element and
preserves previously checked reads; removal preserves known reads within the
shortened length. Simple relational invariants on non-generic structs are
checked at construction and assumed for typed values; enums are not yet
supported. It also checks a loop by its declared invariant over the loop region:
the header and every block that can get back to it are walked once, each edge
back to the header re-establishes the invariant and shrinks the variant, and a
block that leaves the loop is walked as an exit. A body with several blocks, a
return inside the loop, and a nested loop are handled the same way. Invariants are the declared
ones, with the facts the header itself establishes (the values' types and the
loop condition), and the relations the entry state proves in the families the
reference inferred (constant bounds, known starts and differences, comparisons
with what the loop leaves alone, and offset sums such as one between a counter
and the size of a list it pushes to), each kept only where the loop preserves
it (`inferLoopCandidateGoals`). A construct it cannot translate makes the whole program
unmodelled, and validation refuses it (Interpreter flow, step 4). Functions
are checked with symbolic parameters and simple relational input and output
contracts. Direct calls to previously defined functions check those contracts;
a callee whose output contract mentions a parameter it reassigns is not
modelled. Calls through a function pointer check the requirements on its type
and assume its guarantees about a fresh result. Taking a named function as a
value creates an independent conversion proof. This validator is the only one:
every compilation validates through it, and there is no other validator to fall
back to.
What one arm knows and the other does not is lost where they merge, so two
sequential `if`s are not correlated: write the work that depends on the first
test inside it. A relation between two locals that each arm sets to constants
is lost too: after `if c > 0 { x = 1; z = 2; } else { x = 3; z = 4; }` the merge
keeps `1 <= x <= 3` and `2 <= z <= 4`, so in a block that runs once on the merge
(`affirm x < z; if y > 5 { return 1; };`) the affirm is refused, even with the
same affirm at the end of each arm; directly before a `return` it is checked
once per arm and holds. An affirm at an arm's end brings a fact back only where
the merge keeps its form or compares one of its ends.
Branch facts include both the boolean result and, for a saved comparison, the
relation between its operands at the time it was evaluated. A check of a boolean
term against a literal is discharged from the comparison that produced the term,
so `below = true` follows from `below` being `x < 6` with `x < 6` known. A
disequality asks for the opposite value, so `below != false` is the same claim
and `below != true` is its negation.
The symbolic executor records multiplication by zero or one, division by one,
and concrete products, quotients and remainders when they fit in a signed
64-bit integer. It also records the order of a scaled, divided or remainder
result around zero when the factor or divisor is known or proved.

The corpus and integration suites test `lib/validation/` directly and validate
programs through the compiled native validator (`./tersus check`,
`./tersus validate-self`, `./tersus test tests/corpus`).

The frontend entry (`lib/elaborate/elaborate.tersus`) dispatches one-shot
`__tersus_fe parse` requests to `lib/parser/syntax/request.tersus`, which handles
framing and declaration seeds. The frontend worker imports the grammar from
`lib/parser/syntax/syntax.tersus` and parses source files in process. Both use the
shared codecs in `lib/data`. The parser is part of the unified compiler seed;
there is no separate parser executable or fallback.

The MIR emitter, checker and eraser import `lib/mir/support/support.tersus`
for phase-neutral type/declaration metadata and rendering. The codec still
owns Type/Size and the reader owns the MIR records. Each tool retains its
full layout rules. The eraser writes its output with the shared MIR writer
(`printProgramAsRead`, see MIR.md).

The emitter is one `mir::emit` module: `types.tersus` owns its model, layouts,
names and context; `values.tersus` owns generation state and operands;
`operations.tersus` lowers rvalues and statements; `floats.tersus` lowers float
operations; `functions.tersus` emits calls, control flow and function frames;
`helpers.tersus` generates drop and print functions. `fused.tersus` prepares
verified owned MIR before `assembly.tersus` assembles LLVM IR. `emit.tersus` owns the direct and one-shot E0 exports, request
parsing, pass dispatch, and standalone and worker I/O. The CLI entry, MIR
protocol and runtime ABI are unchanged.

## Linking host

`lib/mir/link/` implements unit merging, extern canonicalization, environment
completion and reachability pruning (`lib/mir/reachability/`) over the shared complete MIR3 codec.
The native compiler (`compiler/backend/`) dispatches linking requests to the
`__tersus_em` worker mode inside the unified `tersus` binary (`tersus.ll`). Dependency ghosts
keep numeric block order; the root main's entire original specification,
including loop environments, remains untouched while its ghosts are completed.
Pruning processes each immutable function and type once through local sets.

## Ownership host

`lib/mir/mono/` specializes native generic functions over the lossless MIR3
codec in `lib/mir/full/`. The emitter's `pass mono` entry preserves the original
program when no generic function exists; otherwise it substitutes types and
sizes, follows reachable calls and instantiates implicit Drop functions.
The published matching seed (`bootstrap/tersus.sha256`) supplies native
monomorphization during cold bootstrap. Validation specialization and proof
encoding run natively in the emitter (`lib/mir/validationmono/` and
`lib/mir/encode/`).

`lib/mir/ownership/` implements ownership and reference-write expansion
in Tersus. `compiler/backend/` runs native Mono and native ownership through the
emitter (`pass mono-ownership` / `pass mono-ownership-emit` and direct E0
passes). No Haskell ownership transform remains.

The native order is:

```
validate -> erase -> expand -> mono -> ownership -> verify -> opt -> emit
```

The emitter dispatches `pass expand`, `pass ownership`, `pass mono-ownership`,
`pass mono-ownership-emit`, and fused direct E0 passes inside the unified
`tersus` binary (`bootstrap/tersus.sha256`). Runtime headers, structural
`Type`/`Size` arguments, source names and every function are retained, including
implicit Drop/Clone implementations. Before `pass ownership` changes anything it
refuses a function with a negative block id, no block 0, or a jump to a block
that is not there. Build, execution, protocol and metadata failures return an
error; there is no Haskell ownership pass or interpreted fallback.

## Compiler flow

The native parser produces the AST; the elaborator written in Tersus checks its types and lowers it to MIR, then the native Tersus validator checks it before compilation and execution (orchestrated by `compiler/backend/` and `compiler/proof/`; steps 1 to 6 below):

List elements may be expressions; dynamic lists reuse typed `push` construction, while all-literal lists keep their constant representation. `IfExpr` and scoped `BlockExpr` yield through real MIR branches and a fresh result local, so `if` and `match` compose without dummy initialization and without dropping branch facts. `let` bindings are given distinct identities before checking (the elaborator's `localScopes`); an annotation checks the initializer and ordinary assignment still searches enclosing scopes. `if let` reads one subject and uses the existing `Is`/`Project` pattern machinery only in the success branch. Reference provenance and candidate field/index places are merged across branches rather than taken from whichever branch was checked last. Both native execution and the reference executor consume this same checked MIR. Reference provenance is captured at each expression yield before sibling/branch updates, and loop-carried reference aliases reach a bounded header fixed point before writes are checked.

Reference words are distinct from the holder's storage and from the values they point to. Shared reference words are `Copy` even when their pointees own memory. `MirMoves` carries their candidate targets through field and sequence reads, copies, reborrows and calls. An update reference reached through a readonly carrier or a shared reference is read-only. The move check refuses a store of a value that can hold a reference into the caller's storage (through an update parameter or a reference a parameter holds), and takes a call that may run a generic body, a bound's impl or a function value as a store of what its arguments lend or hold into every holder they reach through update references. A by-value input's own storage cannot escape; its externally borrowed contents have separate bounds. Reference results retain input storage and transitive contained bounds without treating matching types as pointer identity.

The native bridge tracks current pointees carried by scalar reference fields, including fixed variants, owned nesting and concrete finite List/Box member paths. References written into `Block` slots are treated as escaped: a write through an unplaced reference read from memory can invalidate facts about escaped pointees, but not the permission's own slot and allocation facts. A holder call receives fresh validation-only postfield values; precise postvalues come from verified declared output contracts, not the callee's final body values. Pointee writes recheck affected owner and dependent-holder invariants before old facts are forgotten. Loop inference refreshes changed holders and aliases consistently, and preserves private fields only when complete write coverage leaves them untouched. Entry snapshots are immutable; backedges go to a separate proof header.

A counting `for` body has its own scope, so `let i` shadows the user-visible counter without renaming the generated increment; writes or mutable borrows of the outer counter are refused.

The elaborator lends a stable resolved place directly to its `Clone` impl instead of materializing a copy first. A terminal Box field is lent as its owning handle; a stable `clone(Box::unbox(place))` with a non-array payload and lent Clone implementation borrows the payload through `&*place`, so recursive derived Clone visits each child once without consuming the source Box. Sized boxed arrays keep the whole-array materialization path; their terminal Box handles can still be lent. Direct lowering emits that typed payload borrow to the slot-zero address step. The lowering retains the variant proof when that place includes an enum cast; the existing loan and ownership checks still govern the call. Stable pure index expressions, including conditional and match indices, keep the borrowed Clone path. For an effectful index on an owned List or Array, the elaborator clones the earlier collection before evaluating the index, then clones the selected element. That preserves the collection snapshot when an index call reassigns the original owner.
For any compilation unit — a package (`package.tersus`), a standalone file, or stdin (see LANGUAGE.md, Modules) — the compiler captures a snapshot (`compiler/capture/`) and sends it to the elaborator written in Tersus in one `load package` request (`lib/elaborate/load.tersus`). When effective `noPrelude` is `false`, the elaborator injects `import std::prelude;` (bringing all `pub import` re-exports from `lib/std/prelude/prelude.tersus` into bare scope) before import discovery and declaration seeding, parses each file in process with `lib/parser/syntax/`, rewrites references to canonical names (`lib/elaborate/resolve.tersus` and `rewrite.tersus`; the entry module keeps its bare names, other modules become `package$module$file$Local`), checks each module against the interfaces of its imported modules, and lowers each accepted module to proof MIR. The compiler links the reachable units (`lib/mir/link/`), validates the complete linked program before ghost erasure or pruning (`lib/mir/reachability/prune.tersus`), and then follows the ownership, verification, optimization, and LLVM emission pipeline.

The CLI accepts `--package-root name=directory`, `--std-root directory` (overriding the installed `std` package root), and `--no-prelude` before the command. An empty package marker defaults to `noPrelude = false;`; `noPrelude = true;` opts that package out (including `std` itself, which imports its own modules explicitly). The entry-unit CLI `--no-prelude` flag does not propagate to dependencies. Standalone files and stdin can import `std` and any explicitly configured `--package-root` packages; neighboring filesystem directories do not supply implicit sibling packages. Each selected package's root, marker, effective `noPrelude` policy, imports, and exact source contents enter cache identity.

The installed `std` package (`lib/std/`, including `std::core::types` and `std::core::storage`) is compiled via ordinary package loading, with `lib/std/package.tersus` setting `noPrelude = true;` and `core = core;`. Compiler-known protocol roles (`List`, `Box`, `Clone`, `Copy`, `Drop`, `Deref`, `Eq`, etc.) are declared directly via `@lang("...")` and `@model(...)` attributes on the declarations themselves.

The compiled validator's verdict on a function is kept for the rest of the
process and on disk under the serialized proof-batch data `lib/mir/encode/`
makes of that function (`compiler/proof/`):
that data holds the function's own blocks and contracts and the contracts of
what it calls, the invariants of the types it makes and the rules it uses, and
the validator is a function of its input, so a verdict is reused only where it
would be the same. A library's functions, met again in the next program, are
not checked again. A program's verdict is the first refusal in its order of
functions, as without the cache. Verdicts are cached on disk under the
validator's build hash.
Because native code of the validator itself is built using `std::core` storage
(`lib/std/core/types.tersus` and `lib/std/core/storage.tersus`), `./tersus validate-self`
builds the validator and runs a fresh uncached 3-side self-check — certifying
physical `std::core` storage (`physical` mode on `lib/mir/encode/`), the
validator's own unpruned source, and freestanding runtime support — before
caching or trusting it.

1. The compiler sends captured source files to the frontend worker. The frontend reads imports and declaration names, then parses each file with the declarations in scope and elaborates it in the same process. Tests that need standalone AST replies use the separate `__tersus_fe parse` mode described in [AST_DATA.md](AST_DATA.md#the-parser-written-in-tersus). That mode does not resolve package imports.

   The rule of `lib/elaborate/libraries.tersus` decides which compiler libraries a program gets, from the program as read: the clone library (`lib/std/core/clone.tersus`: the trait `Clone` that `clone` calls, with its impls for lists, arrays and Boxes) unless the program declares a trait `Clone`, the equality library (`lib/std/eq/eq.tersus`: the trait `Eq` that `=` and `!=` call, with its impls for lists, arrays and Boxes) unless it declares a trait `Eq`, the prelude (`lib/std/prelude/prelude.tersus`, embedded by `PreludeSource`: the traits `Sequence`, `Growable`, `Copy`, `Drop`, `Deref` and `Hash`, with `hashCombine`) when it mentions any of those names (or `hashCombine`) and declares none of the prelude traits, `lib/std/string/string.tersus` (the struct `String`, with `print`, and the trait `Format`) when it writes a string literal or mentions `String` and declares no trait `Format`, `lib/std/map/map.tersus` (the struct `HashMap`) when it mentions `HashMap`, and `lib/std/set/set.tersus` (the struct `HashSet`, made of a map) when it mentions `HashSet` (declaring any prelude trait suppresses the prelude and with it string, map and set; a `HashSet` also pulls in the map library). On the compilation paths the selected libraries are not prepended: the request gives the elaborator every compiler library, the elaborator selects among them by the same rule (`lib/elaborate/libraries.tersus`) and checks the program against their interfaces, and the compiler links the units of those it selected (see `LibPackage`), under their canonical names ahead of the entry module, so line numbers are the program's. `Compile.parseSource` (a `parse` load) gives back the selected libraries' statements as read in front of the program for its statement-level consumers, which elaborate with no import environment. `parser.stringLiteralExpr` reads `"text"` as a struct literal of `String` with the UTF-8 bytes of the text. The program itself is parsed with the places of its statements kept (`ParsedFile.locating`): a `Mark line column` statement comes before each statement of a block (`locate` mode in the native parser), which nothing runs and the lowering reads as the place of the statements after it. `Syntax` holds the parsed AST; `Types` holds its type and argument values. The parser remembers the structs and enums declared so far, so a `match` becomes an `if` chain of `Is` tests (the last variant in the final `else`, its pattern fields read with `Project`), `x is V` the application of `Is V`, `x as V` the application of `Cast V` (whose input contract is `x is V`, and which returns its argument), a variant literal the application of its `Ctor` (named `Enum::Variant`), and a struct literal becomes the application of a `Ctor` builtin to the fields in declaration order, and `x.f` the application of `Field f`; the checker, evaluator and proof engine see structs as ordinary builtin applications. `//` line comments are skipped as whitespace. A call written as a statement (`f(x);`, `s.print();`) is an `Assign` to a name that no program can write (`$call L:C`, `callStatement`), so its result is not used. `Cli.runSourceWith input Interpret` gives the standard input (`readInputBytes`, as bytes) to `readByte` and prints what the program wrote with `writeByte` (`MirEval.runProgramWith`, decoded as UTF-8) before the value it returns. `for i in lo..hi` (outside a loop over the pack of a variadic function, which is a `PackLoop` of its own that each copy unrolls) has no node of its own: the parser (`forStatement`) turns it into assignments of `lo`, `hi` and `i` (the first two to variables named `$lo i` and `$hi i`, which `Pretty` shows as `(start of for i)` and `(end of for i)`) and a `While` over `i < hi` with `i >= lo` and `i <= hi` ahead of the program's own invariant, `shrinks hi - i`, and `i = i + 1` after the body. `for x in list` and `for i, x in list` are the same loop over `0..size(list)` with a hidden copy of the list and `Let x (get(list, i))` at the start of the body (`elementLoop`); the copy (`$list L:C`) and the index when there is no `i` (`$index L:C`) are named by the line and column of the `for`, so loops that nest or follow each other with the same names do not share them. `#[1, 2]` is the application of `ArrayFrom` to the list of its elements (a conversion that does nothing when it runs), and `Array<T, N>` the type `TArray T N`. `trait Name { fn f(...) -> T [{ in }] [{ out }]; }` is a `TraitDef`, and `impl Type { fn ... }` or `impl Trait for Type { ... }` an `ImplDef` that holds the functions it defines under the names `Type::f`; The functions of an impl are named `<Type>::f` or `<Type as Trait>::f` (`implFunctionName`); `Self` is read as the type of the impl (`declSelf`), and stays `Self` in a trait. `x.f(a)` is `F (Var ".f") [x, a]` until the checker knows the type of `x`, `Trait::f(x)` and `Type::f(x)` are calls of a name with `::` in it, and `<Type as Trait>::f(x)` a call of the function by its full name. `impl<T> Vec<T> { ... }` names the parameters of the impl after `impl` (`declImplParams`): every function of it gets them after its own type and size parameters, `Self` is read as the instance name of the struct with them (`Vec<'T>`, in `declSelf`, with the struct's fields registered under that name while the impl is read), and `Self::f` is the function of the base struct (`selfBase`).
2. The elaborator written in Tersus (`lib/elaborate/`, run as an executable through `ElaborateRequest`) infers and checks types (`a = b` and `a != b` in code are given the builtin comparison when the type is a word, `primitiveEq`, and are otherwise a call of the type's `Eq::eq`, with a `!` for `!=`, after the Boxes on both sides are unboxed so that a type that holds itself in a Box is compared by its own `eq`; in a proof or `define`, `=` and `!=` likewise dispatch through `Eq::eq` / `!Eq::eq` (lowering directly to validator equality for primitive words and `ExactEq` types, and rejecting non-`Eq` types), while `===` and `!==` denote validator value identity for any non-function, non-`Uninit`, non-permission type; `impl Eq for T { };` reaches the checker as the impl the parser wrote out for it, `parser.standardEqText`, which compares the fields of the same variant and a list of the type itself element by element, with `shrinks self`) (unification inside a function body, with the declared parameter and return types and the builtin signatures) and resolves each `shrinks` clause by the type of its expression: an `Int` becomes `Counting` (at least 0 when an iteration starts, smaller when it ends) and an enum or struct becomes `Parts` (replaced by a field of itself), so the validator never sees `Shrinks`. The program is checked once, and the returns at the top level of a program have one type. It also takes traits and impls apart (`checkTrait`, `checkImpl`): a trait's types and contracts are checked with `Self` as a type with no fields; an impl's functions are checked as definitions at the top; for a trait impl they are compared with the trait's signatures with `Self` replaced, and for each trait function the checker adds a function named `Trait for Type::f` that has the trait's contracts and calls `Type::f` (`implCheckName`), so that the validator proves the impl meets the trait with no new reasoning. `inferExprR` gives back each expression with `x.f(a)`, `Type::f(a)` and `Trait::f(x)` replaced by the call of the impl's function (`resolveAssociated` looks `f` up among the impls of the type, in `tcAssoc`, and refuses a name that several define) for the type of `x` (or of the trait's `Self` argument), so nothing after the checker sees a trait, an impl or a method. `size`, `first`, `last`, `get` and `set` take a list or an array: `checkBuiltinCall` types the call from the kind of its first argument (and the lowering does the same with the types the checker gave), so the validator and the later passes see one `Size`, one `Get` and one `Set` whatever the container, and an array's facts are a list's. `array(n, x)` needs a `n` that `constantInt` can fold to a number, which becomes the size in the type and replaces the argument, and an array may hold only `Int`, `Bool` and arrays (`plainElement`) and since it is held inline it can be a field of a struct or an enum and an element of a list (the native code lays out a field by the words of its type and a list by a stride of words, which the runtime also walks to clone, free, compare and print). The validator gets the size of every array local from its type (`lib/mir/encode/`: at a parameter, an assignment, a call result and a loop head), so no contract has to say it. `Box<T>` (a struct or an enum held in a Box) has the value of what it holds: `Box::new(x)` and `Box::unbox(b)` become the MIR's `MakeBox` and `Unbox`, which the validator, the executor and the proof engine treat as the same value, a Box is looked into where a struct or an enum is (`fieldType`, `readField`, and the `is`, `as` and projection builtins by `checkBuiltinCall`), and `checkFinite` refuses a struct or enum that holds itself without a Box. A function can have size parameters (`fn dot<n>(a: Array<Int, n>, ...)`): its type is `TForall`, `genericCall` instantiates them with new unknowns that the arguments decide and writes the sizes as the last arguments of the call (a constant, or a size parameter of the caller), the sizes are Int parameters of the function that the body and the contracts can read, and the validator asserts `size(a) = n` for a local of type `Array<T, n>` (`withTypeFacts`). A parameter written `&T` has the type `TRef T` in the function's type (`checkType` refuses it anywhere else) and `T` in the function: `checkFunction` strips it (`unref`), `tcReadOnly` forbids assigning it, a call checks the argument against `T` (`checkCall`, `genericCall`), and the lowering marks the parameter in `fnBorrowed`. A Box holds any type that has a size, and an array of no size (`Array<T, ?>`) only behind one: `size`, `first`, `last`, `get` and `set` look through a `Box` of an array (`checkBuiltinCall`), `Array::boxed(n, x)` becomes `NewBoxedArray`, and `coerce` writes the unsizing conversion (the builtin `Unsize`) into an argument, a constructor field, a returned value or an assigned variable where a `Box<Array<T, N>>` is given to a `Box<Array<T>>`. The functions of an impl for a struct with parameters are generic functions named `<Vec>::push`: a call on an instance (`v.push(x)` with `v: Vec<Int>`) looks the function up by the base name of the instance (`ownerOfValue`), and `callResolved` instantiates it with `genericCall` like any other generic function; a trait implementation for such a struct follows the same generic mechanism. `clone(x)` and `x.clone()` are a call of the type's impl of the trait `Clone` of `lib/std/core/clone.tersus` (`traitArguments` says whether a type has one: a word, an address, a function and a reference are their own copy with none, an array, list and Box have one when their elements do, a struct or enum when an `impl Clone for T { };` says so, which `parser.standardCloneText` writes out as the impl that clones the fields, or when an impl with a body does); a value of a type made of a type parameter is cloned only where a `Clone` or `Copy` bound of the function says so (`unclonedParameter`), including in the storage helpers of `lib/std/core/storage.tersus`. `impl Copy for T { };` needs the type to be Clone (`checkMarkerImpl`, as it checks the fields are Copy) and gives back a `CopyDef T` statement for the lowering. A bound `T: Clone` or `T: Copy` is met by `traitArguments`. `array(n, x)` and `Array::boxed(n, x)` need the type of `x` to be Clone, and a struct update `..clone(base)` is written by the parser as a `clone` of each field that is not given. A function with bounds on its types (`fn total<S: Sequence<Elem = Int>>`, a `BoundedDef`) has its signature and bounds checked where it is written, and its body is checked once against its bounds alone after the module's statements are (`checkDefinitions`: each bound `T: Tr` stands for an impl of `Tr` for `T` whose functions are `<$param T as Tr>::f`, and a call of another function with bounds needs only its bounds met; so are the functions of a bounded impl and the checks of a bounded trait impl's functions), and given back with its type parameters, after the module's statements; each call decides the types, checks them against the bounds (`traitArguments`: a list, an array and a Box of an array implement `Sequence` and `Growable` as built-ins, a struct what its impls say) and names the copy for them (`total[Vec<Int>]`, an `Instance` record), which the copy step makes from the lowered body when the program is linked (`MirCopies`, MIR.md "The copy step"), and the validator checks the body once, generically, with each call through a bound the trait's stub `Tr for $Self::g` (which the elaborator writes for each function of each trait, `traitStub`), in place of the copies, which are for native code. A variadic function's pack (`args: &..T`) is checked the same way, with `size(args)`, `get(args, e)` (the index fixed in each copy), the loops over it (`PackLoop`, which the parser writes for a `for` over the pack) and its contracts given types of their own for its elements, and a call checks each trailing argument against the pack's bounds (`templateCall` over the template `packTemplate` makes for the number of arguments).
   When a dot call resolves to a method with an `&mut Self` receiver, the
   elaborator inserts `&mut` on the receiver's writable place. It lowers to
   the same MIR loan as an explicit borrow and starts before the remaining
   arguments are evaluated. Free and qualified calls do not insert this borrow.

3. The elaborator lowers the checked program (`lib/elaborate/lower*.tersus`) to proof MIR (`lib/mir/full/`, see MIR.md): a `Program` of typed functions, each a map of basic blocks of simple statements ending in a terminator (`Goto`, `SwitchBool`, `Call`, `Return`, `Unreachable`). Lowering resolves the scopes to numbered locals, turns `if` into a switch whose branches meet at a join block (a condition made of `&&`, `||` and `!` is a switch for each of its tests, `lowerCondition`, and a Bool value made of them is the same tests ending in two blocks that assign `true` and `false`; a `while` records the first block of its body, `loopBody`, where the validator starts an iteration) (none when both return, and statements after a `return` are not lowered, so they are not validated either), `while` into a header block that the end of the body jumps back to, nested expressions into temporaries, a call into a `Call` terminator, builtins into `BinaryOp`/`ListOp`/`MakeData`/`ReadField`/`IsVariant` rvalues (`as` is `AsVariant`: the same value, typed as the variant), and lifts a function defined inside another to the top (`outer::inner`; a builtin used as a value becomes a small function of the program too). The AST has no types, so `elaborate` hands the lowering the type of every expression, fully resolved (the unifier that decides `x = []`'s element type from a later `push` has already run), in the order the lowering visits them, and the lowering gives every local the type of the expression that made it; a type no use decided is `Int`. The contracts, loop invariants, `shrinks` clauses and `affirm`/`define`/`rewrite`/`axiom`/`proof` statements are kept in the MIR as `Ghost` statements and a `FunctionSpec`. Each is written with the names of the source, so it carries an `Env`, what each name stands for at that point (a local, or a function), and `GhostFunction` marks where a function is defined. `lib/mir/verify/verify.tersus` (dispatched via `lib/mir/emit/emit.tersus`) checks that the result is well formed (every jump goes to a block, every local is declared and typed, and every operation is applied to operands of the types it takes) and compilation fails otherwise. A `Mark` becomes a `GhostPosition` statement (and is written again at the start of each block), `CopyDef T` (which the checker writes for `impl Copy for T`) is collected, and `lib/mir/moves/` (`pass finish-lowered`) then follows the places that are moved out (a local with the fields and elements followed from it) along every path of each function, with the views that a field, an element, a cast, a `Box::unbox`, a `match` and a `for` make of the place they read, and reports a use of a place after it was moved, a move out of a list or of a lent parameter, and a place that one call or assignment both lends and moves, or lends and moves a value that holds it or a part of it (`f(s, &s.xs)`, `f(s, s.xs)` with a lent second parameter, `W { s: s, r: &s.xs }`), with the line and the name (`Lowering failed: Move error: in f, line 9:5: ...`); `stripPositions` takes the places out of the MIR it gives back. `lib/std/core/types.tersus` and `lib/std/core/storage.tersus` are lowered with the same check.
4. The validator is a Tersus package, `lib/validation/`, linked once without itself being validated. Its production native entry (`driver.tersus`) delegates wire-batch reading and per-function dispatch to `batch.tersus` and shares the root module with twenty-one declarative sibling files (`batch.tersus`, `model.tersus`, `valint.tersus`, `relations.tersus`, `differences.tersus`, `context.tersus`, `linear.tersus`, `sequenceFacts.tersus`, `floatFacts.tersus`, `slice.tersus`, `validation.tersus`, `state.tersus`, `hull.tersus`, `joins.tersus`, `evaluation.tersus`, `execution.tersus`, `saturation.tersus`, `loopInference.tersus`, `flow.tersus`, `diagnostics.tersus`, and `diagnosticFacts.tersus`), while `inspect/driver.tersus` provides the separate proof-inspection entry compiled only for `tersus proof` requests. Each file imports its actual providers explicitly. The entry module keeps bare core identities; its bounded helpers use the same ordinary checked-template interface as imported project modules. It is compiled to native code once, certified by a fresh uncached 3-side self-check (`./tersus validate-self`: physical `std::core` storage in `lib/std/core/{types,storage}.tersus`, the validator's own unpruned source, and freestanding runtime support in `lib/std/sys/runtime.tersus`), and cached under `$TERSUS_CACHE_DIR` (`compiler/proof/`). `lib/mir/encode/` (dispatched by the emitter's `pass validation-encode` / `pass validation-mono-encode`) translates the MIR into the shared tagged `lib/data/validator/` wire format: each function becomes a list of `ExecutionBlock`s (statements as `ExecutionStep`s over numbered terms, terminators as `ExecutionEnd`s, contracts and loop invariants as check and assume steps), and `validateExecution` sweeps them. Anything the translation does not model refuses the whole program: `the program uses a feature the Tersus validator does not model yet: <what>`, naming the part it does not model. There is no other validator to fall back to. The driver reads that data strictly: a step, end or value reference it does not know, a record whose fields are not the ones it reads, or a value it cannot parse becomes an unsupported step or end, and an entry state holding such a record refuses its function; the validator refuses rather than misreads. A path through a function is an `ExecutionState`: the term each local holds and a `ValidatorContext` of facts. A block's steps run in turn: an operation records what it establishes (a `push` its new size and element and the reads it keeps, a `get` the element it read, a checked assertion the relation it proved); a call checks the callee's input contract and assumes its output contract, the body neither run nor read for facts. A reference local holds the term of its place. A write through one, or a call that updates through one, is a new version of the local its chain of borrows starts from; after any new version of a local, the references the bridge follows into it are bound again and whatever else holds a reference to it is made arbitrary, as is every place a reference escaped from after a write through a reference the bridge cannot place (MIR.md, Validation). `affirm`, `define` and `rewrite` see the values the locals hold where they are written. A `SwitchBool` delivers each way with the condition's truth added, and the relation it compares when it is one, negated on the false edge; where the branches meet again, the states that arrive are joined (`mergeArrivals`): a local bound to different terms gets a fresh one, the facts from before the branches parted are kept as they are, and of what the paths added what survives is what both establish, rewritten to the joined terms, plus the weaker of the two paths' constant bounds and offsets, and a block runs once on the result (a return or a latch runs once per arriving state, and an empty forwarding block passes each on unchanged). A loop's invariant is checked on entry, the locals its region assigns are replaced by fresh terms with the invariant and the condition assumed, and each edge back to the header must establish the invariant again and shrink the variant; the loop is left from the header and from the false edge of each later `&&` conjunct, with nothing re-assumed on the latter; a function that calls itself must say why it ends (`shrinks e`, or `~` for one that may not), and a loop or call that may not end is refused where termination is required. `axiom` and `proof` declarations register validation-only rewrite rules. A struct's invariant is checked where a value of it is made and assumed of every value of its type; a `Byte`'s value is known to be from 0 to 255 wherever it came from.
5. The validator decides what the facts of a state entail (`entailsGoal`), and a check asks only about the facts near its goal: a walk from the goal's terms over an index of the block's facts by term, charged for each fact it looks at and each term of a fact it keeps, at budgets of 64 to 1024 units and at most 8 steps out, that reaches constants without walking through them and keeps a hub without expanding it (`goalSlice`, `checkInSlices`). Saturation, case splits and the flow's own queries run on that slice; a goal that reads a list or a block also follows the chain of writes behind it (`chainSlice`), and the terms they make are new to the whole state. A check admits at most 3,008 units. The other questions a step asks (a term's value or sign, what a list is made of and what is read of it, whether an application is already made or a result term is taken) go to the same index: the applications on a term's first 64 links, and slices up the same ladder, so a step costs a bounded amount however long the function is; where the answer lies beyond them it is not known, which can only refuse. A term a step mints is below the state's floor, an id at or below every id the state mentions, which each mint lowers and a join takes the lower of. A sweep runs every block on one state, its trunk, and keeps a state that waits at a block as a mark on the trunk and the facts and locals it has beyond it: a fork costs what its arms add, an arm is undone by cutting the trunk back to its mark (and the index with it), and a join renames and intersects only what the two paths added. The index follows the trunk across blocks, forks and joins rather than being built for each block, and a `forall` check's body runs on the state and is undone the same way. A fact is copied again only when the trunk is cut below a state still waiting that holds it, once per enclosing branch. A loop's inferred invariants are made and filtered on one slice per visit of its header, walked from the values of the locals it changes or reads and of the locals assignments copied them from, at the top rung, so they cost what the loop's locals bring and not the facts of the function. Code after an assumption that its nearby facts contradict is not checked. The search is bounded, sound and incomplete: what it cannot prove is rejected with the clause in the words it was written in (`Could not prove: x > 0 (in f)`: on-demand notes from `lib/mir/encode/notes.tersus` map the failed block and step back to the source obligation), and the program adds `affirm`s, `define`s and `rewrite`s until it can (see LANGUAGE.md). A congruence closure over the known equalities makes equal arguments give equal results without any rewriting, and difference constraints over its classes decide integer comparisons, so `s = 3` gives `s > 0` and `i < n` gives `i + 1 <= n`; a disequality strengthens a bound between its terms to a strict one, and an order scales by a known factor. What differences cannot decide goes to linear arithmetic over the facts of the slice (a sum, a multiple, and division or remainder by a constant become identities between their terms): the facts together with the negated goal must have no whole-number solution, which Fourier-Motzkin elimination decides, dividing each derived inequality through by the gcd of its coefficients, so `2 * i = 2 * j + 1` is already a contradiction. A `forall` goal is proved for a fresh index meeting its guards, and `forall` facts are instantiated at the elements the program reads. A proper-part claim (`Within`) holds when the first term is reached from the second by field reads. After validation `lib/mir/erase/erase.tersus` (dispatched via `lib/mir/emit/emit.tersus`) takes the permissions (`Block<T>`, the ghost values of POINTERS.md) and user-defined `ghost` types/functions out of the program: their locals, parameters, fields and operands, and the ghost operations that make them. Nothing after it (ownership, optimization, or LLVM emission) sees one. Before validation, `lib/mir/moves/` has checked that every permission is used exactly once.
6. After ghost erasure, `lib/mir/ownership/` expands reference writes (`refwrites.tersus`), `lib/mir/mono/` specializes generic functions and `Drop` impls, `lib/mir/ownership/rewrite.tersus` inserts moves, explicit `Clone` dispatches, and drops, `lib/mir/verify/` verifies the owned MIR, `lib/mir/opt/` runs post-ownership MIR optimizations (with post-opt verification available under `replay-check-opt`), and `lib/mir/emit/` emits LLVM IR. `List<T, A>` and `Box<T, A>` (`lib/std/core/types.tersus`) and their `@model(...)` operations (`lib/std/core/storage.tersus`) are already ordinary structs and functions lowered directly during elaboration, so they flow through the exact same passes with no separate list-lowering stage. `compiler/backend/` compiles the emitted IR with `runtime.ll` and `clang`, audits freestanding static ELF binaries (`compiler/elf/elf.tersus`), and runs `./tersus run` programs in a sealed `memfd`.

The CLI in `compiler/compiler.tersus` drives these paths over a source file:

- `./tersus check <file>` parses, elaborates, links, validates, and verifies ghost erasure, printing `OK` on success.
- `./tersus run <file> [args...]` validates the program, compiles it to native code with `clang`, audits the binary, runs it in a sealed `memfd`, and prints its return value (nothing is printed when the program does not `return`). Its exit status is the program's exit status.
- `./tersus mir [--ghost-data] <file>` validates the program, and only if that succeeds prints ownership-annotated MIR1 (`tersus-mir 1`, same as `./tersus owned`) or pre-erasure linked proof MIR (`tersus-mir 4`) with `--ghost-data`.
- `./tersus owned <file>` validates the program, and only if that succeeds prints the ownership-annotated MIR1 (moves, copies, and drops from `lib/mir/ownership/`).
- `./tersus llvm <file>` validates the program, and only if that succeeds prints its LLVM IR; `./tersus build <file> -o <output>` compiles that IR with the freestanding runtime (`runtime.ll`, pinned by `bootstrap/runtime.sha256`) and `clang`. Native code handles every type of the language. The IR is assembled in `lib/mir/emit/assembly.tersus` (see `STEP31.md`). The emitter entry, `lib/mir/emit/emit.tersus`, is compiled alongside the compiler CLI and frontend into the single unified `tersus.ll` seed pinned by `bootstrap/tersus.sha256` (provided via `$TERSUS_SEED_FILE` or local `bootstrap/tersus.ll`, alongside `$TERSUS_RUNTIME_SEED_FILE` / `bootstrap/runtime.ll`, and cold-built by `sh bootstrap/build.sh ./tersus`). Compiled runtime objects and validation verdicts are cached under `$TERSUS_CACHE_DIR` (or `~/.cache/tersus`).
- `./tersus assumptions <file>` prints what the user's code takes on trust, which the validator does not prove: each `extern fn`, and each `axiom`, `assume e;`, `Block::assumeRaw(p, n)` and `Block::assumeShared(p, n)` of the entry, its package and the other packages it imports, with its line and column (`renderAssumptions`, `compiler/clioutput.tersus`), or `No assumptions`. By default the installed standard library's own assumptions are not listed: a module is trusted when it is loaded from the installed `std` root (`--std-root`), not when its package is merely named `std` (LANGUAGE.md, Assumptions).
- `./tersus proof <explain|suggest|probe> <file>` inspects proof state or retries obligations (`PROOF_HELPER.md`).
- Use `-` as the file to read the program from standard input.
- Errors go to standard error, prefixed with `Parse error:`, `Validation failed:`, `Lowering failed:`, or `Evaluation failed:`. The exit code is 1 for a failed program and 2 for bad command-line usage.

References and borrowing are in [REFERENCES.md](REFERENCES.md): scoped read/update capabilities, escaping references, versioned proof state, and integration with raw-memory permissions and allocator regions. The source checker supports stages 1 to 5, including returned references under `from`, reference-containing holders and all-candidate loan checking. Native validation accepts only reference patterns the bridge models and refuses unresolved mutation targets or unsupported reference layouts; generic unknown List/index effects and unsized references remain unsupported natively. Stage 6 (concurrency) has begun with threads that share nothing (LANGUAGE.md, Threads): a closure or result that holds a reference is not given to a thread; sharing memory between threads is still to come, and the phased plan for race freedom, deadlock freedom, and lock-free / protocol proofs is in [CONCURRENCY_PROOFS.md](CONCURRENCY_PROOFS.md).

## Development history and roadmap

Earlier milestones describe the implementation at the time, including retired Haskell tools. Use the [language guide](LANGUAGE.md) and [current commands](#build-and-tests) for new programs.
1. Element-level facts about lists (mostly done)
    `forall j in lo..hi: P` is implemented (see LANGUAGE.md): it is a proof form `Forall index guards body` whose index is a `BVar`, proved for a fresh index and instantiated at the `get(L, t)` terms of the closure, and `push`/`set` export frame foralls, so `examples/parallel_sum.tersus` states that each result element is the sum of its pair
    Instances come only from `get(L, j)` terms in the body, so a body that does not read elements is never used; `exists` is not implemented; and `forall` does not nest
    Proving a check that does not follow directly saturates the foralls the path kept (`AssumeForall`, `saturate` in `lib/validation/saturation.tersus`): each is instantiated at the reads of its list, with the frames of `set` and `push` and the facts that two lists agree over a range, in rounds, at indexes of generation 1 or less (a term an instance makes is one generation past its index), and the instances missing one guard are split on (`proveBySaturation`, eight levels deep, 40 saturations, 12 in a large context). A guard is asked of the closure of the facts alone (`closedHolds`); the goal is asked with every heuristic only where no split is left. This proves the agreement of `prev` and `next` in `examples/linked_list.tersus` and refuses the broken variants.
    `entailsAll` on large contexts is benchmarked in item 13: `frame_facts.tersus` takes 0.03s, and a program of N pushes with an `affirm` after each takes 0.06s at N=20 and 0.3s at N=40. An `affirm` that the facts already entail stops before any forall is instantiated
2. Let user functions call other user functions (done for earlier functions and self-recursion, see examples/helper_functions.tersus and examples/recursion.tersus)
    A function defined at the top is a global name for the validator (`defineFunction`: its iota is in `psGlobals`, its contract in `psFns`), so the bodies of later functions find it by name like a standard library function. A name can be defined once
    Self-recursion is done (`validateFunction`): the body is validated with its name bound to a copy that exports the output contract's assertions, and the contract is then checked, and a function that calls itself must also say why it ends (`shrinks e`, or `~`), see the termination notes in the interpreter flow. Mutual recursion is done the same way: the signatures of the functions at the top are gathered before any body is checked, and the functions of a call cycle are validated together, each against the contracts of the others, with the variant checked on every call of the cycle
    Argument passing is by value and bodies capture no variables (see LANGUAGE.md); decide the closure rules before adding mutable data
3. Let declarations (done: `let` introduces a scoped binding, its initializer sees the previous binding, and ordinary assignment still updates the nearest enclosing name; see LANGUAGE.md)
4. Property objects (see DATA_MODEL.md: structs, algebraic data types and generalized lists replace this item; structs and enums are done)
    includes arrays
    Since data, as refed by iotas, not vars, is immutable, should all "properties" just be functions?
5. Support setting proofs in parent scope when they only correspond to declared there
    Control flow blocks will need to have their own rules
6. Functions
    Apply input-contract rewrites during assumption/instantiation instead of ignoring them
    Dont fully evaluate immediately in validation? ie. rewrite to get result?
7. Proof transformation v2
    Validator arithmetic is done for comparisons and for adding or subtracting a known constant (difference constraints in `lib/validation/differences.tersus`), and for sums of unknown terms, multiples and division by a constant as linear arithmetic (its Fourier-Motzkin solver); a product of two unknowns is not
    Evaluate builtins on concrete terms inside the closure, so `out = []` gives `size(out) = 0` without `define s0 = size(out)`
8. Widen operators and literals (done: `*`, `/`, negative literals; see examples/arithmetic.tersus)
    `x * c` and `x / c` for a known `c` are understood (the graph for `c * x`, linear arithmetic for the rest, including `x / c` rounding down); a product of two unknowns and a division by an unknown are opaque terms (folded when both operands are known)
9. Test against motivating example cases (safe access to lize of size known at runtime, parallel iteration of lists, provably safe doubly linked list)
    Safe access is covered by examples/safe_access.tersus, and parallel iteration of two lists by examples/parallel_sum.tersus
    The doubly linked list is done for memory safety (examples/linked_list.tersus: structs in a list, `set` and `push`, and foralls over the links). That `prev` and `next` agree after an insertion is proved too (about 7s), see item 1
10. Distinguish between proof only vars and regular vars
11. Introduce a small type layer (done: phase 1 of DATA_MODEL.md, see `lib/elaborate/`)
    Covers ints, bools, lists of any element type, and functions to catch builtin/type misuse earlier
12. Pretty-print proofs in error messages (done for failed `affirm`s, see `Pretty.hs`)
    Other validation errors that embed iotas, proof contexts or whole states (`Function object not validated`, trace output) still use `show`
13. Maintenance (done: `nub` replaced by sets, reflection indexed by subterm, `Value` comparison cheap for builtins, CRLF line endings, redundant pattern, `eqToGtZero` out of `first`/`last`, the closure built by use lists and kept between questions, a call's input facts no longer reflected through the context)
    Entailment no longer needs `rewrite refl`, but `deriveRefl` still copies every fact and is used for exporting contract facts; export from the closure instead, then `refl` and `reflectProofsByProofs` can go
    Benchmarked at `-O1` on programs of N `push` calls followed by one `affirm`: N=20 takes 0.05s, N=40 0.2s, N=80 0.9s and N=160 7s (from 0.12s, 0.45s, 2.5s and 15s before this change, and 1.1s, 9.5s and over 80s before the closure was indexed). With an `affirm` after every push, N=40 takes 0.3s (from 2.5s). Plain arithmetic chains of 80 statements take 0.04s. The remaining growth is about N^2, from these costs:
    A state removes duplicate facts with `nubOrd` on every insertion (`addFacts`), which sorts all of its facts each time; keep a set beside the list
    The solver cache (`FactCache` in the state, see the interpreter flow) is built again after a join (`mergeStates`), so the facts are interned again after an `if` or a `while`; keep the common ancestor's cache beside the branches'
    The union-find has no path compression, and constants without a key (user functions) are found by a linear scan
    The validator written in Tersus now bounds each check's work (Interpreter flow, step 5), and a nest of branches costs its blocks (Validator written in Tersus); each step's questions are bounded too, and forks, joins, a `forall` check's body and the index cost what the branches add (each fact once per enclosing branch), and inferring a loop's invariants costs one slice per header visit, but loop rounds multiply with the nesting, so validation time is not linear in the length of the code
14. Termination proofs written in the validation language (the clause today is `shrinks e` or `~`, see LANGUAGE.md, Termination)
    `shrinks e` is meant to become sugar for a block of `affirm`s, in the style of proof rules and loop invariants, about the state at the start of an iteration or call and the state at its end (what is bounded, what is smaller). `elaborate` already resolves it by type into `Counting` or `Parts`, which the validator checks with `boundedBelow` and `smallerThan`; those would become the expansion
    Needs obligations that relate two states, which the contracts do not have yet: the start state of an iteration or call has to be nameable at its end. The saved variant (`variant at entry`, and the hidden variable of a loop) is the special case of that
    Then a lexicographic pair, a list that loses an element, and mutual recursion can be written by the program, instead of being refused or declared `~`

15. `&&` and `||` in conditions
    Done: a condition (and a Bool value) can combine tests with `&&`, `||` and `!` (LANGUAGE.md, Connectives). They are short-circuit sugar for nested `if`s, lowered (`lib/elaborate/lowerexpr.tersus`) to a switch for each test that is evaluated, so the validator needs no new reasoning: the right test of `a && b` is checked knowing `a`, the body of a loop with `a && b` knows both, and `affirm a && b;` is two statements
    What is left is what a proof can say: a disjunction as a fact (split into cases) is a much larger change, so after an `||` the validator knows only what both tests give, and a proof has no `||` or `!`
16. Conditional contracts
    An output contract cannot say something that depends on which variant is returned, such as "if `parse` returns `Parsed::Message`, its payload fits in the buffer"; the property is true by construction today and cannot be stated to a caller
    The intended form is an implication in contracts, `affirm return is Parsed::Message => size((return as Parsed::Message).payload) <= size(buf);`, proved for each way out of the function and assumed by a caller once it knows the variant. A single implication to start with, not general `||` inside proofs
17. LLVM
    Validation runs the Tersus validator over the MIR, and the AST has no evaluator any more: the MIR executor runs programs. The MIR is lowered to LLVM IR (the emitter written in Tersus, MIR.md, Native code) in steps, each checked against the executor by building and running programs:
    1. Done: `Int` and `Bool`, control flow, calls and recursion, the overflow traps, and the printing of the result
    2. Done: lists, with a runtime of C (`LlvmRuntime`): literals and operations, structural equality and printing by a descriptor of the type
    3. Done: structs, enums and function values: every example builds natively and prints what `tersus eval` prints
    4. Done: memory (`lib/mir/ownership/`, MIR.md, Ownership): every value of the heap has one owner, the last use of a local moves the value out of it, a value that is wanted twice is copied, values are freed when their owner lets go, and `push`/`set` change the list in place; a list built by pushing takes time and memory in proportion to its length
    5. Borrowing a value to a function that only reads it, so that a call does not copy an argument that is used afterwards
        Every parameter is owned today (MIR.md, Ownership), so `helper(l, i)` called again and again on a list that is used afterwards copies the list at each call, which makes a loop of such calls take time in proportion to the square of the length. The pass already decides move, copy or look per operand, so a borrowed argument is a fourth outcome, plus an inference of which parameters of a function it only reads (a fixpoint over the calls: a parameter is owned if some path moves it, or passes it where it is owned)
        What needs care: a function reached through a function value (its convention has to be one for every function, or a small wrapper made when a function is used as a value), a value passed both borrowed and owned in one call (the owned one has to be a copy), and the check of the result by the model of the heap (`TestOwnership`), which has to learn what a borrowed parameter may do
    6. Deep recursion and deep values
        Native recursion uses the C stack, and freeing or copying a very long recursive value (a million-node list built of an enum) recurses too, so either could overflow it, where `tersus eval` has no such limit. An iterative free and copy, and a bigger stack or a clear error when it runs out, would fix both
    7. Contracts as hints to LLVM
        The code assumes what validation proved (a divisor that is not 0, an index in range, a list that is not empty) without checking, but LLVM does not know the proofs, so it cannot drop the work around them. Emitting `llvm.assume` for the facts that justify each `get`, division, `first` and `last` could let it. A mistake in the validator would then be wrong code that the optimiser has built on, so it needs the memory and answer checks of the tests to run with the hints on
    8. Cheaper ownership
        A part that is kept (`row = get(rows, i)`) is copied, and so is the inner list of `rows = set(rows, i, push(get(rows, i), x))`, which costs the size of the inner list where a move out and back in would cost nothing; a field update through `..p` copies a list field unless `p` is dead; a value that is read for the last time is only freed when its local is assigned or the function returns; and only temporaries can look at a value, not named locals that are only read
    9. Run the valgrind checks in CI
        `testNative` runs some programs under valgrind when it is installed, and the CI runner does not have it, so there only the checks of the runtime (`-DTERSUS_CHECK`) and the model of the heap run. Installing it in the workflow would keep the independent check
21. Generics over traits (done in the form of a copy of the function per type; the modular form is planned, see 24)
    A function can take "any type that implements a trait": `fn total<S: Sequence<Elem = Int>>(s: &S) -> Int` (LANGUAGE.md, Bounded types). The bound is a `BoundedDef` that the parser writes; the body is checked once against its bounds alone where it is defined (only the functions of the written bounds, and `clone` with a `Clone` or `Copy` bound, on a value of a type parameter, which a function without bounds never clones; a call of another function with bounds needs only that the caller's bounds meet the callee's), given back with its type parameters, lowered once and checked for moves once. Each call decides the types by unification, checks each against its bounds (`traitArguments`: a list, an array and a Box of an array implement `Sequence`, a list also `Growable`, a struct what its impls say), and names the copy for them, `total[Vec<Int>]`, which the copy step (`MirCopies`) makes from the lowered body when the program is linked, a call through a bound made the call of the check function of the type's impl (for a list, an array and a Box of an array the prelude's impls, whose size and get are the builtins), and a caller that knows the type knows the impl's contract too; the body itself is validated once, generically, with each call through a bound the trait's stub (`Tr for $Self::g`), and its copies are not validated (MIR.md, "The copy step"). An impl with bounds (`impl<K: Hash, V> HashMap<K, V>`, `impl<T: Same> Same for Pair<T>`) is a function with bounds for each of its functions, and a function of an impl of a type may add bounds of its own (`fn with<U: Size>(self: &Self, u: &U)`), which follow the impl's (the parser leaves such a function under its bare name, and the elaborator names it `<Pair>::with` when it reads the file, `load.implBoundedNames`); for a trait impl the type implements the trait for the types that meet the bounds (`tcImplBounds`, read by `traitArgumentsOf`), and the function that checks each impl function against the trait is copied together with it. So `MirMono` and native code have no bounds and no change, and a contract of the function is proved once, for every type that meets the bounds. What is chosen for now: a call of itself must give its own types or smaller ones (the copy step refuses a copy for a bigger type than the copy that needs it, so the impl for `Pair<Pair<Cell>>` can call the one for `Pair<Cell>`), and the types of a call cannot be made of a type parameter of the function that calls. The validation half of the modular form is done (the body validated once against the traits' contracts, through the stubs, a variadic one with its pack as a list); the rest is step 24. A function with bounds can also be variadic (`fn total<..T: Measure>(args: &..T)`, LANGUAGE.md, Variadic functions): its pack of types is checked once with an opaque type for each element, each call is checked argument by argument against the pack's bounds and names a copy for its arguments' types (`total[Int, Bool]`), and the copy step first expands the pack (`MirPacks`: one parameter per argument, `size(args)` a number, `get(args, k)` the parameter at `k`, loops over the pack unrolled, branches the copy does not take dropped, an index out of range a proof obligation), and spreads a pack, or `slice(args, a, b)`, forwarded to another variadic function into the callee's arguments (`MirPacks.spreadForwards`; the slice's range a proof obligation), so recursion through a shrinking slice is a chain of copies; the body itself is validated once, with its pack a list of its arguments and its loops over the pack loops (`MirCopies.variadicBody`). `String.format` is one (LANGUAGE.md, Format). Not yet: forwarding a pack in a contract.
    The functions that check an impl against its trait are the obligations a generic function relies on. What is still missing is that a trait cannot say that its functions end (an impl may be `~`), which a generic function that relies on termination would need
22. More of traits and impls (associated types, associated constants, multi-impl coherence, and non-borrowing GATs done: ASSOC_TYPES_CONSTS.md Phases 0–8)
    - **Done:** Impls for primitives and library types (`impl Measure for List<Int>`, stdlib `Sequence`/`Growable`/`Deref`/`DerefMut`/`Future` as ordinary `@lang` traits with no `$builtin` interception); explicit supertraits (`trait Growable: Sequence`); cross-module sync default trait methods (`Trait::$default::m`); associated types (`type Elem;`, default types, supertrait and `where` equality constraints `S: Sequence<Elem = Int>`, bounds `where S::Elem: Clone`, `<T as Trait>::Assoc` disambiguation); associated constants and `const fn` (`const N: Int = ...;`, usable in expressions, contracts, and `Array<T, Self::N>` sizes); parameterized-trait multi-impl coherence (unification-based overlap check, `<T as Trait<In>>::method` / `<T as Trait<In>>::Out` projections, extended orphan rule); and non-borrowing Generic Associated Types (`type Wrap<T>`, `type Buf<n>`, `type Slab<a: Alloc>`, enforcing deep `NoRef` until named lifetimes land).
    - **Remaining:** cross-module default bodies for `async fn` trait methods, traits with size parameters, bounded functions as first-class values, and named lifetimes + lending GATs (`ASSOC_TYPES_CONSTS.md` Phases 10–11).
24. Generic validation of bounded functions, and the list facts on the traits
    Two steps that belong together. (a) A function with bounds is validated once, against the contracts of the traits, instead of for each type (done for validation, through the traits' stubs `Tr for $Self::g`; what remains is the executor and native code, which still use step 21's copies): a call of a trait's function on a type parameter (`size(s)` for `S: Sequence<Elem = Int>`) is a placeholder `<S as Sequence>::size(s)` whose promises are the trait's elaborated contracts; the call sites substitute the placeholder with the function of the type they give (`MirMono` already finds the types of a call), and the executor dispatches the placeholder on the value. That lets a function with a type parameter of its own call one with bounds, makes the body unable to use more than the bounds say, and lets a bounded function be in an impl or a value. (b) The proof engine's facts about lists (`size(push(l, x)) = size(l) + 1`, `get(set(l, i, x), i) = x`, the frame of `pop`) are the `forall` facts of the contracts of `Sequence` and `Growable`, instantiated for calls of the trait's functions, so the builtin overloads of the checker and the engine's list knowledge go and a list is a library type in the validator as it is in native code.  The MIR would need the bounds of a function (`fnBounds`) and which parameter of a trait function is `Self` (`progTraitFns`).
    To do: refuse redefining the compiler libraries' traits. A body validated once, generically, is sound for its copies only because what a copy runs for a call through a bound meets the library trait's contract: the copy step compares words inline for `Eq`, copies words, addresses, functions and tuples as they are for `Clone`, and uses the builtin `size` and `get` of a list, an array and a Box of an array for `Sequence`. A program's own trait of the same name, or its own impl of `Eq` or `Clone` for a primitive or a library type, can promise something those do not give, and its copies are no longer validated to catch it. So a program must not declare a trait named like a library trait (`Eq`, `Clone`, `Sequence`, `Growable`, ...) nor implement the built-in `Eq` or `Clone` for a primitive or a library type; LANGUAGE.md's "declare a trait `Clone` (or `Eq`) of its own" and the tests that do so change with it.
25. Raw pointers, with manual allocation and drop (done: POINTERS.md, Status)
    Today ownership is implicit: the ownership pass (`insertOwnership`, `lib/mir/ownership/`) decides every `Move`, `CopyOf` and `Drop` of a value that `needsDrop`, and a program cannot say where a value is freed or point at one without owning it. The design is `POINTERS.md`. A pointer is two values: an address `Addr<T>`, a runtime word that can be aliased, offset, kept anywhere and passed to C, and a permission `Block<T>`, a ghost linear value that `Addr::alloc(n)` returns with it and that every operation on memory needs (`Addr::get(p, i, b)`, `write`, `take`, `dropValue`, `dropRange`, `resize`, `free`). The permission names its memory (`base(b)`, so the address given must be its own) and says what the memory holds as two ghost arrays indexed from 0 (`filled(b, i)`, `at(b, i)`), so a write is `set` and what the validator knows of arrays carries over, with no heap model. It is linear, so two permissions never overlap and nothing has to prove that addresses differ, and a block knows its allocation (`origin`, `whole`) so that `Block::split` and `Block::join` cannot free memory twice. Bounds, reads of written slots only, no use after free, no double free and no element lost when a block is freed are then proved in ordinary code, which needs no mark: what is unsafe is an assumption (`assume e;`, `Block::assumeRaw(p, n)`, the contract of an `extern fn`), and `tersus assumptions` lists them. It needs tuples (an operation gives an address or a value and a permission), linear types (step 27), ghost locals, parameters and fields (erased after validation), and a layout in bytes (an 8-bit `Byte` and `Bool`, the fixed-width integers `I8` to `U32`, and C's rules for structs), and it comes with `Uninit<T>`, a slot that may hold nothing, for collections that need no addresses. The first users are `Buffer<T>` and `examples/vec.tersus`, written on an address and a permission and not on `Box<Array<T>>`. Built (POINTERS.md, Status): tuples (`TupleN` structs of the language), `Addr<T>` and `Block<T>` with every operation of the table and `Block::split`, `join`, `cast` and `assume`, the ghost functions (and `count(b)`, which `free` asks to be 0), the linear check of permissions in `MirMoves`, their erasure after validation (`lib/mir/erase/erase.tersus`), the freestanding runtime (`tersus_addr_alloc`, `tersus_addr_resize`, `tersus_addr_free`), `assume e;` and `tersus assumptions`, and `examples/addresses.tersus` (a buffer, a `Vec<T>`, a buffer split between two functions and a list in an arena). Also built for it: `linear struct` and `linear enum` (what step 27 describes, with the check of moves), `Uninit<T>` and `replace`, `extern fn`, the fixed-width integers `I8` to `U32`, and the layout in bytes (C's rules for structs, a `U32` tag for an enum, 1-byte `Byte` and `Bool`). `List<T, A>` (`lib/std/core/types.tersus` with storage helpers in `lib/std/core/storage.tersus`) is an address and a permission with the invariant of a `Vec`, proved with the contracts of the operations on memory. A user-defined drop (step 26) is built too: `impl Drop for T` with `fn drop(self: Self) -> Int`, with which a type that holds a permission is freed where it goes out of scope instead of being linear (`examples/drops.tersus`). And `Box<T, A>` on an address (step 29): `Box<T, A>` in `lib/std/core/types.tersus` is one slot at an address with a drop and `Deref` impl.
26. User defined drops (done: POINTERS.md, Status 9)
    `impl Drop for T { fn drop(self: &mut Self) ... }`, a trait that the ownership pass calls where it now emits a `Drop` of a struct, and the way a type that holds a raw pointer (step 25) frees it. What it takes: the ownership pass asks "does the type have a drop, or hold something that does" in `needsDrop` (a struct with a drop is never plain, whatever its fields are) and emits a call of the impl's function before the fields are dropped, in the order of the fields; `Drop` of a moved-from value is not emitted, which needs drop flags in the MIR for a value that is moved in one branch and not the other (today the ownership pass inserts a `Move` and a `Drop` per path and needs none); a copy of a type with a drop is its `Clone` or an error (`Clone` and `Copy` exist, and a type is not Copy unless it says so), since a bitwise copy would free twice; a drop may not fail or end late (it is a function that ends, which the termination checks already say, and its contract is that it frees what the value owns); and the validator needs the drop to be a call it sees, because what a program proves about a value must not depend on a free that happens at the end of a block. `Box<T>` and lists keep their drops in the runtime until the library versions of step 25 replace them. Built (POINTERS.md, Status 9): the drop takes `Self` rather than `&mut Self`, so that it can use the permission it holds, and the runtime frees what the fields own after it; a value is taken apart without its drop by `T { f: x, ... } = v;`, a type with a drop is not linear and not copied, and a value that was taken apart is told by the bytes that were cleared, and a local that was moved from is not dropped at all (the ownership pass works that out from the flow of the program, with a flag local for a value that is moved on one path and not another), and any non-`Copy`, non-`linear` struct or enum may implement `Drop` without needing a `Block<T>` permission; `Box<T>` and lists are freed by drops of the library (`examples/drops.tersus`)
27. Linear types
    (Copies are explicit now: a value that is not Copy is moved, `clone(x)` is a copy, and `MirMoves` follows the places that are moved out along every path and reports a use of one, which is the half of this step that tells a value that was moved from one that was not. What is left is the rule that a linear value has to be moved on every path, the obligations of `DROPS.md`, Part 2.)
    A value that must be used exactly once: a `linear struct` (or a `linear` mark on a type) that cannot be dropped without being consumed, copied or ignored, and is passed on, returned or consumed by a function that takes it by value. It is the guarantee that a handle (a file, a lock, a pointer from step 25, an in-flight request, a value that has to be closed) is not forgotten, and the other half of step 26: a drop is the implicit use of a value at the end of its scope, and a linear value has none, so the checker reports a linear local that is still alive at a `Return` or at the end of a block (`x is linear and is not used`), and a use after the use (`x was moved`). The checker needs the flow the ownership pass has (which locals are live at each point of a block; the ownership pass has it for lists), so it is written over the MIR and its basic blocks and not over the statements, and a branch has to use the value on every path or on none, a loop body may not consume a value of the loop that it did not make, and a function that may not end (`~`) is allowed to leave one, since it never reaches the end. The validator gains a small fact: a linear value is used once, so what a contract says of it before the use cannot be said after, which the rename to a new value (`x2 = close(x)`) already gives. Affine (at most once) is the same check without the leftover rule and is the first step; `linear` adds the leftover rule, and a type with a drop is affine
28. Preparing for async / await
    The foundational types design is in `ASYNC.md` (step 28a built: `std::task` and `std::future` with `Poll<T>`, sealed `Waker`, `Context`, `Future`, `Ready<T>`, `Pending<T>`, `PollFn<T, F>`, `pollOnce`, and parking `blockOn` over `std::sync::park` + `std::atomic`). Full coroutine lowering (`async fn` / `.await`, step 28b–e) is not yet built. What is true of the MIR is that it suits it: a function is a map of basic blocks that end in a terminator, so a suspension point is a `Call` that may not return at once, and the frame (the locals, `fnBorrowed`, the slots `alloca`ed in the entry block) can be turned into a state that the function keeps while it waits, as Rust's generators are. The steps that prepare for it, none of which needs `async` in the syntax: (a) a trait `Future` with a `poll` (or a `Task`/`Waker` pair) that an `impl` can give, so a runtime is a library; (b) lowering a function with suspension points to a state machine in the MIR (`MirCoroutine`, after validation and before ownership, like `MirLists`), with the locals alive across a suspension as fields of the state; (c) the rules that make that safe, which are exactly the ones of steps 25 to 27: a borrow (`&T`, which only a parameter has today) may not be held across a suspension unless the state owns what it borrows, a raw pointer in the state is the program's responsibility and a linear value in the state must be used when the future is dropped or cancelled (so a drop of a future is a cancellation, and runs the drops of the locals alive at its suspension point); (d) what the validator proves across a suspension: the facts of a local survive it, the facts about anything shared do not, and a contract of an `async` function is about the value it finally gives; and (e) the termination checks: a loop that awaits is not a loop that shrinks, so `shrinks` needs a reading for it (or `~`) and a call of `await` in a function that has to end is allowed only on a future that is known to. Strings, input and output (step 20) give a program something to wait for, so they come first, and the order of this block is 25 (pointers), 26 (drops), 27 (linear types), then 28 on top of them
29. `Box` defined in Tersus, and no special cases left in the compiler (in native code, done: POINTERS.md, Status 10; the deref and the traits of a list are done, POINTERS.md, Status 11; the types themselves are structs of the library now, and what is left is their operations and proof facts)
    After steps 25 and 26 a `Box<T>` is a raw pointer that owns room for one `T` and frees it in its drop, so it can be a library struct (`struct Box<T> { addr: Addr<T>, ghost blk: Block<T> }` with `impl Drop`, `new`, `unbox`, and the deref the language gives every smart pointer; `POINTERS.md`, The library on top) the way `StdList<T>` is already. What the compiler does for `Box` by name today, which has to become the library's or a general rule: `TBox` in `Type` and `MakeBox` and `Unbox` in the MIR; reads of a field, `match` and the builtins of arrays through a Box "transparently" (the checker looks through it, `Box::unbox`), which becomes a deref rule that any type with a `Deref` impl gets; the check that a recursive type has a `Box` in its recursion (`checkFinite`), which becomes "a recursive type goes through a type of known size, such as a pointer" and is asked of `Addr<T>` and not of a name; the fat `Box<Array<T, ?>>` (two words, kind 7 in the runtime, `Unsize`, `NewBoxed`, `Array::boxed`, `Array::empty`), which becomes a `Buffer<T>` with a length (`POINTERS.md`) and its coercion from a `Box<Array<T, N>>`; and the runtime's clone, free, compare and print of a Box by descriptor, which become the impl's `Clone` and `Drop` and the derived equality and printing of a struct. The same pass over the rest of the list of things the compiler knows by name: `List<T>` as a builtin type (`TList`, `ListOp`, the overloads of `size`, `get`, `set`, `push`, `first`, `last` and `pop` in `StdLib`, and the proof engine's list facts: steps 7(c) and 24; `MirLists` and `Variants.tagged == 2` for printing a `StdList` stop being needed when `List` is a library struct of the prelude); `Array<T, N>` (`TArrayOf`, `NewArray`, `ArrayFrom` and the `#[...]` literal), which stays a builtin of the language as the inline array and is the one type the library cannot make; the traits that `traitArguments` gives lists, arrays and Boxes by name (`Sequence`, `Growable`), which become impls in the prelude; the methods of `listMethod` and `sequenceFunction`, which become the general call of an impl's function; the reserved names (`StdList`, `stdList...`) that stop a program from using the library's; and the builtin names that a program cannot define (`size`, `first`, ... and `pop`). The test of being done is that the compiler's source mentions no library type by name (`Box`, `List`, `StdList`, `Vec`) except where a language item is declared (`#[lang = "box"]`, for the allocator, deref and the unsizing coercion that no library can write), and that `lib/` and `examples/vec.tersus` are the only places those types are defined. The order is: pointers and drops (25, 26), the proof facts on the traits (24), `List` as a prelude struct (the case where nothing is lost: it already is one natively), then `Box`, and last the language items that are left. Built (POINTERS.md, Status 10–12): `List<T, A>` and `Box<T, A>` are ordinary structs in `lib/std/core/types.tersus` (`@lang("list_literal") @model(sequence)` and `@lang("box") @model(box)`) with `@model(...)` storage helpers in `lib/std/core/storage.tersus` (`std::core::storage`), `Deref`/`DerefMut` look-through, and `Sequence`/`Growable` traits in `lib/std/ops/ops.tersus` (see `POINTERS.md`, Status 12).
30. Less C: the runtime written in Tersus
    `LlvmRuntime` is about 260 lines of C that the emitted IR calls, and everything in it is either something Tersus will be able to say once steps 20 and 25 to 29 are done, or one of a few things only the operating system can do. The pieces, with what replaces each: (a) `tersus_drop`, `tersus_clone` and `tersus_print`, which walk a `Type` descriptor at run time, become code made per type (equality is done: `=` is the trait `Eq`, whose impls are Tersus, and `tersus_equal` is gone): the ownership pass and a derive step emit a `Drop`, `Clone` and `Display` impl for each struct, enum and array in the program (the same monomorphization `MirMono` does for generics), and the descriptor tables (`Type`, `Variants`, `ArrayInfo`, `KIND_*`) and the `tagged == 2` case for `StdList` disappear; (b) `tersus_box_new` and `tersus_box_free`, `allocate`, `release` and `reallocate` become the library `Box` and list of steps 25 and 29, on a raw pointer, over two or three built-ins for memory (`alloc`, `realloc` and `free`, which the emitter turns into calls of the system's allocator, or `mmap` and `munmap` if the program is to link nothing); (c) `TERSUS_CHECK`, the checking allocator that the tests build with (live-block count, `0xDD` fill, double-free and leak reports), becomes a debug allocator in Tersus that a program or a test selects, and valgrind stays as the second opinion; (d) `fail`, `tersus_overflow` and the exit status become `exit(code)` and `write(fd, ptr, n)` as the only two system calls the language knows by name (`writeByte` and `readByte` of step 20 are the first of them, one byte on the standard output and one from the standard input), and the message is a string constant of step 20; (e) `main` and the printing of the return value become a library function (`fn main_result<T: Display>(x: T)`) that the emitter calls from `@main`. What stays outside Tersus at the end is the part that talks to the system: the entry point and the symbols `alloc`, `realloc`, `free`, `exit` and `write` (an `extern fn` declaration that the emitter turns into an LLVM `declare`, whose contract is an assumption that `tersus assumptions` lists (`POINTERS.md`), linked against libc, or inline assembly for a freestanding build), and the LLVM IR itself. The order is: the derived impls (a), which need only step 26 and not strings; then the allocator and the library `Box` (b, c), which need 25 and 29; then (d) and (e) with step 20; and the test that it is done is that `LlvmRuntime.hs` holds only the declarations of the system functions and `tersus build` needs no C compiler for the runtime, only for the link. `TestNative` and the heap model of `TestOwnership` are the oracle throughout: each piece is moved over while the old C is still there to compare with. Done so far: of (a), drops, copies and printing are code made per type, and no value is walked by a descriptor at run time: the emitter makes a `drop$T` function for each type that owns something, a `print$T` function for each type it holds, and a copy of a value is the `Clone` impl of its type called (a copy the compiler makes for its own reasons is that impl too, which is taken to be a value made of copies of its parts, as the impl for `impl Clone for T { };` is; a copy inside the impl of the type itself is the made `clone$T` function, which copies the words and then what the fields or elements hold, as the runtime's `tersus_clone` did), and the runtime has none of `tersus_drop`, `tersus_clone` or `tersus_print`, and no descriptor tables; of (b): a Box and a list are allocated, grown and freed by `std::core` (`lib/std/core/types.tersus` and `lib/std/core/storage.tersus`, on `Addr::alloc`, `resize` and `free`) and freed by their drops, so the runtime has no Box of its own.
31. The lowering from the MIR to LLVM IR written in Tersus
    The plan, with measurements and the slices, is in `STEP31.md`; this is the description it started from.
    The lowering to LLVM IR turns the owned MIR into the text of a `.ll` file, and it is the part of the compiler that is closest to being a plain program over a data structure: a tree in, text out. Writing it in Tersus is the first step of the compiler writing itself, and it is a good test of the language because it is large, has no I/O except reading the MIR and writing the IR, and had an oracle (the Haskell emitter it was ported from) to differ against while it was written. What it needs from the language, so what has to be done first: strings and a growable text buffer, and input and output of text (step 20); enums with data for the MIR (`Program`, `Function`, `BasicBlock`, `Statement`, `Rvalue`, `Type` are all enums and structs, which the language has) and `match` over them, which it has; a map from names and locals to numbers and to types (an ordered map or a hash map as a library over `List` and the traits of steps 22 and 24; today only lists and arrays exist); lists of lists and of structs that own lists (done); recursion over trees (done, with `Box`); and a validator that is fast enough to prove a program of this size, since every function of it goes through the validator (the symbolic executor in `lib/validation/` is the part likely to need work first, as its reasoning is quadratic in the facts of a path). The MIR has to reach the program as data: either `tersus mir --data` prints it in a stable text form (an S-expression, or the `Pretty` form made parseable) that the Tersus emitter reads, or the Haskell side is kept for the front end and hands the MIR over as a value of the same types, which is the later form once the front end is also in Tersus. The steps: (a) fix the serialization of the MIR and a reader and writer of it on both sides, with a test that `read . print = id` for every example (done: `MirData`, `tersus mir --data`, `TestMirData` for the Haskell side, and `lib/mir/mir_reader/mir_reader.tersus`, the types of the MIR and a reader and writer in Tersus that read the data of every example, itself included, and write it again, `TestMirReader`; (b) is begun: `lib/mir/emit/emit.tersus` has the declarations, the descriptors of the types and the entry point, and the code of the functions that make words (operands, arithmetic with its overflow checks, the terminators and calls); now all of the IR, for every example and native-test program, `TestMirEmit`; and the wire-in and the bootstrap of (c) and (d), `Bootstrap`, `TestBootstrap`: done); (b) write `emit.tersus` function by function in the order of the Haskell emitter it replaced (types and descriptors, the entry and `main`, statements, rvalues, terminators, calls), each with the Haskell function it replaces as the oracle: for every example and every program in `TestNative`, the Tersus emitter must give byte-for-byte the IR of the Haskell one; (c) (done: `tersus build`, `llvm` and `run` use it) run the Haskell front end and the Tersus emitter together as `tersus build` with a flag, so that the emitter is compiled by the existing path (the Tersus emitter is itself a Tersus program, built by the Haskell emitter: stage 0); (d) (done: originally `bootstrap/emitter.ll`, now combined into the unified `tersus.ll` seed pinned by `bootstrap/tersus.sha256`) bootstrap: the stage 0 build of the emitter compiles the emitter again (stage 1), and stage 1 must give the same IR for the emitter and for every example as stage 0, which is the fixpoint test and the proof that nothing in the emitter depends on the Haskell one; and (e) (done: `LlvmEmit` is deleted, the tests stand on the emitter in Tersus — `TestNative` builds and runs its IR against the executor, `TestBootstrap` checks the stage 0/stage 1 fixpoint, and `TestMirEmit` runs every mode of it on every program) delete `LlvmEmit` and keep it only in the history. Steps 30 and 31 meet: the emitter is also where the per-type derived impls of step 30 (a) are best made, as MIR-to-MIR passes (the ownership pass and `MirMono` are in the same position and are the next to move, after this one, if the aim is a compiler written in Tersus)
32. Allocators chosen by the code that calls (done: `ALLOCATORS.md`, Status)
    The design is `ALLOCATORS.md`. Region parameters (`a: Alloc`), `Block<T, a>`, `with a { ... }` scoped allocator blocks, trait supertraits (`BulkFree: Allocator`), generic trait methods (`Allocator::alloc<T>`/`resize<T>`/`free<T>`), `System`/`Arena`/`Checked`/`Fixed<cap>` (`lib/std/alloc/alloc.tersus`), region erasure before validation, `MirMono` specialization by allocator kind with hidden `&K` handles (and `System` erased directly to `Addr::alloc`/`resize`/`free`), `BulkFree` drop elision, and `tersus sig <file> <function>` are implemented and tested in `tests/corpus/allocators.tests` and `examples/arena.tersus`.
33. Replacing all Haskell with a fully Tersus native implementation (done: `REPLACING_HASKELL.md`)
    All Haskell source files and `MirEval` are retired. The compiler driver (`compiler/`), parser (`lib/parser/`), elaborator and MIR lowerer (`lib/elaborate/`), validator (`lib/validation/`), and all 21 MIR modules (`lib/mir/`, including `encode/`, `validationmono/`, `moves/`, `verify/`, `erase/`, `ownership/`, `mono/`, `opt/`, `link/`, `reachability/`, and `emit/`, with `lib/mir/lists/` deleted in favor of `std::core::storage`) are self-hosted in Tersus and cold-bootstrapped from `bootstrap/tersus.sha256` and `bootstrap/runtime.sha256`.
34. What equality in proofs means (done: `LANGUAGE.md`, Equality)
    Separated validator value identity (`===` / `!==`, allowed in proofs and `define` over any non-function, non-`Uninit`, non-permission type) from trait `Eq` (`=` / `!=`, denoting `Eq::eq` / `!Eq::eq` in both code and proofs). `std::eq` strengthens `Eq` to require verified equivalence laws (reflexivity/contrapositive on `eq`, plus checked `ghost fn eqSym` and `ghost fn eqTrans`) and adds `@lang("exact_eq") trait ExactEq: Eq` (re-exported from `std::prelude`), which certifies `return === (self === other)` via auto-derivation on empty `impl Eq` or a mandatory ghost checker on same-module manual/bounded `impl ExactEq`. `Str<'a>` satisfies `ExactEq`, while `F32`, `F64`, `CowStr<'a>`, `HashMap`, `HashSet`, and `BitSet` implement non-structural `Eq` (`RawF32`/`RawF64` do not implement `Eq`); primitive words and `ExactEq` types lower `=`/`!=` directly to value identity. `std::ops::Hash` is strengthened to `trait Hash: Eq` with checked `ghost fn hashEq` proving `a = b => Hash::hash(a) = Hash::hash(b)` for all `Hash` impls (including `Str<'a>`, `CowStr<'a>`, and compositional tuples). Remaining follow-ups: re-examining `Box<T>` unboxing/equality, cross-module/mutual derived `ExactEq`, and optional `exists` evaluation. (Both `HashMap<K: Hash, V>` (with zero-`Clone` `insert`/`insertIfAbsent`) and `HashSet<K: Hash>` (with zero-`Clone` `insert`) prove zero-`forall` lookup-completeness and pure O(N) `Eq` on top of the shared `std::table::TableCore`.)
18. Validate calls of function values (done)
    Function values are thin pointers. Converting a named function proves it meets the target `fn` type's contract; an indirect call uses only that type's requires and ensures. An uncontracted pointer promises only the result type. `TestNative` validates `functionPrograms` before comparing native and interpreted runs. See [Function values](LANGUAGE.md#function-values) for the supported clauses and effects.
20. Strings, and input and output
    Done: strings (LANGUAGE.md, Strings; a literal can be written in a proof, and `concat` promises its bytes), output (Output, with `writeError` for the standard error), input from the standard input (Input), the command-line arguments (Arguments), files (Files) and formatting (Format: `"x = {}".format(x)`, a variadic method of `String` over the trait `Format`, which `Int`, `Byte`, `Bool` and `String` implement). A literal is a `String` of UTF-8 bytes, a library struct over a `List<Byte>` (`lib/std/string/string.tersus`) that implements `Sequence<Elem = Byte>` and `Growable` and has `concat`, the readers and writers, so native code and the validator needed nothing new for strings. Everything that touches the world is a few primitives that are `ListOp`s of the MIR: `writeByte` and `writeError`, `readByte`, `argCount` and `argByte`, and `pathByte`, `fileLoad`, `fileByte`, `storeByte` and `fileStore` (a path is built a byte at a time and a whole file is loaded or stored), with the C runtime calling `putchar`, `getchar`, `argv` and `fopen`, and the interpreter threading the input, the path and the files through its monad (`MirEval.runProgramEnv`: `RunEnv` is what it is run in, `Outcome` what it did, including the files written, which the CLI writes when the program has ended). The validator knows only the range of what the reading ones give (`Mir.readersOfInput`, `FnInfo.fnReads`: a function that reads is not a function of its arguments, and a proof may not call one). The type `Byte` (LANGUAGE.md, Bytes: `TByte`, `toByte(x)` and `toInt(b)`, the range of every `Byte` known to the validator) is what a string is made of, and a number written out is a `Byte` where one is wanted (`coerce` in `lib/elaborate/`). What is left of the step, each a design of its own: what the later bytes of a `concat` are without naming the element (the engine does not match `size(a) + j` with a constant index, and a `forall` over a range that is not `0..n` was not preserved by `push`), printing a returned `String` as text, appending to a file, streams and directories, the environment, `write(fd, ptr, n)` and `read` as the only system calls (step 30), and what the validator says of an effect (today it says nothing: a program that fails does not take back what it wrote, the proofs cannot mention what was written or read, and two reads are two unrelated values)
23. Sizes, `Box`, and the data model without implicit heap values (the plan for arrays; DATA_MODEL.md, Sizes and Box)
    `Array<T, N>` (LANGUAGE.md, Arrays) is held inline with a constant size, and holds any value that has a size. The design agreed for the rest: a type has *size parameters* (`Array<T, n>`, and a user type may declare one, `struct Packet<T, n: Int> { ... }`), each a constant, a variable of generic code, or `?` (which may be left out: `Array<T>` is `Array<T, ?>`). A type with a `?` is unsized and is only used behind a pointer, and a pointer to a type carries the values of its `?` parameters in hidden words: `Box<Array<T>>` is a pointer and a length, `Box<Array<T, 3>>` a thin pointer. `Box<T>` is the owning handle (heap ownership is not in `Array`), `&T` a borrowed one later. A pointer to `S<c>` converts to a pointer to `S<?>` by storing the constant in the hidden word. A struct or an enum is an ordinary inline value of the words of its fields (an enum a tag and its largest variant), copied by value, and a recursive type holds its recursion in a `Box`; a list stays the one implicitly heap-allocated type until it is rebuilt as a struct of a `Box<Array<T>>` and a count. The steps, in order:
    1. Size arguments in types, with `?` and its omission (done: `TArrayOf element Size`; an unsized array is refused as a value, and is used behind a `Box`)
    2. Words per type: structs, enums and arrays inline wherever they are made and as fields and list elements, and ownership that asks "does it need to be dropped" and not "is it on the heap" (done: `slotsOf` gives the words of a type; a struct is its fields' words and an enum a tag word and the widest variant, held in the frame, in a field or in a list and copied by value; `needsDrop` says which values own a list or a `Box`, which are then moved, copied and dropped like a list was, with the words cleared when moved from; the runtime walks every value by its descriptor and the words in place)
    3. Thin `Box<T>` with explicit allocation (`Box::new`), transparent to field reads, `match` and the builtins on arrays, and the check that a recursive type has a `Box` in its recursion (done for structs and enums: `TBox`, `Box::new`, `Box::unbox`, `MakeBox` and `Unbox` in the MIR, `checkFinite`; a Box is transparent in values, and natively it is a pointer to room on the heap for the words of what it holds; a Box of any other sized type and the builtins on a Box of an array came with step 4)
    4. Unsized types: `?` behind a pointer, the hidden words, `Array::boxed(n, x)` for a size known only when the program runs, and the unsizing conversion (done: `Box<T>` holds any type that has a size; `Box<Array<T, ?>>` carries its length (in native code it is a `StdList`, the address, the length and the room, freed by its drop); `Array::boxed`, the `Unsize` rvalue that the checker writes where a `Box<Array<T, N>>` is given to a `Box<Array<T>>`, and `size`, `get`, `first`, `last` and `set` looking through a Box of an array)
    5. Size parameters for functions and user types: `fn dot<n>(a: Array<Int, n>, b: Array<Int, n>)` validated once with a symbolic `n` and compiled once per constant, and `struct Packet<T, n: Int>` that is fat behind a `Box` for free (a size parameter may be `?` only in the last field, so the offsets before it are constants). Done for functions (`Size` has `SizeParam`, the checker's own unknown `SizeVar`, and a function with sizes has the type `TForall`; a call instantiates the sizes by unification and writes them as its last arguments; `fnSizeParams` marks them in the MIR; `MirMono` makes a copy per list of constants for native code); user types: a struct with sizes (`struct Packet<n>`) is a struct of its own for each list of sizes, which the type carries structurally (`TNamed` with its `Arg`s; `instanceName` renders one only where a name is needed, and nothing reads a name back; the checker declares one the first time it is looked at, `TcState.tcGenerics` has the declarations, `Mir.completeInstances` declares those the program mentions, and `MirMono` renames them with the sizes put in); enums, impls, `?` and type parameters wait
    6. Borrowed `&T`, for parameters only, so a read-only function costs no copy (done: `TRef`, which only a parameter of a function has, is its type in the function and cannot be assigned there; `fnBorrowed` marks the parameters in the MIR, the ownership pass lends them without a move or a clone and clones what the function takes of one, and native code reads the caller's words where they are)
    7. `List<T>` rebuilt on `Box<Array<T>>`, with `first`, `last`, `get` and `set` as functions of a trait that arrays and lists implement instead of the overload of the checker. In order: (a) arrays of any element type (done: `arrayElement`; an element that owns something is cloned into each slot by `array(n, x)`, dropped when `set` replaces it, and moved, cloned and freed with the array; a literal `#[...]` is still Int, Bool and arrays of them), (b) type parameters for functions and structs, monomorphized like the sizes (done for functions and structs: `TParam`, a capital name between the `<>` of a `fn`, `TForall` with the sizes and the types, `Signature` and `Function.fnTypeParams`; the checker instantiates them with new unknowns that the arguments decide, and `MirMono` makes a copy for each list of types by matching the types of the parameters with those of the arguments and of the result; a struct with types and sizes is a struct of its own for each list of them, which the type carries structurally (`Arg` in `TNamed`; `instanceName` renders a name only where one is needed), so `Vec<List<Int>, 3>` is declared like `Packet<4>` and renamed by `MirMono` in each copy), (c) the rebuilt list and the trait (done: `Vec<T>` and the traits `Sequence<E>` and `Growable<E>` as a library, see LANGUAGE.md, and one function over any of them with a bound, step 21; and `List<T, A>` is a library struct in `lib/std/core/types.tersus` backed by `@model(...)` storage helpers in `lib/std/core/storage.tersus` (`std::core::storage`), lowered directly during elaboration without a separate `MirLists` pass).

Running (from this (tersus/) directory):
    0. ./tersus run examples/basics.tersus
    1. ./tersus check <file>
    2. ./tersus mir <file>
    3. ./tersus owned <file>
       ./tersus mir --ghost-data <file>
    4. ./tersus llvm <file>
Tests:
    0. ./tersus test tests/corpus
Examples:
    0. See examples/README.md; `./tersus test tests/corpus/examples.tests` checks the programs in examples/ (`examples/max_flow.tersus` is checked by `tests/integration/check_max_flow_certificate.sh`)

Notes:
- Input validation statements form the function's contract
  - Similar to swapping out a function with the same signature for eval,
  should be able to swap out a function with the same input and output
  validation statements
    
