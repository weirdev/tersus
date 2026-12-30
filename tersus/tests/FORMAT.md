# `.tests` corpus format

For ordinary text programs, use [source fixtures and Markdown doctests](../compiler/fixtures/README.md).
The runner also discovers `.md` files and runs only explicitly annotated fences.
`--bless` updates selected diagnostic snapshots after the expected stage and message match.
It never updates the byte-framed cases below. Generated rerun commands omit
`--bless`. Global `--no-prelude` and `--package-root` apply to both annotated
fixtures and byte-framed cases; a case can also disable the prelude with `OPT no-prelude`.

A suite is a sequence of cases. Blank lines and `#` comments may appear between
cases. Blob lengths count **bytes**, not characters. Follow each blob with one
newline that is not part of the blob. This lets a source contain `END`, CRLF,
NUL or UTF-8 without escaping.

```
CASE <name>                       one line, free text
KIND <kind>
OPT no-prelude                    optional
OPT arg <n>                       optional, repeatable: a program argument
<n bytes>
EXPECT <n>                        see table below
<n bytes>
STDERR <n>                        optional, run-exit only
<n bytes>
STDIN <n>                         optional
<n bytes>
FILE <relative path> <n>          repeatable (package cases)
<n bytes>
DATA <relative path> <n>          optional, repeatable: a file on disk before the run
<n bytes>
SOURCE <n>                        single-file cases
<n bytes>
END
```

## Discovery and selection

```text
tersus test [--list] [--bless] [--filter TEXT | --exact ID] [--skip TEXT]... [--shard k/n] [--allow-empty] [PATH...]
```

With no paths, `test` reads `tests/corpus` under the Tersus root. Each path
must be a `.tests`, `.tersus` or `.md` file, or a directory with at least one
such file directly inside it. Directory discovery ignores other extensions
and does not recurse. An unannotated `.tersus` runs as an integration program;
an unannotated `.md` contributes no tests. Each Markdown fence marked
`tersus test:<kind>` contributes a separate test. Files are discovered in
sorted absolute path order, cases in file order.
Overlapping inputs (including links to the same file) are errors. Write `./-name`
for a path starting with `-`.

`--list` prints one selected ID per line without building or running tests.
The embedded parser scans `.tersus` declarations without loading imports,
checking proofs or invoking clang. A `.tersus` file's ID is its normalized path
relative to the Tersus root, or its absolute path outside that root. A named
[test declaration](../LANGUAGE.md#tests-in-source-files) appends `::` and its
decoded description. A file with declarations runs those tests instead of its
main program. `--unit` selects only named declarations (default `tests/unit`);
it never runs a plain program. `--all` applies the same rule under `tests/unit`.
Do not mix fixture headers and named declarations in one file; discovery
rejects this combination. A `package.tersus` marker is not a test.
A doctest ID appends `:` and the one-based opening fence line to the Markdown
path, e.g. `tests/fixtures/source/examples/guide.md:8`. Moving the fence changes
that ID and its optional snapshot path. A corpus ID appends `::` and the
literal `CASE` name to the `.tests` path. Split only at the first `::`:
the name may contain `::`, the path portion may not. Names must be nonblank
and unique within a file. Neither part may contain ASCII control characters.
Reordering corpus cases changes shard assignments but not IDs.

Discovery validates every fixture before selection, even with `--list` or
`--exact`. An error substring must be specific (`expected Int, got Bool`,
not just `Type error`). Two fixtures cannot claim the same snapshot, even
if it does not exist yet. For example, a block at `guide.md:8` and a file
named `guide.md:8.tersus` would both write `guide.md:8.stderr`.

- `--bless` creates or updates snapshots only for selected fixtures whose
  phase and inline error match. `--list` never writes snapshots.
- `--shard k/n` uses one-based decimal numbers, `1 <= k <= n` (up to 12 digits
  each). Case index `i`, starting at zero across all inputs, goes to shard
  `1 + i % n` **before** any filters or skips.
- `--filter` matches a corpus case name, a named declaration's description, a
  plain `.tersus` file's absolute path or an absolute Markdown path with
  `:opening-line`. `--exact` compares the whole
  ID from `--list`, not a bare case name. Supply the same input roots or the
  specific file if it's outside the default corpus.
- Each `--skip` excludes IDs containing that text. All matches are literal and
  case sensitive. Only `--skip` may be repeated. Values cannot be empty,
  whitespace only, or start with `-`.
- If nothing matches, the command fails unless you pass `--allow-empty`.
  This flag never excuses a bad option, invalid path, empty suite, malformed
  field encoding, unknown kind, missing entry point, or duplicate name.
  The runner checks those before printing any IDs or running selected cases.
  Discovery and argument errors exit 2;
  a failed test exits 1 and prints its ID and a shell-quoted `[RERUN]` command.
  Run that command in the same working directory. Success exits 0.

For the one-time migration, `python3 scripts/rename_duplicate_cases.py --write`
on the original corpus appended a literal `[kind NN]` to every colliding name,
numbered within each name and kind. These are now ordinary names, not ordinals
computed by the runner. Without `--write` the script checks for duplicates.

## Kinds

| Kind | Required result | `EXPECT` |
|---|---|---|
| `check-pass` | Check, prove and check erasure | Not needed |
| `parse-fail` | Parser rejects the source | Diagnostic substring |
| `check-fail` | Parsing succeeds; resolution, type checking, moves, linking or spawn checks reject it | Diagnostic substring |
| `proof-fail` | Checking succeeds; the proof encoder rejects the program or the validator returns a refusal | Diagnostic substring |
| `build-fail` | Proof succeeds; code generation rejects the program, e.g. a cast at erasure, an implicit copy at ownership or a verifier rejection | Diagnostic substring |
| `run-trap` | The program runs and reports a runtime error (evaluation failure with status 1 or memory check with status 99) | Substring of the final diagnostic line only, excluding the newline |
| `run-exit` | The program runs and exits normally with a specific nonzero status, without a runtime error report | Decimal exit code, 1–255; optional `STDERR` requires a nonblank substring of stderr too |
| `run-eq` | Exit 0 | Exact stdout, including newlines |
| `assumptions-eq` | Render assumptions after linking | Exact output |

Each case needs exactly one recognized `KIND`. Single-file cases require a
`SOURCE` field. Prefix the kind with `pkg-` to use the `FILE` tree instead.
For example, `pkg-assumptions-eq` compares the package's assumptions with
`EXPECT`. The entry is `app/main.tersus`, falling back to `main.tersus`.
Discovery checks these fields and the failure expectations even for unselected
cases. A missing diagnostic or an invalid exit code is a discovery error
(exit 2), not a failed test (exit 1).

## Options

Use `OPT no-prelude` to disable the prelude. `OPT arg` and `STDIN` supply the
program's arguments and input for `run-eq`, `run-trap` and `run-exit`.
Corpus programs run unchecked by default, including in CI. Pass
`--freestanding-checked` before `test` to enable checked execution.

Every corpus program runs in a fresh working directory, including programs
without `DATA`. Each `DATA` blob supplies one file in that directory. Use
relative paths without `..` components for `DATA` and `FILE`. The runner removes
the directory after execution. This isolates relative files between cases;
it isn't a sandbox for arbitrary program I/O. Standalone `.tersus` integration
programs still run in the caller's working directory.

## Migrating negative cases

Replace `run-fail` and `runtime-fail` with the specific kind from the table.
For a normal nonzero exit, move the decimal status from `EXIT` into an `EXPECT`
blob and any expected stderr text from `EXPECT` into `STDERR`. The `EXIT` field
is no longer accepted. For a runtime diagnostic, use `run-trap` instead.
Keep the `CASE` name unchanged, including any historical `[run-fail NN]` suffix.

For compiler errors, choose the first stage that should reject the program.
`check-fail` no longer includes syntax, proof or erasure failures.
The runner stops when the requested compiler stage
succeeds. It cannot pass a case by finding the expected words in another
stage's error. A diagnostic must be nonblank; a bare `Validation failed`,
`Could not prove`, `Parse error` or `Type error` is not enough. Prefer the
actual obligation or the specific type mismatch.

```
CASE false upper bound
KIND proof-fail
EXPECT 22
Could not prove: x < 4
SOURCE 20
x = 5; affirm x < 4;
END
CASE explicit exit
KIND run-exit
EXPECT 2
77
STDERR 4
SKIP
SOURCE 79
import std::process { exit }; "SKIP: no fixture".printError(); return exit(77);
END
```

`intrinsic::trap(101)` and `intrinsic::trap(102)` terminate silently via
`exit_group`; use `run-exit` with `101` or `102`. A signal is not a normal
exit with code `128 + signal`. For diagnostic traps such as integer overflow,
use `run-trap` with `Integer overflow`, not `run-exit` with `1`.

The runner recognizes these exact final stderr lines, terminated by `\n`:

- Exit 1: `Evaluation failed: Integer overflow` or `Evaluation failed: Out of memory`.
- Exit 99: `Memory check failed: ` followed by `buffer overflow`,
  `a value that was freed is grown`,
  `a value is freed twice, or what is freed is not a value`, or
  `<n> values were not freed` (`n` is a positive decimal of up to 12 digits).

The record must start at the beginning of stderr or immediately after `\n`.
If it follows unterminated output such as `progress`, **neither** `run-trap`
nor `run-exit` passes. The exception is a line consisting of `FAIL: ` and an
exit-1 record, which the runner treats as an ordinary `std::testing::fail`
exit. All other normal nonzero exits use `run-exit`. The runner sees only
stderr and the exit status: a program can print an identical line and exit
with the corresponding code, or print just `FAIL: ` before a real overflow.
Those cases are indistinguishable. End progress messages with a newline.

Capture, staging, malformed worker replies, unavailable workers, validator
execution errors, clang/linker failures, executable audit, launch, capture of
output and cleanup errors fail the test. No kind expects a harness failure.
`build-fail` tests compiler refusals, not a broken host toolchain.

## What `run-eq` expects

A freestanding program prints what it wrote, then its return value and a
newline. If it wrote nothing and returned nothing, use `EXPECT 0` with an empty
blob. Return values print as follows:

| value | printed |
|---|---|
| `Int` | the decimal digits (`42`) |
| `Bool` | `true` / `false` |
| list | `[1, 2, 3]` |
| struct with fields | `Name { f: 1, g: true }` (no type arguments) |
| struct without fields | `Name` |
| enum variant with fields | `Enum::Variant { f: 1 }` (no type arguments) |
| enum variant without fields | `Enum::Variant` |
| a string | its struct, e.g. `std$string$string$String { bytes: [97, 98] }` |
| function | `<function>` |

So `EXPECT` for `run-eq` is the whole stdout including that final newline.

## Runner regressions

Run from `tersus/` with a compiler rebuilt from this source:

```sh
python3 scripts/run_integration.py failure_stages failure_workers mir_passes_and_cli_p2
```
