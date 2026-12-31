# Source fixtures and doctests

Put the test directives before the first line of code, among blank lines and
`//` comments. The runner compiles the original source, comments included.
For example, `type.tersus` checks a type error and its complete diagnostic:

```tersus
// test: check-fail
// error: expected I64, got Bool
// stderr: snapshot
fn wrong() -> I64 { return true; };
return wrong();
```

| `// test:` kind | Required expectation |
| --- | --- |
| `check-pass` | None |
| `parse-fail`, `check-fail`, `proof-fail`, `build-fail`, `run-trap` | One `// error:` with a specific diagnostic substring from that phase |
| `run-exit` | One `// exit:` with a decimal status from 1 to 255 |
| `run-eq` | One or more `// stdout:` lines or a `// stdout-exact:` tail |

Each `// stdout:` contributes its payload and a newline. `// stdout-exact:`
adds a final payload with **no** newline; use it alone with no payload to assert
empty output. One space immediately after the colon is a separator. Remaining
spaces, blank lines and backslashes are literal. Include any printed return
value. Use the [byte-counted format](../../tests/FORMAT.md) for arbitrary
binary output, packages, arguments or input files.

## Markdown

Opt in on the opening fence, not inside the example. This is a runnable test:

```tersus test:run-eq
// stdout: hello
// stdout: 42
"hello\n".print();
return 6 * 7;
```

Use `tersus test:<kind>` on a backtick or tilde fence (at least three marks,
up to three leading spaces, no tabs in the indentation). Backtick fences
cannot have backticks in the text after the opening marks. The closing fence
uses the same mark at least as many times. Ordinary fences, including plain
`tersus`, are inert. The fixture name is `path:opening-line`, counting from 1.
The source is exactly the bytes between the fence lines; there is no wrapper
or hidden setup.
A malformed annotated block fails the file rather than running a partial list.

## Snapshots

`// stderr: snapshot` adds an exact comparison to the inline `// error:`;
it never replaces that check. `type.tersus` uses `type.stderr`, and a block
opening at line 8 of `guide.md` uses `guide.md:8.stderr`. Only single CRLF
line endings become LF. Locations, numbers, blank lines, trailing spaces,
repeated CRs and the presence or absence of the final newline matter. The
snapshot holds the matched diagnostic, not a newline added by the CLI.

A missing or changed file fails the test. The diff shows the first differing
line and byte (both 1-based), then expected `-` and actual `+` lines. To
create or update a snapshot, explicitly pass `--bless` on the intended path,
e.g. `./tersus test --bless tests/fixtures/source/examples/type.tersus`.
Review the reported paths and the resulting diff. The library writes atomically
only after the phase and inline expectation match. A failed verdict, a symlink
or an unreadable snapshot is never a reason to overwrite it.

## Runner contract and library tests

Import `compiler::fixtures`. `loadFixtures(&path)` reads a file;
`parseFixtures(&path, &text)` parses in memory. Both return `ParsedFixtures`.
Check `ok` before using `fixtures`. An unannotated `.tersus` returns an empty
list so the runner can handle ordinary integration programs as before; an
unannotated `.md` has no tests. Run each `Fixture.test` as a
`compiler::testrunner::TestCase`. Pass its **actual** `StatusOut` to
`finishFixture(&fixture, &verdict, bless)`; the runner must check the failure
phase and put the full matched diagnostic in `verdict.value`. Report the
returned `error` on failure and print nonempty success `value` for each write.

From `tersus/`:

```sh
./tersus --package-root compiler="$PWD/compiler" --freestanding-checked run tests/fixtures/source/fixtures_test.tersus
./tersus test tests/fixtures/source/examples
```

The first command tests parsing and snapshot I/O with controlled verdicts in
a fresh temporary directory. The second exercises the integrated runner.
