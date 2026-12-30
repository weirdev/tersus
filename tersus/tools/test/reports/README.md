# Test reports and failure history

Import `testrun::reports { TestResult, report, failedIds, saveFailures }` with
`--package-root testrun=$PWD/tools/test` from `tersus/`.

`report(&results, &format, slowest)` writes to stdout in input order. It returns
0 for an empty run or only `pass`/`skip`, 1 for any other result, and 2 for an
unsupported format or a reported stdout write/flush error. A closed reader
may instead terminate the process with SIGPIPE (shell status 141). Neither
failure replaces the previous failure history. In an executable, pass the
code to `std::process::exit`; a plain top-level return appends it to stdout.

- `text` prints status, name, milliseconds, nonempty diagnostics and rerun
  commands, then totals. A positive `slowest` shows up to that many non-skipped
  results, longest first, with ties in input order.
- `jsonl` (`json` is identical) writes one object per result with no footer:
  `{"name":"suite::case","status":"fail","elapsedMs":42,"detail":"expected 3, got 4","rerun":"run suite::case"}`.
- `junit` writes one XML suite. Times are in seconds. `fail` maps to `failure`;
  `timeout`, `crash` and `error` map to `error` with the status as its type.
  Rerun commands appear in `system-out`.

Reports preserve valid UTF-8. Invalid bytes appear as `\xhh`, as do forbidden
XML characters (one escape per byte) and ASCII controls in text, except for
line breaks in diagnostics. JSON strings preserve controls using JSON escapes.

`saveFailures(&path, &results)` atomically replaces the file with one nonempty
ID per LF-terminated line, in first-failure order. It ignores passes and skips,
collapses repeated failures, and clears stale history on a clean run. It returns
false for IDs containing CR or LF, empty IDs, or write errors. `failedIds(&path)`
returns the original ID bytes, without trimming, and accepts a missing final LF.
Unreadable files, duplicates, empty lines and CR are errors; an empty file is a
successful empty list.

Run `python3 tests/integration/test_reports.py ./tersus` from `tersus/` to
check and build the native fixture and verify its stdout, exit codes and files.
