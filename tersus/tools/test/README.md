# Running tests in parallel

`tersus test` runs a serial suite inside the compiler. Add `-j N` (1–64) to split
work between persistent compiler processes. `-j 1` uses the same supervisor with
one worker. For example, from `tersus/`:

```sh
./tersus test -j 4 --timeout-ms 60000 --slowest 5 tests/corpus
./tersus test --failed tests/corpus
./tersus test --list --integration --filter worker_wire
./tersus test -j 2 --repeat 3 --shuffle 42 tests/corpus/arrays.tests
```

The advanced options compile and run `tools/testrun.tersus` with the current
compiler and installed standard library. They need Linux `/usr/bin/setsid` and
Bash 4.1+ for [worker group cleanup](workers/README.md). Only integration suites require `/usr/bin/python3` and the
repository integration scripts. `-j` counts lanes, not threads inside each
compiler. Set `TERSUS_VAL_WORKERS=1` when several compiler processes share a
small machine. A selected integration command retains its CI worker count.

* A standalone `.tersus` test must exit successfully and either produce no
  stdout or end stdout with a line of `0`. Use stderr for logs. Ordinary
  integer returns print their value; a printed `7` is a failure, even though
  the executable exits successfully. The integration manifest declares the
  return convention separately for each suite.
* `--corpus` selects the default compiler corpus. `--unit` discovers named
  declarations in `tests/unit` or the supplied files and directories, without
  running a file's top-level entry point. `--integration` selects the
  [manifest](../../scripts/run_integration.py) by `integration::<name>`.
  `--all` runs all three repository suites. Only `--unit` accepts paths alongside a suite switch. Suite
  commands own their package roots and build flags; custom compiler options
  apply to native test inputs, not to manifest entries.
* `--list`, `--filter`, `--exact`, `--skip`, `--allow-empty` and `--shard k/n`
  use [the same identities](../../tests/FORMAT.md#discovery-and-selection) as
  the serial runner. Selection never renumbers a shard. With `--shuffle SEED`
  (0–999999999), use the same seed on every shard. `--repeat N` (1–10000)
  replays the same order with new workers. Completion order between lanes can
  differ. The native suites finish before the integration lanes start.
* `--timeout-ms N` limits the time a worker may go without a verdict, including
  startup for its first case. Without it there is no deadline. On timeout the
  supervisor stops that worker's process group. A signal or timeout is a failed
  case, never an expected rejection. The next batch resumes after that case;
  an invalid response or setup error stops the run with status 2.
* `--failed` intersects the current selection with failed IDs from the last
  completed nonempty run. Reuse the same paths or suite switches. History is
  local to the repository root and cache directory. Concurrent runs sharing a
  cache use the last completed write; CI jobs needing separate histories should
  use their own `--cache-dir`. Listing does not change history.
* `--format text` is the default. `--slowest N` includes the slowest cases in
  text output. `--format jsonl` (also `json`) writes one object per verdict;
  `--format junit` emits XML. [Report details](reports/README.md).

## Timing-based sharding

```sh
./tersus test -j 4 --format jsonl tests/corpus > timings.jsonl
python3 scripts/test_weights.py < timings.jsonl > durations.tsv
./tersus test --list --weights durations.tsv --shard 1/4 tests/corpus
```

Give every runner the same weights file. `--weights` assigns the longest cases
first to the least loaded shard, then balances its lanes. Without weights, shard
assignment is round-robin. See [the scheduling rules](schedule/README.md).

### CI corpus experiment

By default each of the seven runners runs four of the 28 round-robin shards
(`k`, `k+7`, `k+14`, `k+21`). To try weighting, put `ci-weighted-corpus` on the
PR before its next synchronize or reopen event. Adding the label alone does
not trigger CI. Removing `codex-precheck` also starts a weighted run if
`ci-weighted-corpus` is still present. All seven jobs use the same event's labels.
To reproduce runner `k` locally, add `--list` to the final command to inspect
its IDs or run it as written to execute them:

```bash
set -eo pipefail
k=1  # 1 through 7
./tersus check examples/hello.tersus
./tersus test --list tests/corpus | python3 scripts/ci_weights.py > corpus.tsv
TERSUS_VAL_WORKERS=1 ./tersus test --shard "$k/7" -j 4 --weights corpus.tsv tests/corpus
```

The script assigns relative costs, not milliseconds. We used one Linux run of
`219308c2` (7,144 passes, 12 lanes, one validation worker per lane). To refresh
the table, collect a green JSONL run with those settings, check one result per
listed ID, and group by path before the first `::`. For each file with at least
five cases, round its mean `elapsedMs` divided by the overall mean to the nearest
integer. Keep values above one. New cases inherit their file's weight; unlisted
files cost one. Never use runner-local timing files to partition the same run.

On the **previous nine-runner layout**, replaying the original timings gave a
slowest lane of 176.3 s weighted versus 177.1 s round-robin. The weighted
result got worse on all five held-out replays (181.8 s average). Each replay
shuffled case indices with `random.Random(seed)` for seeds 0–4, split them
into five folds by position modulo five, and predicted each fold's weights
from the other four. The experiment also builds a supervisor on each runner
and changes which cases share a verdict cache. These simulated lane totals
are not measured CI times or estimates for the new seven-runner layout.
