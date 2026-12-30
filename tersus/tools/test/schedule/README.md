# Scheduling tests

`import testrun::schedule { schedule, loadWeights };` with
`--package-root testrun="$PWD/tools/test"` from `tersus/`.

`schedule(&ids, &weights, jobs, seed, shard, shards)` returns one list of
zero-based **input indexes** per worker, including empty lanes. Pass positive
`jobs` and `1 <= shard <= shards` (use `1, 1` for a local run). The caller
validates these arguments; invalid dimensions return no lanes. Give every shard
the same ordered unique IDs, seed and weights. Worker counts can differ between
shards without changing membership.

* A negative seed keeps input order. Any other seed, including zero, applies
  Fisher–Yates with SplitMix64 **before** partitioning.
* With an empty map, position `i` goes to shard `1 + i % shards`, then to
  lane `(i / shards) % jobs`. Without shuffling, this preserves corpus shard
  membership and round-robins the selected tests across workers.
* With weights, the scheduler sorts longest first, breaking ties in input or
  shuffled order. Each test goes to the shard with the smallest assigned total,
  breaking ties by lower shard number. Only the requested shard's tests go
  through the same rule again for lanes. Missing and zero times cost 1 ms, so
  newly added and sub-millisecond tests spread across idle workers. IDs absent
  from the inventory have no effect. Filtered tests still count when assigning shards. The stable merge sort and two min-heaps take
  O(n log n + jobs) time and O(n + jobs) space, plus ID hashing.

## Generate a weights file

Capture `--format jsonl` results, then run:

```sh
python3 scripts/test_weights.py < results.jsonl > weights.tsv
```

Use the same file on every shard. The developer script reads `name`, `status`
and integer `elapsedMs` from each result, skips `skip` records and averages
repeats per name (rounded up). It sorts by name so file order doesn't depend
on which run finished first. It is not needed to run the supervisor.

`loadWeights(&path)` accepts up to 64 MiB of `milliseconds<TAB>id` records
(LF or CRLF, final newline optional). Milliseconds are unsigned decimal digits
in the range 0 through 9223372036854775807. Only the first tab separates fields;
the rest of the nonempty ID, including spaces and tabs, is literal. Blank lines,
embedded carriage returns, malformed values and duplicate IDs are errors, not
partial results. An empty file selects unweighted scheduling.

## Run the tests

```sh
./tersus --package-root testrun="$PWD/tools/test" --freestanding-checked run tests/integration/test_schedule.tersus
python3 tests/integration/test_weights.py
```

The native test returns `0` on success. It checks exact schedules, malformed
files and partition coverage, including 7,100 tests across 16 shards.
