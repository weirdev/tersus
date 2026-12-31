# Property tests in Tersus

`std::property` runs a Boolean check on seeded inputs. It needs neither a test
framework nor a special runner. From `tersus/`, run the library tests and the
model examples together:

```sh
./tersus test tests/corpus/property.tests tests/integration/property_models.tersus
```

## A failing check

This program deliberately rejects lists containing a number greater than four.

```tersus
import std::property { Property };
import std::sys::linux { sysExit };

run = Property::new(2, 32);
result = run.lists(8, fn(xs: &List<I64>) -> Bool {
    for i in 0..size(xs) { if get(xs, i) >= 5 { return false; }; };
    return true;
});
if let Option::Some { value: failure } = result {
    d = "underFive: {}\n".format(failure.describe()).printError();
    return sysExit(1);
};
return 0;
```

The first list has eight elements. The diagnostic is
`underFive: seed=2 index=0 caseSeed=2 minimal=[5]`. The runner returns
`Option::None` on success or the first `Failure` on failure. A `.tersus`
integration test must exit nonzero to fail `tersus test`: returning an integer
just prints it. A `run-eq` corpus case can instead return a Boolean and expect
`true`.

To replay just the failing case, replace `Property::new(seed, cases)` with
`Property::replay(caseSeed)` and keep the same generator arguments and check.
This runs the original input and shrinks again. `index` is zero-based within
the run, so it becomes zero on replay. Keep the minimal example as a direct
regression test if the generator or test later changes.

## Inputs and models

- `run.integers(fn(x: I64) => ...)` mixes signed 64-bit draws with small
  numbers, zero, ±1 and signed 32- and 64-bit endpoints.
- `run.lists(maxLen, fn(xs: &List<I64>) => ...)` favors lengths 0, 1,
  `maxLen - 1` and `maxLen`, and samples interior lengths too. A zero bound
  always produces an empty list.
- `run.operations(maxLen, kinds, fn(ops: &List<Op>) => ...)` generates an
  ordered trace. Import `Op` from `std::property`. Each step has `kind` in
  `0..kinds` and a signed `value`. Give each kind a meaning, create fresh
  implementation and model state **inside** the callback, and compare after
  every step. Handle operations that no longer make sense after deletion,
  for example by treating a pop on an empty stack as a no-op.

`cases` and `kinds` must be positive; `maxLen` must be nonnegative. Use an
inline closure for list and operation callbacks, e.g.
`fn(ops: &List<Op>) -> Bool ~ => allocatorModel(ops)` for a `~` helper.
For direct draws, `Generator::new(seed)` provides `integer()`, `integers(maxLen)`
and `operations(maxLen, kinds)`. There is no clock or global random state.

[The model tests](integration/property_models.tersus) compare a HashMap with
per-key history, two sorts with element ranks, and `Checked` allocations with
expected counts, sizes and contents. They also compare an async waiter queue
with a FIFO and cancel pending channel sends and receives before and after
notification. Two wake counters check that a notified waiter hands off to its
successor on cancellation. The checks use manual polling, not scheduler timing.

## What shrinks

The runner deletes contiguous chunks down to individual elements or whole
operations. It tries zero for each remaining number, then bisects toward zero
while retaining a failing endpoint. It repeats until neither deletion nor
field reduction makes progress. This is a local minimum, not an exhaustive
search over all failing inputs. `failure.minimal` is a `List<Op>`: a scalar
has one entry and ordinary integers use only `value`. A trace prints as
`[(kind, value), ...]`.

Return `false` for a mismatch. A trap, process exit or nonterminating check
cannot be shrunk. A callback that uses external state or timing may not replay.
