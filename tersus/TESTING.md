# `std::testing`

Import the helpers in a test program and call them as statements:

```tersus test:run-eq
// stdout-exact:
import std::testing { expect, expectEqual, expectNotEqual, expectOk, expectSome };

fn sample() -> Int ~ {
    expect(3 > 2);
    expectEqual(42, 6 * 7);
    expectNotEqual(0, 42);
    let result: Result<Int, Int> = Result::Ok { value: 42 };
    expectOk(&result);
    let item: Option<Int> = Option::Some { value: 42 };
    expectSome(&item);
    return 0;
};
sample();
```

These are runtime checks. A successful check returns `0` and prints nothing.
It does not prove the condition. For example, `expectSome(&item);` does not
justify `item.unwrap()`. Use `match` or `if item is Option::Some` when you
need the payload. `expectOk`, `expectErr`, `expectSome` and `expectNone`
borrow their arguments. `expectEqual` and `expectNotEqual` borrow both
operands and use `Eq`, including user implementations. You can keep using
both values after the check without cloning them.

Run each test in its own process. `fail("reason");` writes `FAIL: reason`
to stderr and exits **1**. `skip("reason");` writes `SKIP: reason` and exits
**77**. Each message ends in a newline. A failed expectation calls `fail`.
Both exits flush the standard streams and end the entire process immediately,
without running pending drops. Read the executable's status, not a printed
return value or a compiler command's status. In this revision `tersus test`
counts any nonzero `.tersus` or `run-eq` exit as failure, including 77.
A `run-exit` case checks the exact decimal status in `EXPECT` and can require
an additional `STDERR` substring. For example, check status `77` and `SKIP:`
to test the skip helper itself.

## Comparing text, slices and floats

```tersus test:run-eq
// stdout-exact:
import std::testing { expectEqualStrings, expectEqualSlices, expectApprox };

text = String::fromStr("hello");
expectEqualStrings("hello", text.asStr());
a = [1, 2];
b = [1, 2, 3];
expectEqualSlices(a.asSlice(), b.asSlice().sub(0, 2));
expectApprox(1.0, 0.75, 0.25);
```

Pass the expected value first. The string check compares `Str` byte by byte
and reports the first differing offset and decimal byte values. The slice
check compares borrowed elements with `Eq` and reports the first differing
index and both lengths. For a prefix, both checks report the first missing
position and both lengths. Positions start at zero.

`expectApprox` accepts an inclusive absolute `F64` tolerance. The tolerance
must be finite and nonnegative. An infinity only matches itself.

## Temporary directories

```tersus test:run-eq
// stdout-exact:
import std::testing { tempDir, expectOk, fail };
import std::fs { writeStr };

created = tempDir();
if created is Result::Ok {
    dir = created.unwrap();
    path = "{}/input".format(dir.path().asStr());
    written = writeStr(path.asStr(), "fixture");
    expectOk(&written);
} else {
    fail("could not create fixture directory");
};
```

`tempDir()` returns `Result<TempDir, IoError>`. It creates a new directory
under `/tmp` with mode 0700 (subject to umask) and retries name collisions.
`dir.path()` borrows its path. Keep the owner in scope while using it. Do
not rename, remove or replace the root: cleanup uses its original path and
would remove a replacement. When the owner drops in the creating process,
`TempDir` recursively removes the tree without following symlinks. A forked
child does not remove its parent's fixture. Cleanup errors fail the test.
Immediate process exits, including `fail` and `skip`, bypass cleanup.

## Checking allocations

```tersus test:run-eq
// stdout-exact:
import std::testing { Checked, StatsAlloc, expectEqual, expectNoLeaks, expectAllocationCount, expectAllocationBudget };

ck = Checked::new();
with ck {
    box = Box::new(41);
    expectEqual(41, Box::unbox(box));
};
expectNoLeaks(&ck);

stats = StatsAlloc::new();
with stats {
    box = Box::new(42);
    expectEqual(42, Box::unbox(box));
};
expectAllocationCount(&stats, 1);
expectAllocationBudget(&stats, 2);
```

`Checked` and `StatsAlloc` are re-exports from `std::alloc`. Check for leaks
after the region's owners have dropped. `Checked` also checks on drop.
`allocationCount(&stats)` counts calls to allocate **and** resize through
that instance, excluding frees. `expectAllocationCount` checks the exact
count; `expectAllocationBudget` checks an inclusive upper bound. Use a fresh
instance to isolate an operation. The budget is a check, not a memory cap.

## Injecting allocation failures

```tersus test:run-eq
// stdout-exact:
import std::testing { FailingAllocator, expect, expectEqual, fail };

allocator = FailingAllocator::new(1);
owned = allocator.tryAlloc(8);
if owned is Option::Some {
    buffer = owned.unwrap();
    expect(!allocator.tryResize(&mut buffer, 64));
    expectEqual(8, buffer.size());
    expect(allocator.tryResize(&mut buffer, 64));
} else {
    fail("first allocation failed");
};
```

`FailingAllocator::new(index)` fails exactly the zero-based attempt named
by `index`. A negative index disables injection. Each instance counts its
own `tryAlloc` and `tryResize` calls, including failed attempts. `attempts()`
reads the count. For a custom fallible operation, `shouldFail()` consumes
one attempt and returns whether to take its failure path.

`tryAlloc(bytes)` returns `Option<TestBuffer>`. `tryResize` returns false
on failure, leaving the buffer intact. Both operations also propagate real
allocation failures. `TestBuffer` frees its storage on drop. Its `address()`
is a raw byte address, invalid after a successful resize or drop. The storage
starts uninitialized.

This is an explicit adapter for fallible system allocations. It doesn't
intercept `with` regions or change `Allocator.alloc`, which must return a
whole block or terminate the process.
