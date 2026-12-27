# `std::testing`

Import the helpers in a test program and call them as statements:

```tersus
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
borrow their arguments. `expectEqual` and `expectNotEqual` take values by
value and use `Eq`, including user implementations.

Run each test in its own process. `fail("reason");` writes `FAIL: reason`
to stderr and exits **1**. `skip("reason");` writes `SKIP: reason` and exits
**77**. Each message ends in a newline. A failed expectation calls `fail`.
Both exits flush the standard streams and end the entire process immediately,
without running pending drops. Read the executable's status, not a printed
return value or a compiler command's status.
