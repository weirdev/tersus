# Writing Tersus programs and proofs

Start with a caller. What should it be able to prove after your function returns? Put that fact in the output contract. The validator checks the body separately. Even if the caller passes a literal, it doesn't get to inspect the body.

Run the commands below from `tersus/` after [building the compiler](README.md#build-and-tests). To run this page's examples, use `./tersus test WRITING_TERSUS.md`.

## Write the promise, then prove it

This function can safely read the first element. Its caller still can't prove what it returned:

```tersus test:proof-fail
// error: y = 3
fn head(xs: &List<Int>) -> Int
    [{ affirm size(xs) > 0; }]
{
    return first(xs);
};
y = head([3, 6]);
affirm y = 3;
```

The first `[{ ... }]` block is the input contract. The caller proves it, and the body can use it. The second block is the output contract. The body proves it on every normal return, and the caller can use it. Use `[{}]` for the first block if you only need the second.

```tersus test:check-pass
fn head(xs: &List<Int>) -> Int
    [{ affirm size(xs) > 0; }]
    [{ affirm return = first(xs); }]
{
    return first(xs);
};
y = head([3, 6]);
affirm y = 3;
```

`&List<Int>` lets `head` read the list without taking ownership. Use `&mut` to update a caller's value, and describe the change with `writes` and `old(...)` (see [updating through a reference](LANGUAGE.md#updating-through-a-reference)). Take a value by ownership when the function needs to keep or consume it. Clone only when two independent runtime values are needed.

## Prove what a write leaves alone

`xs.set(i, v)` updates `xs` in place. The free function is `set(&mut xs, i, v)`. Both return `0`. Don't assign the result back to `xs`. If all you need is the previous value for a proof, use `define` instead of a runtime clone.

```tersus test:check-pass
xs = [10, 20, 30];
define before = xs;
xs.set(2, 99);
affirm get(xs, 2) = 99;
affirm get(xs, 0) = get(before, 0);
```

Change the write and the first assertion to use index `0`. The last assertion is now false: you wrote `99` over `10`. With a variable index `i`, prove `i != 0` before claiming that element zero is unchanged, or handle `i = 0` separately. A bigger search can't prove a claim that fails on a permitted input.

## Turn a postcondition into a loop invariant

To build a list of zeros, start with the promise about the finished list. Replace the final length `n` with the number of elements written so far, `i`. That gives the invariant. The empty prefix satisfies it before the first iteration, and `push` preserves the old prefix and adds one zero.

```tersus test:check-pass
fn zeros(n: Int) -> List<Int>
    [{ affirm n >= 0; }]
    [{ affirm size(return) = n; affirm forall j in 0..n: get(return, j) = 0; }]
{
    let out: List<Int> = [];
    for i in 0..n [{
        affirm size(out) = i;
        affirm forall j in 0..i: get(out, j) = 0;
    }] {
        out.push(0);
    };
    return out;
};
xs = zeros(3);
affirm get(xs, 2) = 0;
```

When updating an existing list, you may need a second `forall`. In [update_list.tersus](examples/update_list.tersus), the suffix `i..size(a)` still matches the input. That's why the next read has the original value. A `continue` must restore the invariant and make progress. A `break` reaches the next statement without proving the loop condition false. See [loop invariants](LANGUAGE.md#loop-invariants) and [termination](LANGUAGE.md#termination).

## Choose the arithmetic you mean

For a sum that must fit, state `affirm Int::fits(a + b);` in the input contract. For a sum that may exceed `Int`, give the calculation a wider result type. For a sum that can fail, import `std::num` and use `a.checkedAdd(b)`. Reserve wrapping and saturating arithmetic for algorithms that actually require those results.

```tersus test:run-eq
// stdout: 18446744073709551615
fn distance(lo: Int, hi: Int) -> I128 {
    return hi - lo;
};
return distance(Int::MIN, Int::MAX);
```

The declared result widens both inputs before the subtraction. Casting the result with `(hi - lo) as I128` would be too late. [Choosing the width of a calculation](LANGUAGE.md#choosing-the-width-of-a-calculation) explains which operations take their width from the destination.

## When a proof fails

For a scratch example, use a temporary directory outside the checkout. Start with `./tersus check /tmp/work.tersus`. For a validation refusal, run `./tersus proof explain /tmp/work.tersus`. Read the first failed goal before changing code.

| Symptom | What to check |
| --- | --- |
| A caller knows too little | Look at the callee's output contract. Prove the missing result there. Don't require the caller to supply the answer. |
| A read or calculation might be invalid | Prove both index bounds, a nonzero divisor, or that the result fits the runtime type. Proof arithmetic is mathematical. Don't change checked `+` to wrapping `+%` just to pass. |
| Two values compare equal but their fields differ | `=` uses `Eq`, which can ignore fields. Use `===` for [proof identity](LANGUAGE.md#equality). A generic `T: Eq` comparison alone doesn't imply identity. |
| A fact disappears across a branch or loop | Check every incoming path. Carry the needed fact in the invariant, or use it before the paths join. For `forall`, name the particular read and prove the guards at that index. |
| The facts are present but the proof is long | Probe a smaller `affirm` near its use. Try `proof suggest` for a checked edit. See [the proof helper](PROOF_HELPER.md) for locations and search budgets. |

Keep the original claim. Don't add `assume`, `axiom`, a narrower input contract, or `~` to silence a refusal. If the specification itself needs to change, show the input that makes it fail and explain the change.

## Check the result

Run `./tersus check /tmp/work.tersus` again at the ordinary budget. A successful probe on one path or a deep proof is not a verdict on the file. Compare `./tersus assumptions /tmp/work.tersus` before and after a proof change. It reports user trust points, not those in the installed standard library.

Run `./tersus test /tmp/work.tersus` for [in-file tests](LANGUAGE.md#tests-in-source-files). Ordinary `check` skips their bodies. Use `proof test` for arbitrary inputs, `reject test` to show a specific bad claim fails at the intended stage, and `test` for behavior at runtime. [counter.tersus](tests/unit/counter.tersus) shows all three.
