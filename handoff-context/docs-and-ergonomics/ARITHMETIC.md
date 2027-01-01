# Integer arithmetic plan: implemented on MT-576

Goal: let a programmer write the calculation at its intended width without giving up compile-time overflow checks. The examples and executable rules are in `tersus/LANGUAGE.md` on the archived arithmetic branch. There is no separate `wide<T>` operation.

## Semantics to preserve

1. Give all 12 integer kinds typed `MIN` and `MAX`, and an `Int`-valued `BITS`. Make `std::word` limit functions prove their actual return values. On this base `Int` aliases `I64` and `Byte` aliases `U8`. Do not introduce dependencies on independent spelling or indexing migrations.
2. An integer `as` converts a computed value and proves it fits the destination. It never truncates. `(a + b) as I128` must prove the original addition; `(a as I128) + b` may use a wider addition. Apply range checks to explicit proof casts and termination measures too.
3. Convert implicitly only if the entire source range fits the target, regardless of local facts. Join mixed integer operands symmetrically: `I32 + U32` uses `I64`; signed and `U128` have no common runtime type. Prefer fixed width for equal-range mixed size/fixed operands. Do not convert a borrowed place, whole collection, float, inferred generic binding or named constant as though it were a contextual integer literal.
4. Let a declared local, assignment, concrete parameter or return type guide checked arithmetic, including unary minus. Inferred locals, calls, explicit casts, wrapping, saturating, bitwise and shift operations retain their evaluation boundaries. At `x = 255u8`, `let a: U16 = x + 1` gives 256 and `let b: U16 = x +% 1` gives 0.
5. Expand `T::fits(e)` into two mathematical bounds without converting `e`. Respect shadowing and associated function collisions. Check numeric operands before generic wrappers can hide unsupported types. `define` and `affirm` must agree about kinds at bounded calls. Ordinary proof intermediates stay mathematical. No implicit assertion of a nonzero divisor.
6. Report operation, width and required bound or divisor in ordinary failures. `proof explain` also gives known and required bounds where available. Keep source locations distinct from function declarations and do not change proof verdicts.
7. Provide opt-in `std::num`: checked addition, subtraction, multiplication and floor division on all 12 kinds plus 86 fallible narrowing/sign conversions, each returning an `Option`. Prove payload and failure conditions. For `q = floor(c/d)` check the divisor sign, exact dividend and both factors. Equality at a strict threshold depends on the remainder. Guard replay of both division and remainder until the denominator is provably nonzero. For counted loops, propose accumulator bounds from the start and increment ranges, then verify entry and backedges. Failed candidates are not assumptions.
8. Use these rules in runnable examples, corpus copies and guides. See [WRITING.md](WRITING.md). Full-width constant literals, comparisons and casts work, but folding 128-bit arithmetic outside the evaluator's signed `Int` range is still unsupported. Reject it rather than truncating.

## Implementation map (relative to `tersus/`)

- `lib/elaborate/{arithkind,integerlimits,calls,expr,exprnumeric,exprmethods,proofs,consteval}.tersus`: kind joins, casts, context and proof typing. `lib/elaborate/lower/lowerexpr.tersus` keeps literal kinds during generic specialization. `lib/parser/syntax/` handles limit and predicate syntax.
- `lib/std/{word/word,num/num}.tersus` and `compiler/{pipeline,stdcache,stddeps/index}.tersus`: exact contracts, checked APIs and keeping opt-in primitive methods out of unrelated compilations.
- `lib/validation/{validation,loopInference,flow,saturation}.tersus` and `lib/mir/encode/{quantifiers,calls,loops}.tersus`: product bounds, accumulator candidates, guarded implications and termination measures.
- `lib/mir/encode/{notes,sites,scalarblocks}.tersus`, `lib/validation/inspect/driver.tersus` and `compiler/validate.tersus`: refusal and proof-helper diagnostics.
- `lib/mir/emit/{functions,loops}.tersus`: keep eligible immutable by-value integers in SSA, respecting assignment, borrow, slot-call and drop exclusions. `lib/data/intrinsics/intrinsics.tersus` and `lib/mir/encode/specs.tersus` share parameter metadata. These changes kept the final bootstrap within the original budgets.

## Verification to repeat

From `tersus/` on the ported branch, run the changed corpus suites, all 16 corpus shards (`./tersus test --shard k/16 tests/corpus` with k from 1 to 16), `./tersus --freestanding-checked test --unit`, and all buckets listed by `python3 scripts/run_integration.py --list`. Include `counted_loops`, `mir_passes_and_cli_p2` and `proof_helper`. Run the guides and source comparisons in [WRITING.md](WRITING.md).

The new suites are `accumulator_inference`, `checked_integer_api`, `const_numeric_casts`, `integer_cast_backend`, `integer_limits`, `product_threshold`, `proof_numeric_casts` and `widening` under `tests/corpus/`. Also run `bytes`, `checked_arith`, `examples`, `integers`, `interner_multimap` and `strings`. For an independent matrix, enumerate all source/destination pairs from signed and unsigned 8/16/32/64/128 and size types. Compute range containment with arbitrary precision, test both overlap endpoints in native code, and require rejections for unproved narrowing and impossible joins.

The [independent matrix generator](matrix.py) takes a new output directory as its only argument. Run `python3 matrix.py NEW_OUTPUT_DIRECTORY`, then supply the five generated `.tests` files to the arithmetic compiler's `test` command. The generator uses the names and diagnostic fragments from the archived revision.

Initial results: 9,493 corpus cases, 8 checked unit cases, all 10 integration buckets, 426 targeted cases, 398 independently generated matrix cases and 302 guide/example cases passed. Counts overlap. `validate-self` returned `02c3da12fba8413d`. Compiler and runtime T2 matched T3 byte for byte. The old compiler emitted a 59,827,386-byte intermediate frontend above the 59,663,974-byte ceiling. The converged frontend was 58,999,515 bytes. No budgets were raised.

Repeat changed-file formatting, `perf_guard.py lint --strict-base` with the new base, `check-ir`, `check-alloc` and the four-worker `ab` benchmark on matched CPUs. The initial validator driver measured 41.29 s before and 40.53 s after, peak RSS +0.5%. The emitter had only 90 memcpy sites of headroom and validation elaboration only about 0.9 MiB of allocation headroom. Recheck rather than assuming the new base fits.
