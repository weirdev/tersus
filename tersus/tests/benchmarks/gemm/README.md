# Flat-list FP64 matrix multiply

Run from `tersus/` on Linux x86-64 with the usual compiler and verified seeds,
Clang with LLD, Python 3.10+ and `rustc` (1.70+). No crates are needed.

```sh
python3 -B tests/benchmarks/gemm/bench.py ./tersus --save-ir /tmp/gemm.ir
python3 -B tests/benchmarks/gemm/bench.py ./tersus --time --cpu 2 > timings.json
```

The first command is the smoke test. Both programs use the same seeded
inputs, flat storage, 32-element tiles and separate FP64 multiply and add.
Keep the range guards in `gemm.tersus`, including those inside `kk`. The
point is to measure what the compiler can do with ordinary checked source.
The harness builds Rust and Tersus at native `-O3` with ThinLTO and builds
Tersus once more with its default settings. It checks every cell and the
result digest at 32, 64 and 96 against an independent integer dot product.

CI runs `python3 -B scripts/run_integration.py --compiler ./tersus gemm_smoke`.
It checks both Tersus builds against the same oracle and tests the IR checker
on fixed inputs. It needs neither Rust nor timing on a shared runner. The
standalone command above requires Rust and inspects the real native link.

Smoke runs are unpinned. `--time` adds 1024 and 1536. Choose an available
logical CPU; the default is the first allowed CPU. The harness checks the
effective CPU mask before and after timing and refuses to publish timings
if pinning was ignored. After one warmup it alternates run order for
nine trials (`--trials N`), checks every digest, and reports individual wall
and kernel times plus median kernel times in nanoseconds. Only the kernel
timer excludes setup and output. `--control PATH` includes an existing
executable with the same size, seed and `audit`/`time` arguments. There is
no inferred control time or speed threshold. Use the same machine, core,
toolchains and workload for comparisons.

The IR report comes from the native Tersus link immediately after LLVM loop
vectorization. It traces a store back to the old value at that address plus
the product of two loads indexed by `kk`. `--require-fast-loop` requires a
packed update without a range guard in the loop or a pointer-overlap check
inside it or on the path selecting it. A nested vector loop's backedge and
constant branches aren't range guards.
A separate guarded fallback may remain. This is an opt-in regression check,
not an expectation that today's compiler removes those guards. If LLVM
changes loop shape or dump format, inspect `--save-ir` before interpreting
a failure. An unrecognized loop fails rather than counting as a clean one.
