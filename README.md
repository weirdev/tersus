# Tersus

Tersus is an imperative language for writing proofs alongside the code they describe. The compiler checks contracts, arithmetic, ownership and termination before running a program. Tersus and its validator are written in Tersus. The language is in alpha.

Start with [Writing Tersus programs and proofs](tersus/WRITING_TERSUS.md). It shows why a caller can fail to prove what looks obvious from a function body, and how to fix the contract.

After [building the compiler](tersus/README.md#build-and-tests) on Linux x86-64:

```sh
cd tersus
./tersus check examples/contracts.tersus
./tersus run examples/contracts.tersus  # 8
./tersus test WRITING_TERSUS.md
```

- [Examples](tersus/examples/README.md) pairs working programs with examples the compiler rejects.
- [Language reference](tersus/LANGUAGE.md) covers syntax, types and validation rules.
- [Debugging proofs](tersus/PROOF_HELPER.md) shows how to inspect a failed check and try an intermediate assertion.
- [Compiler development](tersus/README.md) covers bootstrap, testing and the compiler pipeline.
