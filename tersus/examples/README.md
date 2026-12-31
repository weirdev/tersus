# Tersus Examples

Start with [Writing Tersus programs and proofs](../WRITING_TERSUS.md). From `tersus/`, after [building the compiler](../README.md#build-and-tests):

```sh
./tersus check examples/safe_access.tersus          # OK
./tersus run examples/safe_access.tersus            # 38
./tersus check examples/rejected/unmet_contract.tersus  # expected refusal
./tersus proof explain examples/rejected/unmet_contract.tersus
./tersus assumptions examples/rules.tersus          # names the trusted axiom
```

For a first program, try [functions](functions.tersus) and [contracts](contracts.tersus). For loops, compare [building a new list](build_list.tersus) with [updating an existing one](update_list.tersus). To see why the second invariant matters, check [the version missing a fact about untouched elements](rejected/forall_invariant_gap.tersus).

`./tersus test tests/corpus/examples.tests` runs the [byte-counted cases](../tests/FORMAT.md). These contain copies of the source, not live links to this directory. When changing an example, check the actual file and update its matching case, including the `SOURCE` byte count. Some programs have separate tests, such as the [max-flow certificate check](../tests/integration/check_max_flow_certificate.sh).

## Accepted programs

| File | Shows | Result |
| --- | --- | --- |
| `basics.tersus` | Integer lists, `size`/`first`/`last`, arithmetic and block scope | returns `6` |
| `testing.tersus` | [Runtime expectations](../TESTING.md) on borrowed values, text, floats and an option | succeeds silently |
| `functions.tersus` | Widening before addition, borrowing a nonempty list and exporting exact results | returns `21` |
| `closures.tersus` | Closures: captures copied, borrowed and moved (`move fn`), an updating closure through an `Fn(&mut self)` bound, types taken from the bound, a capture-only contract proved at creation, and a closure called directly | returns `21130122` |
| `stored_callbacks.tersus` | Owned boxed callbacks made from a named function and a capturing closure, stored in a list and a field, and returned from a function | returns `29` |
| `higher_order.tersus` | Higher-order library functions: `map`/`filter`/`fold`/`any`/`all`/`find`/`sortBy` over lists, the `mapArray`/`sortArrayBy`/`foldArray` array forms, and the `hashMap`/`hashSet` `ForEach`/`Fold`/`RetainIf` free functions with closures | returns `187971457` |
| `threads.tersus` | Threads: a sum split across four threads, each part a closure started with `Thread::spawn` and joined | returns `499500` |
| `parallel.tersus` | Structured fork-join concurrency via `std::sync::parallel`: mixed read-only borrowing closure, consuming `move fn` returning a `List<Int>`, named `fn`, and reusable `&w` closure run concurrently on worker OS threads | returns `12768` |
| `concurrency.tersus` | Synchronous concurrency primitives alongside linear `Thread`s: `OnceCell`, bounded `Channel`, `AtomicInt`, `Mutex`, `RwLock`, and `Oneshot` with linear `OneshotTx` | returns `106499` |
| `verified_ledger.tersus` | End-to-end verified payment settlement pipeline exercising all five `CONCURRENCY_PROOFS.md` phases with zero assumptions: linear `ghost` `StageToken`, fractional `Block<Int>` + `ReadSlice<Int>` fee-tier inspection, lock-ordered `OrderedMutex<Account>` + `OrderedRwLock<FeeConfig>` + `Held` across OS threads, `OblOneshot<Int>` + `MustSend<Int>` + `OblDebt` receipt delivery, and `atomic_invariant` lock-free `AuditHandoff` + monotonic `BatchEpoch` bounded progress | returns `700903` |
| `async_verified_ledger.tersus` | End-to-end async verified payment settlement pipeline exercising `std::async` (`AsyncOnceCell`, bounded `AsyncChannel`, `AsyncNotify`, `yieldNow`, `join2`, `select2`, `AsyncOrderedMutex`, `AsyncOrderedRwLock`, `AsyncOblOneshot`, `AsyncOblNotify`) together with `CONCURRENCY_PROOFS.md` Phases 1–5 (`ghost linear` `AsyncStage`, `Held`, `OblDebt`, `MustSend`, `MustSignal`, `atomic_invariant` `AuditHandoff` + `BatchEpoch`) with zero assumptions | returns `1500903` |
| `futures.tersus` | Async foundations (`std::task` and `std::future`): `Poll<T>` (`pollMap`, checked `unwrap`, `unwrapOr`), sealed `Waker` + `Context`, `ready`/`pending`/`pollFn`, a multi-step `Countdown` state machine, a generic `MapFut` combinator, `pollOnce`, and parking `blockOn` | returns `1748` |
| `async_await.tersus` | `async fn` and prefix `await` (step 28b): prefix `await` precedence, `Box<Int>` live across a multi-step `Pending` suspension, nested `async fn`, external `&List<Int>` borrow live across `await` without `Pin`, `while`/`if` with `await`, inherent `impl` `async fn` methods, and direct `.poll(&mut cx)` | returns `1700` |
| `async_contracts.tersus` | Verified async contracts with zero assumptions: polymorphic `BoundedWork` trait `async fn` `requires`/`ensures` (`SpecPred` + `Future::Spec`), two workers strengthening `&Self` postconditions, generic `async fn runPair<A: BoundedWork, B: BoundedWork>` proving the combined two-sided bound, and a composable `AsyncCursor` pipeline over `yieldNow`, `ready`, `join2(readAllAsync, readAllAsync)`, `select2(ready, ready)`, `timeout(dur, readExactAsync)`, and `copyAsync` proving all output bounds statically | returns `1474` |
| `async_file_io.tersus` | Asynchronous file IO via `std::async::fs` and `std::async::io` over `ioThreadPool()`: `writeAtomic`, concurrent positioned `AsyncFile::readAt` via `join2`, `AsyncFileStream` + `copyAsync` into `AsyncCursor`, and clean fd/thread teardown | prints `hello\|world!\|12`, returns `0` |
| `async_file_copy.tersus` | Two workers copy disjoint ranges with positioned I/O and two reusable 64 KiB buffers. A slot accepts only an empty buffer, and checked success contracts tie the read and write counts to the chunk size. The slot’s short CAS-guarded critical section ends before I/O or `await`. The no-argument fixture checks out-of-order completion, cancellation, and partial transfers. To copy a regular file, run `./tersus run examples/async_file_copy.tersus SOURCE NEW_DESTINATION` | fixture prints `ASYNC_FILE_COPY_OK`, returns `0` |
| `booleans.tersus` | `true`/`false` literals and relations such as `x < 6` producing booleans | returns `true` |
| `proofs.tersus` | `affirm`, `define`, and the `eval`, `eqToGtZero`, and `eqToLtPlus1` rewrites | validates |
| `rewrites.tersus` | The primitive `refl` and `evalAll` rewrites | validates |
| `safe_access.tersus` | A nonempty input makes both reads safe. The contract gives the exact difference in `I128` | returns `38` |
| `contracts.tersus` | An overflow precondition for `add1` and a proof variable exported to the caller | returns `8` |
| `rules.tersus` | A checked `proof` rule and a deliberately false `axiom`. Use `assumptions` to see the trust point | validates |
| `language_ergonomics.tersus` | Expression lists, composable `if`/`match`, typed local shadowing and a single-variant `if let` | returns `17` |
| `let_else.tersus` | Irrefutable `let` tuple/struct patterns and `let ... else` early-return matching | returns `42` |
| `while_let.tersus` | Verified `while let` pattern loop with pre-condition invariant, `shrinks` measure, and nested destructuring | returns `18` |
| `scalar_patterns.tersus` | `Bool` and `Int` literal patterns and half-open `a..b` `Int` range patterns in `match` and `let ... else` with validator-proved bounds | returns `58` |
| `or_patterns.tersus` | Nested or-patterns (`\|`) with per-alternative commit and shared body across `match`, irrefutable `let`, `let ... else`, and verified `while let` | returns `52` |
| `sequence_patterns.tersus` | Sequence patterns (`[]`, `[a, b, c]`, `[first, ..rest, last]`) over `Array`, `Slice`, and `List` with zero-clone borrows and proved bounds | returns `54` |
| `match_guards.tersus` | Read-only `match` arm guards (`if`) with validator-proved branch facts, non-consuming peeks before moving owned `Box`/`Drop` values, and PAT-8 or-pattern fallthrough to the next arm | returns `77` |
| `byte_range_patterns.tersus` | Inclusive range patterns (`..=`) and exhaustive `Byte`, `I8`, and `U64` literal/range patterns with validator-proved bounds and `const fn` evaluation | returns `72` |
| `str_patterns.tersus` | `Str<'a>` and owned `String` literal patterns (empty, UTF-8, long `.rodata` literals, `Box<String>` deref, `\|`, `if` guards, `const fn`, and validator-proved length/byte facts) | returns `182` |
| `at_patterns.tersus` | `@` bindings (`name @ Pat`) across `match`, `let`, `let ... else`, `while let`, or-patterns, and read-only guards, with owned `Copy`-inner moves, `&T` views with `from` provenance, `&mut T` mutation, and validator-proved variant/field equalities | returns `106` |
| `const_patterns.tersus` | Named `const` patterns (bare and associated `Type::CONST`) across `Int`, `Bool`, `Byte`, fixed-width ints, and `Str<'static>`, plus `const` range endpoints (`LO..HI`, `LO..=HI`, `0..=MAX`, `LO..`, `..HI`, `..=HI`, `-MAX..=MAX`), exhaustive coverage without `_`, composition with `\|`/`@`/guards/sequences/`if let`/`let ... else`/`while let`, and `const fn` evaluation | returns `131` |
| `branching.tersus` | `if`/`else if`/`else`, and a guard that makes `first` safe for a list only known at runtime | returns `106` |
| `arithmetic.tersus` | Operator precedence, negative literals and floor division with a positive divisor | returns `6` |
| `helper_functions.tersus` | Functions calling other functions, with each call checked against the callee's contract | returns `11` |
| `call_forward.tersus` | A caller uses the contract of a function defined later in the file | returns `42` |
| `mutual_recursion.tersus` | Functions that call each other, each saying what shrinks | returns `2` |
| `recursion.tersus` | Recursive calls on a smaller measure, borrowing a list, and proving which element the caller gets back | returns `26` |
| `termination.tersus` | How code says it ends: `shrinks` on loops and recursive functions (an integer counting down, or a tree losing a field), and `~` for code that is not shown to end, including a call in unreachable code | returns `23` |
| `generic_lists.tersus` | A `List<Bool>` with an elementwise contract and an explicit clone when repeating a row | returns `[[1, 2], [3, 4], [1, 2]]` |
| `structs.tersus` | A `struct` that says it is `Clone` and `Copy`, literals, field reads, `..base` updates with a contract proving the other fields are unchanged, and updating one element of a list of structs | returns `11` |
| `enums.tersus` | An `enum` with variants, `match` as an expression, a contract that demands a variant, a recursive tree that holds its subtrees in a `Box`, and an enum of numbers that is `Copy` | returns `27` |
| `arrays.tersus` | A fixed-length dot product, a `forall` over squares and an in-place update through a borrowed row | returns `42` |
| `borrowing.tersus` | Shared borrows, a `Copy` array and an explicit clone when both the old and new lists are needed | returns `138` |
| `array_owners.tersus` | `Array::filled` clones an owning struct into each slot. Cloning an element or the entire array gives independent lists | returns `207` |
| `generic_structs.tersus` | Moving fields in `swap`, filling a heap slice of `T: Clone`, and borrowing an element with `from h` | returns `2224` |
| `spec_functions.tersus` | A contract that calls functions of the program (`width(r)`, `offset(r, return)`: checked against the input contract of the function and known by its promise), and `struct Interval` with an `invariant` that is proved where an Interval is made and assumed for every Interval a function is given | returns `25070` |
| `text.tersus` | Text helpers of `lib/std/string/string.tersus` and the connectives: `String::fromInt(n)` (an Int as decimal text), `find(b, from)`, `slice(from, to)` and `startsWith(prefix)`, with `&&` guarding the slices (the validator knows the left test when it checks the right one) | writes `width` and `-120`, and returns `504` |
| `format.tersus` | `String.format` and the `Format` trait of `lib/std/string/string.tersus`: `"{} is at {}".format(name, p)` with lent arguments of several types, `{{` and `}}`, a `{}` with no argument left (written as nothing) and an argument left over (not written), `impl Format for Point` written with `formatInto`, a pack forwarded into `format`, and `formatInto` appending to a buffer | writes five lines, and returns `16003` (the bytes written, times 100, plus `p.x`) |
| `upper.tersus` | Input: `readByte()` (the next byte of the standard input, or `-1` at its end) and `String::read(limit)` / `String::readLine(limit)` (a String of up to `limit` bytes; a line without its new line); it writes its input in capitals, with a loop that proves `size(text)` stays the same | returns `0` with no input |
| `hashmap.tersus` | Inserting and replacing word counts, removing an integer key and reading a fallback on a miss | returns `218420` |
| `vec.tersus` | A growable list written in Tersus using the prelude's associated-type `Sequence` (`type Elem;`, `size`, `ghost fn atSpec`, `getRef`, `getMut`, `set`) and `Growable: Sequence` (`push`), with `struct Vec<T>` (`0 <= len <= data.len`, `data.len >= 1` invariant), `impl<T> Sequence for Vec<T>` (`type Elem = T;`, no `Clone` bound) and `impl<T: Clone> Growable for Vec<T>`, `new` and `pop` in `impl<T: Clone> Vec<T>`, and `fn total<S: Sequence<Elem = Int>>` working uniformly across `Vec`, `List`, and `Array` | returns `2476212381` |
| `addresses.tersus` | Memory by hand, proved with no assumption: an address `Addr<T>` and the permission to it `Block<T>` (a ghost value used exactly once). `struct Buffer<T>` (the two together, with the equation as its invariant), `struct Vec<T>` on an address (`Addr::resize` when full, `pop` gives the element back as a tuple, `free` drops what is left with `Addr::dropRange`), a buffer of 6 slots split with `Block::split` between two calls of a function that fills the block it is given and joined again to be freed, and a linked list in one block whose links are slots (an arena, with one `affirm` part way that keeps what `free` needs within reach) | returns `112` |
| `drops.tersus` | A user-defined drop: `struct Vec<T>` on an address with `impl<T> Drop for Vec<T>`, whose `drop` empties the slots with `Addr::dropRange` and frees the memory, so a `Vec` is freed where it goes out of scope and is not linear. `push` and `pop` take the `Vec` apart (`Vec { addr: p, ... } = self;`), which uses it up without its drop; a struct that holds a `Vec` and a list of `Vec`s drop theirs with them | returns `70` |
| `arena.tersus` | Custom allocators, regions, and `with` blocks (`ALLOCATORS.md`): `Arena` (bump allocator with growth and `reset`), `Checked` (leak-checking allocator), `Fixed<64>` (zero-syscall inline stack allocator), `System` (erased to direct `Addr::alloc`/`resize`/`free`), region-polymorphic `Slab<T, a: Alloc>` and functions compiled once per allocator kind, and a recursive function opening a `with` block at each depth | returns `190` |
| `list_methods.tersus` | Appending, reading and removing elements, then replacing an array element and a nested list with `set` | returns `508221` |
| `type_parameters.tersus` | `fn head<T: Clone>(items: &List<T>) -> T`: a function for any type, which the arguments decide, bounded by `Clone` where it copies a value of the type (`clone`, `Array::filled(n, x)`); a type in a result, a `Box` and an array; two types; a type with a size; one native copy for each type | returns `2045` |
| `variadic.tersus` | `fn total<..T: Measure>(args: &..T) -> Int`: a function of any number of arguments of any types that meet a bound, with `size(args)`, `get(args, i)`, loops over the pack, a `forall` contract over it, a branch on `size(args)` that a copy for no arguments drops, and recursion that forwards `slice(args, 1, size(args))` | returns `60815` |
| `array_sizes.tersus` | `dot<n>` borrows two arrays of the same length. `ones` returns an array of that length, and `cells` multiplies the dimensions of a grid | returns `42` |
| `sized_structs.tersus` | `struct Packet<n>`: a struct for each size, written `Packet<3>`; a field that uses the size or holds another struct of it; a function with sizes over any of them; a struct update with `..base` | returns `71` |
| `box_array.tersus` | A heap slice with a runtime length. The input contract bounds the largest square stored by `set` | returns `34` |
| `array_data.tersus` | Borrowing a struct or enum that contains an array and updating a list of arrays | returns `45` |
| `strings.tersus` | UTF-8 byte indexing on a borrowed `Str`, extending an owned `String`, and a generic byte sum with a proved bound | returns `980` |
| `traits.tersus` | A `trait` with contracts, `impl`s for an enum and a struct, `Self`, and the three ways to call a function of a type (`Shape::unit()`, `s.sides()` and `Measure::sides(s)`); an impl that asks for less and promises more than its trait | returns `55` |
| `files.tersus` | Files with `std::fs`: `readToString(path, limit)` and `writeStr(path, s)`, each a `Result` with an `IoError`; copies `in.txt` to `out.txt` in capitals, writing nothing when `in.txt` cannot be read | returns the size of the copy, or `-1` when `in.txt` cannot be read (as in the tests, which run it in a directory without one) |
| `args.tersus` | Arguments: `argCount()`, `argByte(i, j)` (or -1) and `String::arg(i, limit)`, with a loop over the arguments that ends because the count is not negative (`shrinks n - i`); writes each argument on a line and returns how many there are | returns `0` with no arguments (`tersus run args.tersus one two` writes `one` and `two`) |
| `bytes.tersus` | Widening `Byte` channels before adding them, and a clamp with a proof for each case | returns `275020` |
| `hello.tersus` | Output: `writeByte(b)` (the `Byte` `b` written to the standard output, and `b` as its value; a number written out is a `Byte` where one is wanted), `print()` on a String (writes its bytes and gives how many), and a call that is made for what it does as a statement of its own; what is written comes first and the returned value after it | writes `Hello, café!`, `ok`, and returns `14` |
| `linked_list.tersus` | A `wellLinked` predicate states the bounds and agreement of both links. Insertion preserves it even for a one-node ring | returns `9` |
| `stable_marriage.tersus` | Gale-Shapley stable marriage using `pred`, `forall in..where`, and `=>` implications, with an output contract proving agreement and stability (no blocking pair) and termination via `shrinks` | returns `102` |
| `max_flow.tersus` | Edmonds–Karp on a directed multigraph with CSR adjacency lists (`O(V + E)` build and `O(V + E)` residual BFS), an independently checked min-cut certificate, arbitrary-cut optimality (`boundForCut`), completeness (`validEndpoints(g) = true => maxFlow(g) is Option::Some`), and proved parametric `O(V * E)` augmentation and `O(V * E * (V + E))` / `O(V * E^2)` runtime step bounds with zero assumptions | prints `max flow = 2, min cut = 2` and the fixture verdict; returns `0` |
| `types.tersus` | Parameter and return types, a `Bool`-returning function, and a list built element by element | returns `6` |
| `linear.tersus` | Sums of variables, multiples and division by a constant as linear arithmetic: contracts like `a + b <= 10` and `2 * x <= y`, a loop with an inferred `s + i = n`, `bits` that halves (`shrinks n`, `n / 2`), and a binary search over a range whose `if` states neither the invariant nor the variant | returns `633` |
| `packet_parser.tersus` | A showcase: a parser for `[version, length, payload, checksum]` buffers that takes any input and is proved never to read out of range, with a `checksum` proved to be from 0 to 255 (`% 256`), a `slice` of exactly the requested size, an `encode` whose size and length field are proved, and an enum for the four outcomes | returns `711` |
| `for_loops.tersus` | Element and index loops, two modular checksums, early return, inferred length and nested ranges | returns `33` |
| `finite_iterator.tersus` | Drain `countUp(4)`, chain lazy `FiniteIterator` adapters (`skip`, `filter`, `map`, `take`), and consume owned `List`s with `intoIter`, `chain`, and `collectList` using the ghost progress bound | returns `([0, 1, 2, 3], [20, 40, 60], [10, 20, 30, 40])` |
| `loops.tersus` | A `while` loop with an invariant relating the counter to the running total | returns `30` |
| `loop_return.tersus` | `return` inside a `while` body: a bounded search whose invariant must still hold on the paths that keep looping | returns `7` |
| `parallel_sum.tersus` | A `sumsFit` predicate bounds each sum, rather than each operand. The output contract proves the length and every element | returns `[11, 22, 33]` |
| `build_list.tersus` | `doublesFit` rules out overflow. A `forall` describes the doubled prefix as it grows | returns `[2, 4, 6]` |
| `update_list.tersus` | Updating a clone in place. Two `forall` clauses track the updated prefix and the untouched suffix | returns `[101, 102, 103]` |
| `frame_facts.tersus` | Using `define` snapshots to show which elements survive `push` and `set` | returns `149` |
| `forall_facts.tersus` | Proving a `forall` from a literal, passing it through a contract, and using it at one index | returns `5` |
| `element_facts.tersus` | Contracts export the value written by `set` and the new and preserved elements after `push` | returns `106` |
| `early_return.tersus` | An early return leaves the remaining path with the facts it needs to read a nonempty list | returns `104` |

## A package: modules

`modules/` is not a set of standalone programs: it is one package (its `package.tersus` marker), run from its entry file:

```sh
./tersus check examples/modules/app/main.tersus  # OK
./tersus run examples/modules/app/main.tersus    # 64
```

Run the entry file, not a declarations-only module. The compiler resolves imports relative to the package marker.

| File | Shows |
| --- | --- |
| `modules/app/main.tersus` | The entry program: imports the modules below, builds a point and a figure, calls the parity pair and the units conversion, writes a string literal (so its module gets the string library), and returns `64` |
| `modules/geo/shapes.tersus` | A `Point` struct with `make` and `manhattan`, the first file of the two-file `geo` module |
| `modules/geo/extra.tersus` | The second file of `geo`: imports its sibling file `shapes` by name and doubles its `manhattan` |
| `modules/figures/figures.tersus` | A module importing `geo`: a whole-module import for its functions, and a selective single-type import (`import modules::geo::shapes::Point;`) used bare for its `Figure` struct |
| `modules/parity/even.tersus`, `modules/parity/odd.tersus` | A mutually recursive pair inside one module: the two files import each other, and `isEven` / `isOdd` call each other on a smaller number, each saying it shrinks |
| `modules/units/units.tersus` | Single-file collapse: the `units` module is this one file, so `feetToInches` is named at module level as `units::feetToInches` |

### The safe-access pattern

`first` and `last` require a nonempty list. The caller proves the length bound, and `spread` borrows the list. Widening the two elements before subtracting keeps even the difference between the smallest and largest `Int` representable.

```tersus test:run-eq
// stdout: 38
// Nonempty is enough for both reads. The difference of two Int values can
// exceed Int's range, so widen the endpoints before subtracting.
fn spread(lst: &List<Int>) -> I128
    [{ affirm size(lst) > 0; }]
    [{ affirm size(lst) > 0; affirm return = I128::from(last(lst)) - I128::from(first(lst)); }]
{
    return I128::from(last(lst)) - I128::from(first(lst));
};

a = spread([4, 8, 15, 16, 23, 42]);
b = spread([7]);
affirm a = 38;
affirm b = 0;
return a + b;
```

The result contract justifies the two assertions at the call sites. Compare [unmet_contract.tersus](rejected/unmet_contract.tersus): `spread([])` fails because an empty list doesn't meet the input contract.

## Rejected programs

These examples fail at different stages: parsing, type or ownership checking, or proof validation. The matching corpus cases check the stage and diagnostic. Use `./tersus check` for the original error and `./tersus proof explain` for a proof refusal.

| File | Why it is rejected |
| --- | --- |
| `rejected/affirm.tersus` | `affirm x < 4` when `x = 5`: the assertion is not entailed |
| `rejected/first_of_empty.tersus` | `first([])`: the builtin's contract needs `size > 0` |
| `rejected/unmet_contract.tersus` | Calling `spread([])`: the call site cannot satisfy the input contract |
| `rejected/missing_contract.tersus` | A function calls `first(lst)` without any contract, so nothing proves `lst` is non-empty |
| `rejected/output_contract.tersus` | The output contract says `return = i` but the body returns `i + 1` |
| `rejected/bad_proof_rule.tersus` | A `proof` rule whose body does not establish its declared output |
| `rejected/axiom_input.tersus` | `rewrite eqToGtZero x` when `x = 0`: the rule's input contract fails |
| `rejected/unknown_rule.tersus` | `rewrite madeUpRule x` with no such rule defined |
| `rejected/unguarded_access.tersus` | The `if` guard says `size(lst) > 1`, which does not show the `size(lst) > 0` that `first` needs |
| `rejected/branch_fact.tersus` | `affirm n < 6` after an `if n < 6`: the condition only holds inside its branch |
| `rejected/guard_condition.tersus` | A guard that returns when `size(lst) > 0`, so the code after it only knows `size(lst) <= 0` and `first` is not provably safe |
| `rejected/loop_return_invariant.tersus` | A loop that returns in one case but increments `i` without re-establishing the invariant in the other |
| `rejected/loop_missing_return.tersus` | A function whose loop can end without reaching its `return`, with nothing returning after the loop |
| `rejected/missing_return.tersus` | A function whose `if` returns in one case and reaches the end without a return value in the other |
| `rejected/get_out_of_range.tersus` | `get(a, 3)` on a three-element list: `3 < size(a)` does not hold |
| `rejected/get_unproven_index.tersus` | A function calls `get(lst, i)` without any contract on `i`, so nothing proves it is in range |
| `rejected/parallel_length.tersus` | A `dot` function indexes `b` with a counter bounded by `size(a)`, and no contract says the sizes match |
| `rejected/call_violates_contract.tersus` | A function calls another without establishing its input contract |
| `rejected/recursion_wrong_contract.tersus` | A recursive function whose base case breaks its output contract |
| `rejected/recursion_input.tersus` | A recursive call that does not meet the function's own input contract |
| `rejected/list_element_mismatch.tersus` | A `List<Bool>` is pushed an `Int` |
| `rejected/enum_contract_unmet.tersus` | A function that needs a `Circle` is called with a `Rect` |
| `rejected/enum_wrong_variant.tersus` | `affirm s is Shape::Rect` for a `Circle` |
| `rejected/linked_list_link_out_of_range.tersus` | An insertion gives the new node a link one past its own index |
| `rejected/linked_list_link_disagrees.tersus` | An insertion that forgets to point the old next node back at the new node, so `prev` and `next` disagree |
| `rejected/linked_list_unchecked_walk.tersus` | A walk over a list whose links nothing says are valid |
| `rejected/struct_update_frame.tersus` | A contract claims a field that an update did not set equals another field |
| `rejected/struct_field_type.tersus` | A struct literal gives a `Bool` for an `Int` field |
| `rejected/body_not_exported.tersus` | A function that returns its argument without saying so in a contract: its caller cannot use that |
| `rejected/trait_input_stronger.tersus` | An impl asks for `by > 5` where its trait allows any `by > 0`: code written against the trait could call it with a step it refuses |
| `rejected/trait_output_weaker.tersus` | An impl of `Measure` returns a product of two unknowns, and the trait promises a result that is not negative |
| `rejected/trait_ambiguous_call.tersus` | Two traits give a type a function of one name, and `c.label()` does not say which |
| `rejected/trait_missing_function.tersus` | An impl lacks one of the functions of its trait |
| `rejected/array_size_mismatch.tersus` | `dot` takes an `Array<Int, 5>` and is given an `Array<Int, 4>`: the size is part of the type |
| `rejected/array_runtime_size.tersus` | `array(n, 0)` with an `n` that is a variable: the size of an inline array is a constant |
| `rejected/array_unsized.tersus` | A parameter of type `Array<Int>`: with the size left out (it is `?`) the array can only be used behind a `Box` |
| `rejected/sized_struct_mismatch.tersus` | A `Packet<2>` given where a `Packet<3>` is wanted: each size is a type of its own |
| `rejected/array_size_param_mismatch.tersus` | `dot<n>` given arrays of 2 and 3 elements: the first decides `n`, and the second has to agree |
| `rejected/box_array_size.tersus` | A `BoxSlice<Int>` made by `BoxSlice::filled` given where a fixed-size `Box<Array<Int, 3>>` is wanted |
| `rejected/array_push.tersus` | An array has no `push`: its size never changes |
| `rejected/type_return_mismatch.tersus` | A function declared to return an `Int` returns a list |
| `rejected/type_argument_mismatch.tersus` | `size` is applied to an `Int` |
| `rejected/call_undefined.tersus` | A function calls one defined nowhere in the program |
| `rejected/mutual_without_variant.tersus` | Functions that call each other and say neither what shrinks nor `~` |
| `rejected/mutual_variant_not_shrinking.tersus` | A call between functions that call each other does not shrink the variant |
| `rejected/mutual_diverging_peer.tersus` | One function of a pair that call each other is declared `~` |
| `rejected/division_by_zero.tersus` | A function divides by an argument that nothing shows is non-zero |
| `rejected/push_size.tersus` | An output contract claims `push` leaves the size unchanged |
| `rejected/forall_wrong_element.tersus` | An output contract claims each element is one more than the sum the loop builds |
| `rejected/forall_invariant_gap.tersus` | A loop invariant that does not say the elements from `i` on are untouched, so it is not preserved |
| `rejected/forall_unproven.tersus` | An input contract needs `forall j in 0..size(l)`, but only `0..2` is known |
| `rejected/frame_changed_index.tersus` | Claims `set` left the element it wrote unchanged |
| `rejected/set_out_of_range.tersus` | `a.set(3, 0)` on a three-element list: `3 < size(a)` does not hold |
| `rejected/set_size.tersus` | An output contract claims `set` makes the list one longer |
| `rejected/element_wrong.tersus` | An output contract claims `set` left the old element at the index it overwrote |
| `rejected/invariant_entry.tersus` | A loop whose invariant does not hold before the first iteration |
| `rejected/invariant_preserved.tersus` | A loop body that increments `i` without re-establishing the invariant |
| `rejected/for_reads_past_end.tersus` | A `for` range that ends one past the last index, so `get` is out of range |
| `rejected/division_not_below.tersus` | `n / 2 < n` claimed for `n >= 0`, which fails at `0` |
| `rejected/sum_bound_too_strong.tersus` | `a + b <= 10` does not give a sum below `10` |
| `rejected/loop_sum_not_kept.tersus` | A loop whose body breaks `s + i = n`, so nothing is inferred and the output contract fails |
| `rejected/packet_off_by_one.tersus` | A parser whose length check leaves out the checksum, so it reads one past the end |
| `rejected/packet_negative_length.tersus` | A parser that does not turn away a negative length, so the range to checksum can be backwards |
| `rejected/packet_checksum_range.tersus` | A checksum that claims to stay below 255, which it does not |
| `rejected/for_assigns_counter.tersus` | A `for` body that assigns its loop variable (refused when the program is read) |
| `rejected/loop_without_termination.tersus` | A loop that says neither `shrinks` nor `~` |
| `rejected/loop_variant_not_shrinking.tersus` | A loop whose variant `3 - i` is never made smaller by its body |
| `rejected/loop_variant_unbounded.tersus` | A countdown on a parameter that nothing shows is at least 0 |
| `rejected/recursion_without_variant.tersus` | A function that calls itself and does not say what shrinks |
| `rejected/recursion_variant_not_shrinking.tersus` | A recursive call that passes the same `n` |
| `rejected/box_infinite_size.tersus` | An enum with a variant that holds the enum itself, which would have no size: the recursion has to be in a `Box` |
| `rejected/recursion_shrinks_not_a_part.tersus` | A recursive call on a tree, passing the tree itself and not a field of it |
| `rejected/diverging_call.tersus` | A function calls one declared `~` and does not say so itself |
| `rejected/diverging_loop.tersus` | A function contains a `~` loop and does not say so itself |
| `rejected/loop_stale_fact.tersus` | `affirm i = 0` after a loop that changes `i`: earlier facts about `i` are not carried out of the loop |
| `rejected/arena_escape.tersus` | A value allocated in a local `with ar { ... }` block used after the block ends: refused because its type mentions the scoped region `ar` |

## Writing your own

- Choose the [argument mode](../LANGUAGE.md#argument-passing) first. Use `&T` to read, `&mut T` to update, and `T` to take ownership. Use `define` for a proof snapshot, not a runtime clone.
- For `get` and `set`, prove that the index is nonnegative and less than the length. `xs.push(x)` and `xs.set(i, x)` update `xs` in place and return `0`. The free functions take `&mut xs`. See [element facts](element_facts.tersus) and [what a write preserves](frame_facts.tersus).
- Prefer ordinary checked arithmetic. Prove bounds on the result, widen before computing, or handle out-of-range inputs explicitly. Use wrapping operators when the algorithm needs modular arithmetic, as in the [packet checksum](packet_parser.tersus).
- Start a loop invariant with the result you want, restricted to the prefix processed so far. [parallel_sum.tersus](parallel_sum.tersus) uses one `forall`. [linked_list.tersus](linked_list.tersus) groups six related facts in a `pred`.
- Check a proposed fact with `affirm` before introducing a rewrite. For [proof diagnostics](../PROOF_HELPER.md), start at the first failed check. A runtime [expectation](../TESTING.md) cannot supply a missing proof.
