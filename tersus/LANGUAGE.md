# Tersus Language Guide

Tersus is a small imperative language for writing ordinary computations next to proof and validation statements. The current implementation supports integers, booleans, lists, user-defined functions, nested blocks, and a validator written in Tersus itself, reasoning over equality, simple rewrites, and builtin function contracts.

This guide describes the implementation in this package. Production source and module files are parsed in-process by the native Tersus parser (`lib/parser/syntax/`) inside the unified freestanding `tersus` binary, which cold-builds with `clang` from the two verified seeds (`bootstrap/tersus.sha256` for `tersus.ll` and `bootstrap/runtime.sha256` for `runtime.ll`, see `bootstrap/build.sh`). Native tool failures are errors, not a parser fallback; there is no Haskell grammar backend or interpreted parser mode. Parser diagnostics retain the Tersus parser's wording. Runnable programs are in [`examples/`](examples/README.md).

The parser bootstrap uses the embedded `parser` package and its shared
`data::codec` / `data::ast` imports, including generated Unicode predicates.
Imported constructors are seeded under their source spellings; canonical
identities retain their declaring package, including enum arms reached through
aliases. Imports do not make unrelated sibling declarations visible.

## Program Shape

A program is a block of statements separated by semicolons. The final semicolon is optional, and repeated semicolons are accepted.

```tersus
x = [3, 6, 9, 12];
y = size(x);
affirm y = 4;
```

Whitespace can be spaces, tabs, or newlines. Identifiers start with a Unicode letter and continue with Unicode letters or ASCII digits (`Data.Char.isLetter` and `isDigit` in the serving oracle). Accented and CJK names are valid; emoji, combining marks and underscores are not identifier characters. Uppercase type parameters use that oracle's `isUpper` predicate. The parser's native comparisons are generated from the same Unicode version.

## Tests in source files

A test belongs to the file that declares it. For example, `tersus test counter.tersus`
can check a private field without making it public:

```tersus
struct Counter { value: Int };
fn increment(n: Int) -> Int [{ affirm n < 9223372036854775807; }] [{ affirm return = n + 1; }] { return n + 1; };

test "increments a private counter" {
    c = Counter { value: increment(41) };
    if c.value != 42 { return 1; };
};
proof test "increment grows" (n: Int) {
    x = n / 2;
    next = increment(x);
    affirm next > x;
};
reject test "cannot prove a false equality" {
    affirm 1 = 2;
} expect proof "1 = 2";
```

Write the declarations at file scope and end each one with `;`. `test` and
`reject` remain ordinary identifiers elsewhere. Names are string literals,
nonblank, unique within the file after escape decoding, and free of control
characters. Braces in comments and strings do not delimit a test body.

Ordinary commands read the declaration header and balanced braces, but do not
parse, resolve, validate or emit its body. A test can therefore contain an
intentional syntax or type error without breaking a production build. Listing
uses the same scanner and does not load imports or compile code. The test
target keeps the file's imports, private declarations and package context;
it replaces top-level program statements, so it does not run the application
or capture its local variables. Testing a file does not run tests in its imports.

- `test` runs a block of statements. Falling through or returning `0` passes;
  `77` skips; another nonzero exit or a crash fails. Returning an integer
  outside `0..255` fails instead of wrapping to an 8-bit exit code. Normal
  runtime teardown still checks leaks in checked builds. The runner builds one
  dispatcher for the selected runtime cases in a file and starts a fresh
  process for each. A build failure prevents those cases from running.
- `proof test` validates a function without executing it. The optional typed
  parameters stand for arbitrary inputs. Include a top-level `affirm` and
  do not `return` early. An empty body, an assumption or a missing obligation
  does not count as a proof. The runner checks proof cases separately, so a
  failed proof doesn't stop a runtime case.
- `reject test` checks an isolated block of statements against a required
  stage (`parse`, `check` or `proof`) and a specific diagnostic substring.
  The rest of the target must first validate without the block. Acceptance,
  the wrong stage or message, and compiler or harness faults all fail the test.

## Reserved Keywords

The lexer reserves the following keywords, which cannot be used as variable, parameter, field, function, or type names:

```
fn  let  if  else  match  while  for  in  return  break  continue
struct  enum  trait  impl  import  as  is  true  false  Self
move  mut  ghost  linear  extern  builtin  axiom  proof
affirm  assume  rewrite  define  forall  invariant  shrinks
pub  pred  where
```

- `Self` is valid as a type/constructor path head inside `impl` and `trait` blocks; `return` is valid in postconditions; lowercase keywords may still appear as logical module path segments in `import` declarations.
- Clause words `from`, `writes`, and `old` remain contextual identifiers so they can continue to be used as ordinary names outside their clause positions.

## Declaration Attributes

Any top-level declaration (`struct`, `enum`, `trait`, `impl`, `fn`, `extern fn`, `builtin fn`, `ghost` declarations, `linear` declarations, `axiom`, `proof`, `pred`, with optional `pub`) or method inside an `impl` block may be preceded by one or more stacked attributes:

```tersus
@cold
@note("point")
@tag(custom)
struct Point { x: Int, y: Int };

@noinline
fn compute(p: &Point) -> Int { return p.x; };
```

Each attribute has one of three forms:
- `@name` — bare attribute with no argument
- `@name("string")` — attribute with a string literal argument
- `@name(ident)` — attribute with an identifier argument

Attributes are rejected on non-declaration statements (such as assignments or `return`) and are preserved through the AST, exported module interfaces, and `DefTable`.

**Codegen & linkage attributes.** On functions, the compiler recognizes:
- `@cold` and `@noinline` (plus `@inline`, `@inline(always)`, `@inline(never)`): preserved through monomorphization and generic copying (`FnMeta.attrs`), respected by the MIR small-function inliner (`lib/mir/opt/inline.tersus`), and emitted as LLVM function attributes (`cold`, `noinline`, `inlinehint`, `alwaysinline`).
- `@export` and `@export("c_name")`: preserves the function as a root across reachability pruning (`lib/mir/reachability/prune.tersus`, used directly to discover freestanding `std::sys::runtime` entry points for validation and `runtime.ll` emission), prevents interprocedural parameter range narrowing (`lib/mir/opt/arith.tersus`) and read-only borrow promotion (`lib/mir/opt/inline.tersus`), and emits external (`define`) LLVM linkage instead of `define hidden` (or `define internal` in `runtime-unit` mode). Bare `@export` exports under the function's mangled symbol in normal units and internalizes it in `runtime-unit` mode; `@export("c_name")` takes a non-empty string symbol name and exports directly under `@c_name` with external linkage even in `runtime-unit` mode (eliminating hand-written LLVM IR forwarding thunks for signature-matching freestanding runtime entry points in `lib/std/sys/runtime.tersus`). Non-string or empty `@export(...)` arguments are rejected during elaboration.
- `@runtimeProvided`: takes no arguments, requires a companion named `@export("c_name")` attribute, and is reserved strictly for `std::sys::runtime` from the installed `--std-root` (enforced both during elaboration in `lib/elaborate/check.tersus` and fail-closed against `DefTable` ownership in `lib/mir/emit/assembly.tersus`; a user package shadowing `std` via a local `std/` directory or `--package-root std=...` cannot claim it). In `runtime-unit` emission (`runtime.ll`), `@runtimeProvided` functions are defined normally under their exported symbol (`@tersus_*` or `@__tersus_rt_*`); in normal program units that import `std::sys::runtime`, their bodies are omitted and replaced by external declarations so callers and function-pointer references link cleanly against `runtime.o`. Only the installed `std::sys::runtime` may use `@runtimeProvided` or export a reserved runtime symbol (`tersus_*` or `__tersus_rt_*`). A user function must choose a different export name; matching a runtime symbol does not import its implementation.

**Lang items (`@lang("...")`) and `@model(...)` attributes.** The compiler recognizes `@lang("...")` hooks on top-level `struct`, `enum`, and `trait` declarations:
- Struct lang items: `@lang("list_literal")` (`List`), `@lang("box")` (`Box`), `@lang("string_literal")` (`String`, must be a non-generic struct with a single `List<Byte>` field; `"..."` string literals elaborate to it), `@lang("context")` (`Context`), `@lang("system_allocator")` (`System`), `@lang("thread")` (`Thread`), `@lang("os_thread")` (`OsThread`), `@lang("raw_cell")` (`RawCell`), `@lang("cell_perm")` (`CellPerm`), `@lang("dyn_shared_witness")` (zero-field ghost witness struct `<'a, V>` with no invariant, used by `intrinsic::dynSharedErase` and `intrinsic::dynCheckShared`).
- Enum lang items: `@lang("poll")` (`Poll`).
- Trait lang items: `@lang("copy")` (`Copy`), `@lang("clone")` (`Clone`), `@lang("drop")` (`Drop`), `@lang("deref")` (`Deref`), `@lang("deref_mut")` (`DerefMut`), `@lang("eq")` (`Eq`), `@lang("exact_eq")` (`ExactEq`), `@lang("no_ref")` (`NoRef`), `@lang("allocator")` (`Allocator`), `@lang("bulk_free")` (`BulkFree`), `@lang("future")` (`Future`), `@lang("from")` (`From`), `@lang("into")` (`Into`), `@lang("as_ref")` (`AsRef`), `@lang("as_mut")` (`AsMut`), `@lang("sequence")` (`Sequence`), `@lang("growable")` (`Growable`).

The `@model(...)` attribute connects a library container struct and its ordinary functions to the validator's abstract sequence/box model and elaborator lowering without compiler-hardcoded type or helper names:
- Struct models: `@model(sequence)` (`List<T, A>`) and `@model(box)` (`Box<T, A>`).
- Function models: `@model(seqNew)`, `@model(seqWithCapacity)`, `@model(seqLen)`, `@model(seqGetRef)`, `@model(seqFirstRef)`, `@model(seqLastRef)`, `@model(seqGet)`, `@model(seqFirst)`, `@model(seqLast)`, `@model(seqPush)`, `@model(seqPop)`, `@model(seqSet)`, `@model(seqReplace)`, `@model(seqPushMut)`, `@model(seqSetMut)`, `@model(seqPopMut)`, `@model(seqExtend)`, `@model(seqSliceCopy)`, `@model(boxNew)`, `@model(boxUnbox)`, `@model(boxDeref)`, `@model(sliceFromSeq)`, `@model(sliceClone)`, `@model(sliceSub)`, `@model(sliceGet)`, `@model(sliceGetRef)`, and `@model(physicalBridge)`.
- Implicit function models: the `Deref::deref` impl of a `@model(box)` struct is an implicit `boxDeref` and the `Clone::clone` impl of a `@model(slice)` struct is an implicit `sliceClone`. The validator checks their signatures and dispatches calls to them exactly as it does for an explicit attribute. Model functions and their instances are recognized by exact definition identity, never by a shared owner-name prefix, and a proof term `size(...)`/`get(...)` counts as the builtin only when it is the typed primitive or resolves through the proof environment to a `seqLen`/`seqGet`/`seqGetRef` model function, so a user function named `size` or `get` is analyzed as an ordinary call.

In `validate-self`, `std::core` is still physically verified against its real `Addr`/`Block` invariants, while callers outside `std::core` validate against the abstract sequence/box model via the `@model(...)` bridge in `lib/mir/encode/` without expanding physical `Addr`/`Block` facts into every caller.

**Container & generic semantics (Phase 14).** Frontend container checks operate over checked-provider storage metadata (`storageShape`/`isStorageTy` for `@lang("list_literal")` and `@lang("box")`), preserving list literals, plain-function payloads (`List<fn(...) -> ...>`, `Box<fn(...) -> ...>`), recursive derives, ghost checks, and allocator-region compatibility without assuming bare `List`/`Box` names or implicit `Clone` on renamed providers. Proof field reads record the resolved struct owner or variant projection from field resolution while preserving field privacy. Impl matching uses the shared recursive pattern matcher (`matchTyPat`, enforcing repeated type/size/region/lifetime parameters), named `Clone`/`Copy` marker checks route through `traitArgumentsOf` (keeping shared `&T` `Copy`/`Clone` while excluding `&mut T`), and generic struct/enum declaration bounds (concrete, parameterized, and projected) are checked through `checkBound` with full trait-argument matching and rechecked on cached parameterized/projected instances.

Unknown `@lang("...")` or `@model(...)` names, wrong declaration kinds, non-string `@lang` arguments, multiple `@lang` attributes on one declaration, and duplicate `@lang("...")` definitions across loaded modules/packages are refused. Standalone `--no-prelude` files and `noPrelude = true;` packages may supply their own `@lang("...")` and `@model(...)` declarations.

## Comments

`//` starts a comment that runs to the end of the line. Comments are treated as whitespace, so they can appear anywhere whitespace can, including inside contracts and lists.

```tersus
// Whole-line comment
x = 5; // trailing comment
```

There are no block comments.

## Running Programs

From the `tersus/` directory:

```sh
./tersus check program.tersus   # parse, elaborate, link, validate, and verify ghost erasure; prints OK
./tersus run program.tersus [args]    # validate, compile to native code with clang, audit, run in a sealed memfd, and print the return value
./tersus mir program.tersus     # validate, then print ownership-annotated MIR1 (tersus-mir 1)
./tersus owned program.tersus   # same ownership-annotated MIR1 (moves, copies, frees)
./tersus mir --ghost-data program.tersus   # validate, then print pre-erasure linked proof MIR (tersus-mir 4)
./tersus llvm program.tersus    # validate, then print the LLVM IR
./tersus build program.tersus -o program   # validate, then compile to an executable with clang
```

`run` never runs a program that fails validation: it compiles the validated program with the freestanding runtime (`runtime.ll`, pinned by `bootstrap/runtime.sha256`), audits the ELF binary, and runs it in a sealed `memfd`. `mir` prints the program as the blocks the machine runs (see `MIR.md`). What a program writes (see Output) comes first, then the value it returns on a line of its own, the same in `run` and an executable. A program that does not `return` prints no value. Integers print as digits, lists as `[1, 2]`, and booleans as `true`/`false`. Pass `-` instead of a file name to read the program from standard input.

`build` writes the LLVM IR and compiles it with the freestanding runtime using `clang -O2` (needing `clang` on the path). Native code handles every type of the language and does not re-check preconditions that validation proved (a non-zero divisor, an in-bounds index, checked integer arithmetic that stays in range), so a program that validates cannot trip them. Sequence lengths (`size(xs)` for `List`, `Array`, `Slice`, `String`) are bounded above by `2^48` (`281474976710656`); runtime allocation aborts before exceeding that bound, and erased ghost/proof sequence builders prove the `2^48` bound statically.
- **Ghost function totality**: Ghost functions cannot invoke functions that may trap, perform indirect calls, or perform unchecked sequence growth (`List::push`, `List::extend`, `List::filled`, `extern fn`), and erased sequence mutations check the `2^48` cap, ensuring erased code cannot smuggle vacuous postconditions via runtime aborts.

## Modules

A package is a directory containing a `package.tersus` marker; its name defaults to the directory's name. The package root is the root module. Each descendant directory that directly contains `.tersus` files is a separate module, named by its path relative to the package root. For example, `net/codec/text/` is `net::codec::text`. A directory can group modules without containing source files itself. Hidden directories and directory symlinks are not discovered as modules, and a directory with its own `package.tersus` starts a separate package.

The file given to the CLI is the entry file and may be in any module. Only the entry file may contain statements that run; all other files in the package contain only declarations. A file with no `package.tersus` ancestor is a standalone program.

Files name each other with a logical import at the top of the file, before any declaration:

```tersus
import modules::geo;                          // the whole geo module
import modules::geo as g;                     // the same, with its names under g::
import modules::geo::shapes { Point, make };  // only these names, bare
import modules::geo::shapes::Point;           // the single type Point, bare
```

An import starts with the package name, followed by zero or more module segments, then optionally a file and a symbol. For example, `import tools::net::codec::text::tokens { Token };` imports `Token` from `net/codec/text/tokens.tersus` in the `tools` package. If a path can start with a nested module, its longest existing module prefix wins. Importing a parent module does not import its children. A whole-module import makes names available under the module's full relative path (`net::codec::text::tokens::Token`), the package-qualified path, or an alias if supplied.

The package can be this package, a sibling package, a `--package-root name=directory` mapping, or the installed `std` root supplied by `--std-root directory`. External root names do not depend on the directory basename. All roots use ordinary import resolution, visibility, checking and linking. A configured missing root for an imported package and competing roots for one imported package name are errors; unimported mappings are not loaded. A mapping does not silently override a sibling. Standalone files and stdin resolve only configured roots (including installed `std`), not packages from the working directory or its siblings.

Compiler options precede the command:

```sh
tersus --package-root vendor=/opt/vendor --std-root /opt/std --no-prelude check app/main.tersus
```

`--no-prelude` disables the implicit prelude import (`std::prelude`) for the entry package or standalone compilation unit. All its files inherit that one boolean. A package marker (`package.tersus`) accepts only `noPrelude = true|false;` (at most once; empty defaults to `false`), optional `core = mod1, net::codec;` naming eager core modules of the package (at most once; every named module must exist in the package), and `//` line comments — not `role = path` bindings, source declarations, or block comments. Installed dependencies read their own marker, not the importing package's option. Opting out does not disable typing or validation and does not remove the native parser/validator tools' own bootstrap dependencies. Scalar machine builtins remain available. Without `--no-prelude` / `noPrelude = true;`, every file (in packages, standalone files, and stdin) receives a single implicit prelude import from `std::prelude`, bringing all public exports and `pub import` re-exports of `lib/std/prelude/prelude.tersus` into bare scope.

**Lang-item wiring.** Compiler-known stdlib types and traits are declared directly with `@lang("...")` attributes on the declarations themselves (see Declaration Attributes above), recorded on `DefEntry.langItem` in `DefTable`, and deduplicated via `LangItems` during elaboration and linking. A declaration that merely shares a name such as `List`, `Clone`, `Eq`, or `String` without `@lang("...")` is an ordinary declaration. Two providers of the same `@lang("...")` item meeting in one build are refused as a conflict (`conflicting <Role> providers (duplicate @lang("...")): …` or `duplicate @lang("...") definition: …`). `lib/std/package.tersus` contains only `noPrelude = true;` and `core = core;`, keeping non-core `std` modules (`std::map`, `std::sys`, `std::thread`, etc.) lazily loaded.

**Re-exports (`pub import`).** Any import statement at the top of a file may be prefixed with `pub` (`pub import pkg::mod { A, B };`, `pub import pkg::mod::file::Sym;`, `pub import pkg::mod;`) to re-export the imported declarations as public exports of the enclosing module (chained transitively through `pub import`). Importers of the re-exporting module may import those names by selective `{ ... }`, single-symbol, whole-module, or aliased forms; predicates (`pred`) re-exported this way are seeded into importers automatically. `lib/std/prelude/prelude.tersus` uses `pub import` to declare the entire standard prelude in Tersus source.

Only reachable modules and the root declarations consulted to disambiguate imports contribute source contents to a snapshot. The filesystem driver may capture bodies eagerly, but unrelated source bodies are not parsed or used to seed constructors. An unreadable or non-UTF-8 source body is diagnosed if the loader selects it. Relevant root probes read declaration names without traversing the imports of an otherwise unused root module. Selected roots, markers, effective unit policy and resolved imports participate in cache identity; loading a dependency does not make its roots eligible for a different importer's discovery. A new competing eligible root or ambiguous provider is refused before reuse. The forms above differ only in what an importer may name and how; what is linked is decided by reachability from the entry program, not by the import form (see Linking).

| Import | What may be written in the importing file |
| --- | --- |
| `import pkg::mod;` | `mod::file::Name`, `pkg::mod::file::Name`, and `mod::Name` for a collapsed module (below) |
| `import pkg::mod as g;` | the same with `g` in place of `mod`: `g::file::Name`, and `g::Name` when collapsed |
| `import pkg::mod::file;` | `file::Name` (or `alias::Name` if an alias is supplied) |
| `import pkg::mod::file { A, B };` | `A` and `B` bare, plus `file::Name` |
| `import pkg::mod::file::Type;` | `Type` bare (a selective single-type import) |
| `import pkg;` | the root module's names as `pkg::file::Name` (and `pkg::Name` when its module is collapsed) |

A name declared in another file or module may be used only through a covering import: a whole-module, file or symbol import (or a name listed in its `{ }`), spelled in one of the forms its import makes available. Writing a name that another file declares without such an import is an error that says so, and a name in `{ }` that the target does not declare is an error listing what it does declare. Importing is not re-export: a file sees only the modules it imports itself, though everything its program needs is still linked.

**Single-file collapse.** A module whose directory holds exactly one `.tersus` file named after the last segment of its module path (or after the package for the root module) contributes that file's symbols at module level. For example, `tools::net::codec::text::Token` can name a symbol from `net/codec/text/text.tersus`. Adding a second file turns off the collapsed spelling; use the full `tools::net::codec::text::text::Token` spelling instead.

**Cycles and recursion.** An import cycle between two different modules is an error (`module import cycle: ...`). Files of the same module may import each other (a mutually recursive pair in one module, as in `examples/modules/parity/`), and their functions may call each other only as ordinary mutual recursion: each must say what shrinks, as within one file. A type in one file of a module may hold a type of another file of that module only as an ordinary type may; holding itself by value, directly or through other structs, is still refused.

**Impl coherence.** An `impl Trait for Type` must live in the module of its trait or of its type; otherwise it is an orphan impl and is refused.

Inherent methods are checked across the loaded package, including dependencies that the caller does not import directly. For example, `impl<n> Packet<n>` and `impl Packet<3>` cannot both define `pick`: both apply to `Packet<3>`. Changing the arguments, adding bounds, or hiding one method behind a private import does not resolve the overlap. The diagnostic names both declaring modules and their declaration numbers. Checking a private declaration does not make its methods available to callers.

In a receiver such as `impl Packet<N>` or `impl Packet<A::WIDTH>`, a size constant uses its value in the defining file. If the value is `3`, the header overlaps `Packet<3>`, even across an import. The same rule applies inside a type argument such as `Packet<Array<Int, A::WIDTH>>`. A size declared by the impl itself, as in `impl<n> Packet<n>`, stays generic even if the file also defines a constant called `n`. A generic projection such as `<T as Dim>::WIDTH` stays symbolic until it can be resolved. Under the bound `T: Dim<A>`, `T::WIDTH` and `<T as Dim<A>>::WIDTH` denote the same size. An unresolved name or invalid constant is not a size binder. These checks compare declarations; they do not select the method or trait impl for a call.

Disjoint receivers such as `Packet<3>` and `Packet<4>` still share the symbol `<Packet>::pick`. Until the compiler gives them distinct symbols, defining `pick` on both is rejected separately, even for identical bodies or receiverless functions. Use distinct method names or a single generic impl. This restriction does not apply to different trait inputs, such as `From<Int>` and `From<Bool>`.

**Bounded functions and implementations.** Functions with bounds (`fn f<S: Sequence<Elem = Int>>`), implementations with bounds and functions of an impl with bounds of their own cross ordinary module and package interfaces by their signatures and bounds. Their signatures, bounds and bodies are checked before export, each body against its bounds alone (see Bounded types), and the body is lowered once, with its type parameters, in the unit of the module that defines it; an importer's call is checked against the signature and bounds alone. Each concrete copy is made from that lowered body in the linked program and validated normally, so the private types, helpers and nested functions with bounds it uses are found there by their canonical names, without adding those dependencies to the importing file's visible spellings. Caller-owned types may implement traits visible where the function is defined; a copy for one calls the caller's impl. Caller-only traits and helper functions are not dependencies. The checks of a bounded implementation's functions against their trait are made with each copy and keep the trait's contracts. Repeated imports, aliases and uses from separate modules name one canonical copy, which the program has once. Unbounded generic functions and structs continue to cross modules as signatures.

**Standard package and prelude.** The standard library is the ordinary installed package `std` (`lib/std/`), which opts out of the prelude (`noPrelude = true;`) and imports its own modules explicitly. Its modules are importable by name from any package, standalone file, or stdin (`import std::core::types { List };`, `import std::map::HashMap;`, etc.), using the compiler installation's `std` root by default or `--std-root` when overridden. When a compilation unit's effective `noPrelude` is `false`, `elaborate::load` injects `import std::prelude;` bringing all `pub import` re-exports of `lib/std/prelude/prelude.tersus` into bare scope:
- `std::core::types`: `List`, `Box`, `Option`, `Result`, `whole`, `eqToLtPlus1`, `eqToGtZero`
- `std::core::ownership`: `Clone`, `Copy`, `NoRef`, `Send`, `Sync`, `Drop`, `Deref`, `DerefMut`, `Allocator`, `BulkFree`, `System`
- `std::core::convert`: `From`, `Into`, `AsRef`, `AsMut`, `ToOwned`, `Borrow`
- `std::core::clone`: `arrayFilled`, `map`, `filter`, `fold`, `any`, `all`, `find`, `sortBy`, `mapArray`, `filterArray`, `foldArray`, `anyArray`, `allArray`, `findArray`, `sortArrayBy`
- `std::word`: `toByte`, `toInt`, `Byte`, `I8`, `I16`, `I32`, `I128`, `ISize`, `U16`, `U32`, `U64`, `U128`, `USize`
- `std::float`: `F32`, `F64`, `RawF32`, `RawF64`
- `std::eq`: `Eq`, `ExactEq`, `Equivalent`
- `std::ops`: `Sequence`, `Growable`, `getClone`, `Hash`, `hashCombine`
- `std::slice`: `BoxSlice`, `Slice`, `SliceMut`, `SliceSplit`, `Iter`, `Cow`, `sortListBy`, `sortByInPlace`, `sortStringsInPlace`, `sortIntsInPlace`
- `std::string`: `String`, `Str`, `Format`, `Lines`, `Split`, `CowStr`
- `std::map`: `HashMap`, `hashMapForEach`, `hashMapFold`, `hashMapRetainIf`, `hashMapLookupIndexStr`, `hashMapContainsStr`, `hashMapLookupRefStr`, `hashMapLookupRefOrStr`, `hashMapLookupStr`, `hashMapLookupIndexStaticStr`, `hashMapLookupRefOrStaticStr`, `hashMapInsertIfAbsentStr`
- `std::set`: `HashSet`, `hashSetForEach`, `hashSetFold`, `hashSetRetainIf`, `hashSetContainsStr`, `hashSetInsertStr`
- `std::thread`: `Thread`, `ReadSlice`
- `std::future`: `Future`

Ordinary import resolution, visibility, and ambiguity apply: declaring a top-level type, trait, or function with a listed prelude name in a file without `noPrelude = true;` is an ordinary ambiguity error (rename it or disable the prelude and import explicitly); inner lexical shadowing (parameters and local variables) is unchanged. Non-prelude `std` internals (such as `Entry`, `listNew`, or storage implementation module `std::core::storage`), opt-in collection and iteration modules (`std::bitset::BitSet` — carrying a zero-cost erased `BitModel` ghost bit model with `has`/`capBits`/`wordCount`/`wordAt`/`modelCount` spec accessors and zero-assumption struct invariants and contracts for `new`, `withCapacity`, `size`, `isEmpty`, `contains`, `insert`, `remove`, `clear`, `unionWith`, `intersectWith`, `differenceWith`, `isSubset`, `toList`, `Clone`, and `Eq`, `std::multimap::MultiMap`, `std::interner::Interner`, `std::iter`: `FiniteIterator`, `CountUp`, `countUp`, `Map`, `Filter`, `FilterMap`, `Take`, `Skip`, `Enumerate`, `Zip`, `Chain`), and opt-in concurrency/OS modules (`std::atomic`: `AtomicU32`, `AtomicInt`, `AtomicBool`, `Ordering`, `CmpXchg`, `fence`, `spinHint` (plus built-in `atomic_invariant` declarations with `[monotonic] step` relations, rely-stable `observe`/`loadAfter`, and atomic operations called directly on the handle for zero-assumption lock-free `Block<T>` ownership transfer); `std::sys::linux`: Linux x86-64 syscalls including `sysFutexWait`, `sysFutexWaitTimeout`, `sysFutexWakeOne`, `sysFutexWakeAll`, `sysSchedYield`, `sysReadlink`, `sysClockGettime`, `sysDup2`, `sysChdir`, `sysPipe2`, `sysPoll`, `sysWait4`, `sysKill`, `sysPrlimit64`, `sysExecve`, `sysExecveat`; `std::env`: `argCount`, `arg`, `args`, `programName`, `var`, `vars`, `currentDir`, `currentExe`; `std::time`: `Duration`, `Instant`; `std::os::linux`: `Memfd`, `SealedMemfd`, `raiseStackLimit`; `std::process`: `Command`, `Stdio`, `Child`, `ChildStdin`, `ChildStdout`, `ChildStderr`, `Output`, `ExitStatus`, `id`, `exit`, `waitPid`, `tryWaitPid`, `setFdNonblocking`, `pollPipeEvents`; `std::async::process`: `AsyncCommand`, `AsyncChild`, `AsyncChildStdin`, `AsyncChildStdout`, `AsyncChildStderr`, `AsyncProcFuture`; `std::sync::park`: `WaitBackend::LinuxFutex` and pure-LLVM `WaitBackend::PortableSpin`; `std::sync::locks`: `Mutex<T>`, linear `MutexToken`/`TryMutexToken`, `@sharesInner RwLock<T>`, linear `ReadToken`/`WriteToken`, `CondVar`, `@sharesInner OnceCell<T>`, and unboxed `LazyLock<T, F>` (backed by `OnceCell<T>` + private `MutexCore<Option<F>>` with `new`/`withBackend`/`isInitialized`/`withRef`/`get`/`intoInner`: runs `F` at most once outside locks, publishes `state = 2` via Release–Acquire before reading/cloning, rejects `!Sync` `T` across threads via `OnceCell`'s `@sharesInner` while allowing owned `!Sync` captures in `F` when moved across `Thread::spawn`, and rejects `@notSend` captures in `T` or `F`); `std::sync::ordered`: lock-ordered `OrderedMutex<T>` (backed by `MutexCore<T>`, supporting any `T` — no `Copy` bound — with `set`/`replace`/`withGuard`/`get`/`intoInner`), `@sharesInner OrderedRwLock<T>` (backed by `RwCore<T>`, supporting any `T` with `withReadGuard`/`withWriteGuard`/`writeSet`/`writeReplace`/`readGet`/`writeGet`/`intoInner` and rejecting `!Sync` `T` across threads), live-guard trap checks on `Drop`/`intoInner` and `stateAddr` checks on `unlock`/`readUnlock`/`writeUnlock` and guard accessors, linear `OrderedMutexGuard<T>`/`OrderedReadGuard<T>`/`OrderedWriteGuard<T>`, and zero-cost `ghost linear struct Held`; `std::sync::obligations`: wait-ordered `@sharesInner OblOneshot<T>` (backed by `RwCore<OnceValue<T>>` + `AtomicU32`, non-`Copy` `T`, terminating `send`, `recv`/`withRecv`) / `OblCondVar` with zero-cost linear `MustSend<T>`, `MustSignal`, and `OblDebt`; `std::sync::channel`: cross-thread `Oneshot<T>` with independent linear `OneshotTx<T>::send(self, value)` (backed by `atomic_invariant shared OneshotSlot<T>` + `Arc<AtomicU32>`) and bounded MPMC `MpmcChannel<T>` / `Channel<T>` (backed by a single refcounted `atomic_invariant shared MpmcRing<T>` with O(1) zero-alloc `share()`); `std::async`: `block` (`ParkerSlot`, pooled `Parker`, and parking `blockOn`), `waiter` (`WaitQueue`, `&self` `WaitList`), `combinators` (`yieldNow`, `join2`, `select2`, `Either`), `locks` (`Arc`-backed `AsyncMutex<T>`, `@sharesInner` `AsyncRwLock<T>`, `AsyncNotify`, `@sharesInner` `AsyncOnceCell<T>` for arbitrary non-`Copy` `T`), `channel` (`AsyncOneshot<T>` with linear `AsyncOneshotTx<T>`, bounded MPMC `AsyncChannel<T>` for arbitrary non-`Copy` `T`), `ordered` (`AsyncOrderedMutex<T>`, `AsyncOrderedRwLock<T>` with linear `pollStep`/`takeGuard`/`cancel`/`wait` for arbitrary non-`Copy` `T`), `obligations` (`AsyncOblOneshot<T>` with terminating `send` and no placeholder, `AsyncOblNotify`, `AsyncOblCondVar`), and `blocking` (`BlockingFuture<T>`, `spawnBlocking` backed by `Arc<Mutex<BlockingState<T>>>`)) are imported explicitly rather than by the prelude. Writing the same explicit imports in a `noPrelude = true;` file is equivalent to the default prelude.

**A trait spelled Eq.** The spelling of a declaration neither provides nor removes the Eq role that `=` calls. A package or standalone file that provides its own `Eq` sets `noPrelude = true;` (or `--no-prelude`) and marks its trait with `@lang("eq")`, importing any other needed `std` modules explicitly. Two providers of the same `@lang("...")` item meeting in one build are refused as a conflict.

**Canonical names and linking.** Declarations of the entry module keep their bare names, so a standalone program and the entry module of a package produce the same names as before. A declaration of any other module is named `package$module$file$Local` in the MIR (for example `modules$geo$shapes$Point`); the file segment is present even for a collapsed module. After every module is checked and lowered on its own against the interfaces of the modules it imports, the units are linked: the same compiler-library unit selected by several modules is kept once, deduplicated by unit identity (an identical `extern fn` from two modules is likewise kept once, and a conflicting one is a link error naming both modules), an unrelated declaration of the same name with a different definition — a user/library collision included — is a link error, and the complete linked program is validated before ghosts are erased and unreachable code is pruned. Canonical template instances are compared with the same complete function-binding environment, so caller-specific ghost bindings do not duplicate an otherwise identical instance. Contracts, loop and ghost metadata remain present for validation. `tersus assumptions` for a package lists the axioms and externs of the linked program and the assumptions of every module that is not the installed standard library (see Assumptions).

A worked package is in `examples/modules/` (see `examples/README.md`): package `modules`, its entry module `app` (`app/main.tersus`, which runs), a two-file `geo` module, a `figures` module importing `geo` with a selective single-type import, a mutually recursive `parity` pair, and the single-file-collapse `units` module.

### Experimental static native packages (`lib-build` and `--native-package`)

Phase 1 static native imports let a package publish verified, compiler-version-matched Linux x86-64 library objects and let consumers validate, build, and run against them without provider source files or executable MIR:

- **Publishing (`tersus lib-build`):** `tersus lib-build <pkg-dir> [--package <name>] --export <qualified-decl> [--export ...]` elaborates the library in dependency role, validates the complete pre-filtering obligation ledger with fresh uncached proofs, emits a `-fno-lto` `ET_REL` object with explicit `__tersus_native_v1_*` export symbols and internalized private helpers (never `@export`, `@runtimeProvided`, or `extern fn`), audits it with `compiler/elf/reloc.tersus`, and atomically publishes an immutable content-addressed record (`manifest.rec` + `object.o`) under `<cache-dir>/native-artifacts-v1/records/<artifact-key>/`.
- **Source-free consumption (`--native-package <pkg>=<artifact-key>`):** Repeatable global option accepted by `check`, `build`, `run`, and `assumptions`. On every invocation the compiler re-verifies the manifest SHA-256, compiler/validator/runtime/clang compatibility, resolver and composition digests, every exported checked, native, and generated-support fingerprint, `object.o` SHA-256/length, and the `ET_REL` audit. Resolution runs before filesystem discovery (refusing competing `--package-root`, duplicate `--native-package`, or sibling roots) and reproduces exact single-file collapse, ambiguity, `package.tersus` policy, and `pub import` re-export rules while exposing only exported declarations. Multiple providers sharing a logical dependency must agree on one generation, global coherence (`@lang`, types, impls, ownership, instances, conversions) runs across all providers and consumer, `assumptions` reports combined attributed consumer + provider assumptions, and `build`/`run` link exact verified staged `.o` files with `-fno-lto` and one driver-controlled runtime followed by the final `ET_EXEC` audit. Phase 1 D4b.1 drives all boundary sites (caller loads/call/aliasing-safe `sret`, external `declare`, callee `define`/prologue/return) from one `NativeCallShape`, widens direct calls to closed scalars, `Addr<T>`, tuples/sized arrays (including `(Addr<Int>, Bool)` and leading `sret` aggregates), and explicit System-specialized `List<Int, System>`, rejects provider-internal non-direct uses (`Constant::CFn`, trampolines, closure thunks) of exports whose boundary and private conventions differ, binds explicit checked `Drop`/`Clone`/`Deref` support conventions (with `Drop` as an in-place owned pointer, never `Shared`) into `nativeFingerprint` and manifest verification, and Phase 1 D4b.2 additionally preserves source lifetime parameters (`'a`, `'b`), explicit outlives constraints (`'a: 'b`, `where` lifetime bounds), multi-origin `from(a, b)` (order-independent matching against MIR), `headOf`, held-loan structs/tuples (`View<'a>`, `(&'a Int, &'b Int)`), field-scoped `writes(p.x)`, ghost parameters/result placeholders and linear `Block<Int, System>` permissions (erased to 0 machine ABI slots while preserved in checked contracts/ownership), update-dependent `define`s, guarded partial `/` and `%` in `define`, and total `F64`/`F32` float contracts across `CheckedInterface`, `tersus-checked-export-v3` manifests, and synthesized `AstInterface` blocks; private proof closure (`define`-only helpers / rules / invariants / measures -> D4b.3), partial list/array `get(...)` in contracts, float arithmetic in contracts, non-System regions, and first-class callables remain deferred.

## How Validation Works

Checking every proposition a real program could need is not feasible, so validation is a bounded search that is sound but incomplete:

1. **Heuristics do the common work.** The validator tries, without any help from the program: equalities between terms and their parts, integer comparisons (see Arithmetic), evaluation of builtins on known values, `forall` facts at the elements the program reads, the facts that function contracts export (and nothing else about a callee, see Function Contracts), and the invariants of a loop that follow from how its counters and lists start and change (see Inferred invariants). Each search is bounded: a fixed number of `forall` instantiation rounds, and a fixed number of case splits.
2. **Whatever they cannot prove is rejected.** A statement is never accepted on a guess. When the search runs out, the validator reports the clause it could not prove, in the words it was written in, and the function it is in (`Could not prove: x > 0 (in f)`; the bounds of a `get` are `index >= 0` and `index < size(list)`, and a cast is `value is E::V`), which means "not provable by these heuristics", not "false". An obligation that no clause states is reported by where the proof stopped (`Could not prove: an obligation could not be proved by the Tersus validator (in <function>, block <n>, step <n>)`). A `checkRel` over concrete values that do not stand fails the same way.
3. **The program supplies the rest.** You move the proof context closer to the goal until the heuristics can finish, with:
   - an intermediate `affirm` (proved, then available as a fact),
   - `define`, which names a term so it exists in the context,
   - `rewrite` with `eval`, `evalAll`, `refl`, `checkRel`, or your own `axiom` and `proof` rules,
   - a stronger input contract, output contract or loop invariant.

```tersus
fn f(l: List<Int>) -> Int [{ affirm size(l) > 3; affirm forall j in 0..size(l): get(l, j) = 0; }] [{ }] {
    define v = get(l, 1);   // puts the term get(l, 1) in the context, so the forall is used at 1
    affirm v = 0;           // without that term nothing mentions an element of l
    return 1;
};
```

A `forall` fact is only used at elements that appear in the context, so naming one with `define` or in an earlier `affirm` is how you ask for it. Facts you add with `axiom` are assumed, not checked, so they are the part of a program to review.

### What a check sees

A check does not search every fact of its path. It walks out from the terms of its goal over the facts that mention them, and proves the goal from the facts it reaches, its slice:

- **The walk is charged for its work**: each fact it looks at and each term of a fact it keeps. It tries budgets of 64, 128, 256, 512 and 1024 units, each a fresh walk at most 8 steps out from the goal, and the first that proves the goal wins. A constant (`0`, `true`) is reached but never walked through, and a term with more facts than the budget allows (a hub, such as a parameter every later line mentions) is kept but not expanded.
- **Everything else runs on the slice too**: `forall` instances, case splits, linear arithmetic, and the checks the loops and branches make. For a goal that reads a list or a memory block, the slice also follows back the chain of writes that made it, within a budget of its own. One check admits at most 3,008 units of work, however much other code the function has.
- **Code after an assumption whose nearby facts contradict each other is not checked**: the body of `while false`, an empty `forall` range, a `match` arm that cannot run, the rest of a function whose input contract is contradictory. Only a contradiction one cheap walk (64 units) from the assumed condition counts.

So a fact a goal needs has to be within its reach. An `affirm` close to the goal is the simplest help, and along a long chain of steps an `affirm` every few steps carries the fact forward, each proved from the one before:

```tersus
fn f(x: Int) -> Int [{ affirm x >= 0; }] [{ affirm return > x; }] {
    a = x + 1;
    b = a + 1;
    c = b + 1;
    affirm c > x;        // a stepping stone, proved from the three steps above it
    d = c + 1;
    e = d + 1;
    g = e + 1;
    return g;            // return > x follows from g > c and the stone
};
```

The same holds after operations on a memory block: each gives a new permission tied to the last, so what a later `free` needs (`start(b) = 0`, `cap(b) = extent(origin(b))`, `count(b) = n`) may have to be affirmed part way, close to the allocation (the `arena` of `examples/addresses.tersus`).

More facts do not always help: every `affirm` adds a fact to each term it mentions, so many affirms about one term can make it a hub the walk no longer expands. Affirm what the next goal needs, about the terms it uses.

The bound is per check, and a step's other questions (the value or sign of a term, what a list was made of and what was read of it) are bounded the same way: a fact they need that lies beyond the nearby facts is not known, so a step can lose what a later check needs, and an `affirm` near the use states it again. Validating a program still does work that grows with the facts of a function: indexing them once per block, copying them for a `forall` check and merging the states where paths meet. Validation time is therefore not linear in the length of the code.

## Values

Tersus currently has four runtime value categories:

- Integers: `0`, `1`, `42`
- Lists of one element type: `[]`, `[1]`, `[3, 6, 9]`, `[true, false]`, `[[1, 2], [3]]`. Elements may be arbitrary expressions: `[x, f(x), x + 1]`, `["a", "b"]`, records, enum values, tuples and nested expression lists. Elements are evaluated from left to right, exactly once. A non-Copy element is moved into the list; write `clone(x)` to keep it. Lists containing only literal values retain their constant representation and proof facts.
- Booleans: `true`, `false`
- Functions: builtin functions from the standard library or user-defined functions

Boolean values can also be produced by relation expressions such as `x < y`. The condition of an `if` consumes them.

Integer literals can be negative: `-1`, `[-1, 2]`.

### Integers

`Int` is a 64-bit signed integer, from `-9223372036854775808` to `9223372036854775807`.

- A literal outside that range is a parse error (`Integer literal out of range`).
- Checked `+`, `-`, `*` and `/` whose result can leave `[MIN(T), MAX(T)]` (including `9223372036854775807 + 1` and `-9223372036854775808 / -1`) are rejected at compile time by the validator rather than trapping or silently wrapping at runtime. `%` cannot overflow (with divisor proven non-zero). Use explicit wrapping (`+%`, `-%`, `*%`) or saturating (`+|`, `-|`, `*|`) operators when wrap-around or clamping semantics are intended.
- Inside proof contexts (`affirm`, `define`, `rewrite`, `invariant`, `shrinks`), arithmetic is mathematically unbounded. Checked arithmetic in runtime and `ghost` code proves its result stays in `[-9223372036854775808, 9223372036854775807]` using bounds or preconditions (`affirm n < 9223372036854775807;`); inside a `ghost fn`, unnamed arithmetic temps that only feed comparisons or further exact arithmetic remain exact.

## Types

Every value has a type, and programs are type checked before they are validated:

- A declared struct or enum, such as `Node` or `Shape`,
- `Int`, `Bool`, and `List<T>` for any element type `T`, such as `List<Int>`, `List<Bool>` or `List<List<Int>>`. All the elements of a list have the same type, and `[]` takes its element type from how it is used. A variable holding `[]` has one type for its whole life, so `e = []` cannot be pushed an `Int` once and a list later,
- `Array<T, N>`, a sequence of `N` elements of `Int`, `Bool` or arrays, held inline, with the size part of the type: `Array<Int, 3>`, `Array<Bool, 8>` or `Array<Array<Int, 3>, 2>` (see Arrays). Two arrays are of one type only if they have the same size, and an array is never a `List`,
- `Byte`, a whole number from 0 to 255 that is a type of its own (see Bytes), and
- `fn(Int, Int) -> Int` for a function value.

A function writes the type of each parameter and of its return value. A local variable takes the type of its first assignment, and assigning a different type to it later is an error. Every `return` of the program itself (outside any function) must have the type of the first, as `if c { return 1; } else { return false; };` has none.

### Function values

A `fn` value is a thin code pointer. A call through it checks the input
contract and assumes the output contract of its **type**, not the contracts of
whichever functions the pointer could hold. A plain `fn(Int) -> Int` asks
nothing of its argument and promises only the type of its result.

```tersus
fn step(n: Int) -> Int [{ affirm n >= 0; }] [{ affirm return = n + 1; }] {
    return n + 1;
};
let next: fn(x: Int) -> Int [{ affirm x > 0; }] [{ affirm return > x; }] = step;
r = next(41);
affirm r > 41;
```

The conversion is checked independently of the context where it appears. The
type's input contract must imply the function's input contract. Under those
inputs, the function's output contract must imply the type's output contract.
Parameter names on the two sides bind by position, and `return` names the
result only in the output contract. Inference of a plain `fn` does not hide a
needed input contract: `let next = step;` above is refused, even when `next`
is not called. A function type can be stored in a concrete field or returned;
parenthesize a contracted return type to distinguish its clauses from the
outer function's contract.

Function type clauses currently support relational `affirm`s over `Int`
arithmetic (`+`, `-`, `*`), `Bool` equality, and `size` of sequences. They may
name only the formal arguments and, in the output, `return`. Indirect calls
with update parameters, reference-bearing inputs other than a shared loan of
reference-free data, reference results, or permissions are not supported.
Diverging functions cannot be converted to pointers. Potential cycles through
indirect calls are refused even if a known target has `shrinks`: the pointer
type does not carry a decreases clause. Use a direct call for recursion that
relies on `shrinks`. Contracted function types cannot be used as nominal
generic type arguments.

### Boxed closures

`Closure<fn(...) -> R>` owns its captured environment. It is not a `fn`
pointer and it is neither `Copy` nor `Clone`. For example, an annotated
binding can take ownership of a static closure:

```tersus
offset = 40;
let callback: Closure<fn(Int) -> Int> = move fn(x: Int) -> Int => x + offset;
return callback(2);
```

A boxed call borrows the owner rather than consuming it; `ClosureMut` instead
takes an exclusive loan, so consecutive calls can update the same captured
state. The signature is the contract at the call site; conversion must prove
that the callable meets it. The environment cannot contain borrowed references,
including references in stored fields or elements, or user-held permissions.
A compiler-provided `List` or `Box` can move into the environment as a whole
when its elements satisfy the same capture rule. Moving a capture does not
clone it, and dropping the closure drops its captures. See
[`stored_callbacks.tersus`](examples/stored_callbacks.tersus) for list, field,
and return storage.

`ClosureOnce<fn(...) -> R>` and `SendClosureOnce<fn(...) -> R>` consume the
box when called. Dropping either without a call drops its environment instead.
`SendClosureOnce` is a distinct type for owned jobs. The compiler checks its
capture while that capture is still typed, before erasing it into the box.
It refuses `Rc<Int>`, `Arc<Cell<Int>>`, and generated invariant state whose
transferability has not been established. It cannot be made from an already
boxed `ClosureOnce`. This type does not promise that a reference to the box can
be shared across threads. Existing thread and pool APIs keep their current
types and capture rules.

`Closure`, `ClosureMut`, `ClosureOnce` and `SendClosureOnce` are builtin type
names, like `Array`, `Addr`, `Block` and `Uninit`: a struct, enum or trait
declared with one of them is refused (`Closure is a builtin type and cannot be
a struct name`).

### Thread-safety bounds

`T: Send` asks whether ownership of a value of type `T` can cross threads.
`T: Sync` asks whether threads can safely share access through `&T`. The compiler
derives these bounds; an explicit `impl Send` or `impl Sync` is refused.
For example, a generic API that will hand ownership to a worker can declare
`T: Send` instead of assuming that a move is enough.

A bound does not extend a loan, change an allocator region, or grant permission
to read memory. A fractional `Block<T>` can leave access on another thread,
so moving the permission does not prove exclusive access to `T`. An ordinary
`Cell<Int>` is not `Sync`. Erasing a callable into plain `ClosureOnce` does not
establish a `Send` bound, even though existing thread APIs retain their previous
checks. Use a checked `SendClosureOnce` when an explicit worker-box type is
required.

```tersus
fn scale(values: List<Int>, factor: Int) -> List<Int> {
    out = [];
    i = 0;
    while i < size(values) [{ affirm i >= 0; }] shrinks size(values) - i {
        out = push(out, get(values, i) * factor);
        i = i + 1;
    };
    return out;
};
```

The builtins have these signatures: `size : fn(List<a>) -> Int` (`a` is any one type, chosen anew at each use), `first` and `last : fn(List<a>) -> a`, `get : fn(List<a>, Int) -> a`, `push : fn(List<a>, a) -> List<a>`, `set : fn(List<a>, Int, a) -> List<a>`, `array(n, x)` of type `Array<a, n>` for a constant `n` (a size that is a constant cannot be written as a signature), `+ - * /` on `Int`, `=` and `!=` on two values of the same type (any type but a function), and `< <= > >=` on `Int`. `size`, `first`, `last`, `get` and `set` also take an array in place of the list, with `Array<a, n>` for `List<a>` in the signature (and `set` giving the same `Array<a, n>`): which one is meant is decided by the type of the first argument. (A builtin used as a value, such as `h = size;`, is the one for lists.) A mismatch is reported before anything runs:

```
Type error: argument 1 of size: expected List<?>, got Int
Type error: returned value: expected Int, got List<Int>
```

A proof is a `Bool` expression and is checked the same way. The bodies of `axiom` and `proof` rules are not type checked (their parameters have no types), and a proof may name a proof variable exported by a called function's contract without the checker knowing its type.

## Structs

A struct is a named record whose fields are fixed at compile time. It is declared before it is used.

```tersus
struct Node { value: Int, prev: Int, next: Int };

n = Node { value: 1, prev: 0, next: 2 };   // every field, in any order
v = n.value;                               // read a field
m = Node { next: 3, ..n };                 // a new Node: next replaced, the rest copied from n
```

- A literal gives every field, or names the fields that change and ends with `..base` to copy the rest. The base must be a value of the same struct. A missing, repeated or unknown field is a parse error, so is a `..base` that has nothing to copy, and so is a struct named `Int`, `Bool` or `List`.
- Structs are values. `Node { next: 3, ..n }` builds a new struct and leaves `n` unchanged. Direct field mutation (`n.next = 3;`, nested paths such as `a.b.c = 9;`, tuple parts `t.0 = 7;`, `Box` fields `b.x = 5;`, and proven enum variant fields `(s as Shape::Circle).radius = 5;`) updates a field of a local variable or `&mut` parameter in place without cloning sibling fields (dropping only an overwritten owning field). Value semantics still hold: copying a struct into another variable (`i = o.inner; i.x = 5;`) mutates only `i`, not `o`. Direct field mutation enforces field privacy, struct invariants (including enclosing structs), `writes(...)` bounds on `&mut` parameters, borrow/move/linearity rules, ghost non-interference, and `with` region scoping; it is refused on `&T` parameters, `with` targets, and fields reached through a `Deref` impl. A struct is held where it is made, as its fields (natively, the words of its fields in the frame of the function, in another struct, or in a list), so a struct or an enum costs no allocation, and giving one to a function gives it a copy.
- `=` and `!=` compare structs field by field when the struct says so with `impl Eq for T { };` (see Equality), and a struct can hold any type, including lists and other structs declared earlier. A struct cannot hold itself (it would have no size); it holds the recursion in a `Box` (see Box).
- Field reads and literals work in proofs too, so a contract can say `affirm return.next = target;`.
- The validator treats a literal as a constructor applied to its fields. Reading a field of a literal gives the field (`Node { next: 3, ..n }.value` is `n.value`), two equal constructions agree field by field, and so an update's other fields are known without a `forall`. A value of a struct is that constructor applied to its own fields (`n = Node { value: n.value, prev: n.prev, next: n.next }`, which the validator knows of every local of a struct type), so two structs whose fields are all known to be equal are equal, and a struct with a field that differs from another's differs from it.

```tersus
fn relink(n: Node, target: Int) -> Node [{ }] [{ affirm return.next = target; affirm return.value = n.value; }] {
    return Node { next: target, ..n };
};
```

Lists of structs work like any list: `set(nodes, i, Node { next: 5, ..get(nodes, i) })` changes one element, and the `forall` frame of `set` says the others are unchanged. See `examples/structs.tersus`.

### Invariants

A struct can say what every value of it meets. The invariant is written after the fields, with the names of the fields, and is proved where a value is made and assumed for every value that is given:

```tersus
struct Range { lo: Int, hi: Int } invariant [{ affirm lo <= hi; }];

fn width(r: Range) -> Int [{ }] [{ affirm return >= 0; }] {    // r.lo <= r.hi is known, with no contract to say it
    return r.hi - r.lo;
};

fn widen(r: Range) -> Range [{ }] [{ }] {
    return Range { lo: r.hi + 1, ..r };                            // refused: Could not prove: lo <= hi
};
```

- **Where it is proved**: at every literal, `..base` update and constant of the struct, with the names of the fields standing for the values it is made of (`Could not prove: lo <= hi`). A struct is only ever made there, so no value breaks it.
- **Where it is assumed**: for a parameter, the result of a call, an assignment, a field that is read (a `Range` inside another struct has its own invariant) and in a loop, so a contract or a loop invariant never repeats it. It is also known to the contracts of a function, so `affirm width(r) >= 0` can be proved from it.
- **A struct with types** has one invariant for every type (`struct Vec<T> { ... } invariant [{ affirm len >= 0; }]`), and it can use `size`, `get` and the functions of the program (see Functions In Contracts). It cannot use the sizes of the struct (`Packet<n>`) yet.


## Enums

An enum is a type with several variants, each with its own named fields (or none). A variant is written `Enum::Variant`.

```tersus
enum Shape {
    Circle { radius: Int },
    Rect { width: Int, height: Int },
    Empty,
};

s = Shape::Circle { radius: 4 };
e = Shape::Empty;
affirm s is Shape::Circle;       // `is` tests the variant, in an expression or a proof
```

A `match` takes a value apart. Every variant needs an arm, and an arm binds the fields it names (it may leave fields out):

```tersus
fn area(s: Shape) -> Int {
    return match s {
        Shape::Circle { radius: r } => r * r * 3,
        Shape::Rect { width: w, height: h } => w * h,
        Shape::Empty => 0,
    };
};

match s {                                   // as a statement, the arms are blocks
    Shape::Circle { radius: r } => { total = r; },
    Shape::Rect { width: w, height: h } => { total = w; },
    Shape::Empty => { },
};
```

- Half-open integer range expressions (`a..b`, binding tighter than relational operators `=`, `!=`, `<`, `<=`, `>`, `>=` and looser than bitwise/shift/arithmetic operators so `a + 1..b * 2` and `r = 2..6` work without extra parentheses) construct a `Copy`/`Clone`/`Eq` `Range { start: Int, end: Int }` value via `@lang("range")` (`std::ops::Range`, re-exported in the prelude and in `std::iter`). Empty ranges (`end <= start`) report `len() = 0` and `isEmpty() = true`. With `import std::iter { FiniteIterator, IndexedIterator, IntoIterator, rangeIter }`, `(a..b).intoIterator()` and `rangeIter(a..b)` produce an exact `IndexedIterator` (`RangeIter`). Chained `a..b..c`, open-ended `..b` / `a..`, and expression-position `a..=b` are rejected at parse time (inclusive `..=` remains pattern-only).
- An expression `match` can initialize a new variable and compose with other expressions: `let area = match s { ... };`, `f(match s { ... })`, `(match s { ... }, n)` and `[match s { ... }]`. Each arm supplies a compatible result type; only the selected arm runs. A block arm used as an expression ends in a result expression without a semicolon.
- Patterns support wildcards (`_`, which binds nothing and never reads its slot), name binders (`x`), `@` bindings (`name @ Pat`, binding `name` to the matched slot while matching `Pat`; parses tighter than `|` so `x @ (A | B)` binds across both alternatives while `x @ A | B` parses as `(x @ A) | B`, chains right-associatively as `x @ y @ Pat`, rejects `_ @ Pat`, preserves bare-variant rejection on `Some @ _`, is transparent to Maranget coverage, allows any inner binders on `Copy` or shared `&T` slots, and requires all inner binders to be `Copy` on owned non-`Copy` or `&mut T` slots, emitting inner `Copy` projections strictly before binding/moving/reborrowing `name`), `Bool` literals (`true`, `false`), integer literals (`0`, `-1`, `0xff`, `255u8`, `-128i8`, `18446744073709551615u64`, etc.), half-open ranges (`a..b`, matching `a <= x && x < b` with `a < b`), and inclusive ranges (`a..=b`, matching `a <= x && x <= b` with `a <= b`; open `a..`/`..b`/`a..=`/`..=b` are rejected, and `..=` is pattern-only and rejected in `for`/`forall` loops) across all ten `<=64-bit` integer types (`Byte`/`U8`, `I8`, `I16`, `U16`, `I32`, `U32`, `Int`/`I64`, `ISize`, `U64`, `USize`; unsuffixed endpoints coerce to the scrutinee's integer type, suffixed endpoints must match the scrutinee and agree across range bounds, and negative unsigned or out-of-domain endpoints are rejected), UTF-8 string literals (`""`, `"GET"`, `"caf\u{e9}"`, `"\0\n\"\\"`) matching `Str<'a>` and `String` (plus `&`/`&mut`/`Deref` wrappers like `&String`, `Box<String>`, `Rc<String>`, non-consuming on owned `String`; string ranges `"a".."z"` / `"a"..="z"` are rejected), ordered or-patterns (`p | q`, both top-level and nested inside tuples, sequences, constructors, `if let`, `while let`, `let ... else`, and irrefutable `let`; leading/trailing/empty `|` and `||` are rejected, and all alternatives must bind the exact same names with compatible types, borrow modes, and ghostness), grouping (`(p)`), unit (`()`), tuples (`(p,)`, `(p, q, ...)`), sequence patterns (`[]`, `[x]`, `[a, b]`, `[first, ..rest, last]` over `Array<T, N>`, `Slice<'a, T>`, and `List<T, a>` (recognized by `@model(slice)` and `@lang("list_literal")`, not by name), with at most one `..` / `..rest`, rejecting `.._` and `rest @ ..` with hints; named `..rest` binds a `Slice` over `Slice`/`List` and is refused on inline `Array<T, N>`; `SliceMut` matches via `.asSlice()`), and nested struct or variant constructors with field shorthand (`Point { x, y }`), explicit subpatterns (`Box { item: Option::Some { value } }`), implicit partial named fields, and an optional single trailing `..` (`Point { x, .. }`). `_` is matched contextually in patterns (leaving `atomic_invariant`/`local_invariant` and existing identifier rules unchanged). Bare enum variants (`A` or `A { x }`) are refused with a qualified spelling suggestion (`E::A`); bare struct names match the struct.
- Flat constructor matches elaborate to an `if` chain of `is` tests; structural, nested, scalar, string, or-, sequence patterns, and guarded match arms (`PAT if CONDITION => ...`, supported on `match` statement and expression arms only — never `if let`, `let`, `let ... else`, or `while let`) are checked for exhaustiveness and redundant arms/alternatives by lazy column-by-column typed matrix specialization (treating `Bool` as a 2-constructor family, all ten `<=64-bit` integer types via overflow-free disjoint closed-interval partitions over each type's exact `[domainMin, domainMax]` so full-domain coverage is exhaustive without `_`, `Str`/`String` as an infinite domain requiring a wildcard/binder arm with shortest uncovered ASCII witness synthesis `""`, `"a"`, ..., `|` without forming the Cartesian product, constant `Array<T, N>` as `N` independent columns with zero runtime length check, `Slice`/`List`/generic `Array` via length-partitioned specialization `0..=K_max` plus an open tail, and guarded arms as contributing zero coverage even when `if true`, reporting a concrete missing witness such as `[_, _]` or redundant arm/alternative, with deterministic complexity and decision-graph emission budgets) and lower through a checked decision DAG (`MatchPlan` / `MatchPlanExpr` / `LetElsePlan` / `WhileLetPlan`) using validator-modelled primitive comparisons (never user `Eq`, lowering `a..=b` via `lo <= x && x <= hi` without computing `hi + 1` and omitting tautological endpoint checks, and grouping string patterns by length via `$len = L` with zero byte loads for `""`, inline byte checks for `1 <= L <= 8`, and direct non-trait `Str::same`/`String::eqStr` calls over `.rodata` `StaticBytes` for `L > 8`, falling back to inline bytes up to 64 B under `--no-prelude`), zero-clone `&T` element borrows for non-`Copy` types, validator-proved length facts, read-only `$match` guard-view peeks (rejecting writes, `&mut` borrows, moves of non-`Copy` values, `return`, `await`, `extern`/`async` calls, mutating/consuming closures, and effectful builtins, and falling through on a false guard to the next **arm**, never a later alternative of the same arm's or-pattern), per-alternative `DecisionBind` commits into shared binder locals (carrying the guard's boolean proof fact into the arm body, unioning reference `from` origins, and preserving Drop/loan checks across predecessors), and a single shared arm body without re-evaluating `Deref::deref`.
- What an arm binds, and any variable first assigned in it, is local to the arm. A bound name hides a variable of the same name outside the match, which keeps its value. The value matched is read once.
- A struct can be matched as the only variant of its type: `match p { Point { x: a } => a }` or `match p { Point { x } => x }`.
- An enum cannot hold itself (it would have no size), but it can hold a `Box` of itself: `enum Tree { Leaf, Branch { left: Box<Tree>, value: Int, right: Box<Tree> } }`, and a function over a tree recurses on its parts (see Box).
- Equality `=` is structural, and `x != y` is proved for values built by different variants or with different fields, or known to be different variants (`affirm a is S::A; affirm b is S::B;`). A value that `if v is S::A` found to be a variant is that variant built from its own fields, so two of one variant whose fields are equal are equal; and one that the tests have found to be none of the other variants of its enum is the one that is left, so the last arm of an `if` chain over the variants can cast to it without a test of its own.
- Fields of an enum value are read after a **cast** to the variant that has them: `(s as Shape::Circle).radius`. Several variants may have a field of the same name, so `s.radius` alone does not say which variant is meant, and it is a type error on an enum value (it works on a struct). The cast has the type `Shape::Circle`, which can be written as a parameter type (`fn r(c: Shape::Circle)`), and a value of that type can be passed where a `Shape` is wanted but not the other way round.
- A cast is checked by the validator and does nothing when the program runs. The validator demands the proof that the value is that variant, the way `get` demands an index in range: an `affirm s is Shape::Circle;` in a contract, an earlier `affirm`, an `if s is Shape::Circle`, or a value built as a `Shape::Circle`. A cast it cannot prove is a validation error (`Could not prove: value is Shape::Circle`). If a wrong cast reaches execution anyway, the behaviour is undefined: this interpreter does not check the cast, and reading a field that the value does not have is an error that says so. What a program computes never depends on the proofs, so proofs could be used to speed a program up but not to change what it does.
- A contract can demand a variant without a cast, `[{ affirm o is Opt::Some; }]`, and the caller has to show it. Updating a variant, `Shape::Rect { width: 10, ..s }`, copies the other fields from `s as Shape::Rect`, so it asks for the same proof.

See `examples/enums.tersus`.

## Box

`Box<T>` holds a value `T` of any type that has a size apart from where it is used, and is what a type that contains itself holds its recursion in. It also holds an array of no size, which can only be behind a pointer (see Arrays). A type cannot hold itself by value, since it would have no size; the declaration is refused (`Tree holds itself, so it would have no size: hold the recursion in a Box, as in Box<Tree>`). A `List<Tree>` would also do, since the elements of a list are kept apart.

```tersus
enum Tree {
    Leaf,
    Branch { left: Box<Tree>, value: Int, right: Box<Tree> },
};

fn sum(t: Box<Tree>) -> Int shrinks t {
    return match t {
        Tree::Leaf => 0,
        Tree::Branch { left: l, value: v, right: r } => v + sum(l) + sum(r),
    };
};

leaf = Box::new(Tree::Leaf);
return sum(Box::new(Tree::Branch { left: leaf, value: 2, right: Box::new(Tree::Leaf) }));
```

- **`Box::new(x)`** holds `x` in a Box; `Box::unbox(b)` gives back what a Box holds. They are written as calls and cannot be used as values (`h = Box::new` is an error).
- **A Box has the value of what it holds.** It changes where the value lives, not what it is: `Box::new(p) = Box::new(q)` compares `p` and `q` (with the Eq of what they hold, see Equality), the validator reasons about a Box as about its contents, and `Box::unbox(Box::new(x))` is `x`. `Box<Tree>` and `Tree` are different types, and neither is used for the other.
- **A Box is looked into through `Deref` (`type Target = T;`) where a struct or an enum is looked at.** `Box<T>` implements `Deref` in `std::core::types` via `Addr::getRef(self.addr, 0, self.blk)`, returning `&T from self`. A field of a boxed struct is read as `b.x`, the base of an update can be a Box (`P { x: 9, ..b }`), `b is Tree::Branch`, `b as Tree::Branch` and `match b { ... }` read through `&T` (to move non-`Copy` fields out of a Box, unbox it with `Box::unbox(b)`), and `shrinks b` is the shrinking of a value that loses a field at a time. A function over the contents of a Box is called on `Box::unbox(b)`, as in `Box::unbox(b).total()`. Any user type implementing `Deref` is looked into the same way (see Deref).
- **What a Box can hold.** Any type that has a size: a struct or an enum, an `Int` or a `Bool`, a list, an array of a size, another Box (`Box::unbox(Box::new(3))` is `3`). An array of no size, `Array<T>` or `Array<T, ?>`, is held only behind a Box (see Arrays), and `Box::unbox` cannot take one out, since it would not know how much to take.
- **A Box of an array is looked through by `size`, `first`, `last`, `get` and `set`**, which work on it as on the array (`set` gives the Box back with the element changed, in place when nothing else has the Box).
- **Where a Box lives.** Natively a struct or an enum is not on the heap: it is held where it is made, as the words of its fields (an enum a word that says the variant and then the fields of that variant), in the frame of a function, in a field, or in a list, and copied by value. A `Box` is what puts one on the heap, and the pointer to it is one word (`Box<T, A>` in `lib/std/core/types.tersus` with storage helpers in `lib/std/core/storage.tersus`, see Lists In Native Code), so a type that holds itself holds it in a `Box` (or at an `Addr`); the list is the other thing on the heap. A `List<T, A>` holds three words inline: the address, the number of elements, and the capacity (with `BoxSlice<T>` wrapping heap-allocated runtime-sized arrays).

## Tuples

A tuple is several values as one: `(A, B)` is a type, `(a, b)` a value, and `t.0`, `t.1` its parts. `(x, y) = e;` takes a tuple apart, each part to a name, and each part is moved on its own, so a tuple of values that are not Clone can be taken apart. A function returns several values as a tuple. A tuple may have any number of parts (`0`, `1`, `2`, ...). Parentheses alone only group (`(A)` is `A` and `(a)` is `a`), so a tuple of one part is written with a trailing comma, as its type `(A,)`, its value `(a,)` and its taking apart `(x,) = e;` (`(x) = e;` is refused). `()` is the tuple of no parts, as a type and as a value, and a trailing comma after the last of several parts is allowed (`(a, b,)`).

```tersus
fn divide(a: Int, b: Int) -> (Int, Int) [{ affirm b > 0; }] [{ affirm return.0 = a / b; }] {
    return (a / b, a % b);
};

(q, r) = divide(17, 5);
return q * 10 + r;   // 32
```

- **A tuple is a first-class built-in product type** (`Type::TTuple(List<Type>)` in the codec and MIR, with positional parts `0`, `1`, ...): it is laid out with C-struct alignment, supports arbitrary arity (with no reserved `TupleN` struct names), is `Copy` when all of its parts are, and is `NoRef` when all of its parts are. Traits may be implemented for tuple types (`impl<A: Eq, B: Eq> Eq for (A, B)`), and the standard library provides `Clone`, `Eq`, and `Hash` for tuples of arity 0 through 4 (`()`, `(A,)`, `(A, B)`, `(A, B, C)`, `(A, B, C, D)`), so tuples can be compared with `=`/`!=` and used directly as `HashMap`/`HashSet` keys. A tuple prints in tuple syntax (`()`, `(3,)`, `(3, 2)`).
- **A part can be `ghost`** (`(Addr<T>, ghost Block<T>)` or `(Int, ghost Held)`): a part that is a permission or a `ghost` type is erased with it (see Addresses and permissions and General ghost types below).

## General ghost types and ghost functions

In addition to `Block<T>`, user-defined types and functions can be declared `ghost` (`CONCURRENCY_PROOFS.md`, Phase 1):

- **`ghost struct`, `ghost linear struct`, `ghost enum`, `ghost linear enum`**: validated with full invariants, contracts, and (when `linear`) `MirMoves` once-per-path linearity, then completely erased by `lib/mir/erase/` before ownership and LLVM emission (zero runtime bytes, zero runtime instructions; `impl Drop` is refused on ghost types).
- **`ghost fn`** (top-level, inside an `impl`, or inside a `trait` as either a required or default method): pure, terminating (`~` is refused, `ghost async fn` is refused, `&mut` to runtime values is refused, world/IO/atomic/memory-mutating builtins are refused) functions whose definitions, trait stubs, trait check wrappers, monomorphized default copies, and calls are completely erased before codegen. Inside a `ghost fn`, branching (`if`, `while` with `shrinks`, `match`) on ghost values is permitted. In trait implementations (both concrete and bounded), `ghost`-ness must match the trait declaration exactly (implementing a `ghost fn` trait method requires `ghost fn`, and implementing a non-ghost trait method forbids `ghost fn`); cycles across ghost trait/default methods without a `shrinks` measure are refused after monomorphization, and calling a `ghost fn` trait method from runtime code (concretely or through a generic bound) is refused.
- **Ghost annotations and non-interference**: `ghost` may prefix parameters (`ghost h: Held`), return types (`-> ghost Held`), struct fields (`ghost tok: Held`), tuple parts (`(Int, ghost Held)`), bindings (`let ghost h = ...;`, `ghost h = ...;`, `(x, ghost h) = ...;`), and expressions (`return ghost Held { ... };`). Runtime values may flow into ghost expressions, but outside of proofs and `ghost fn` bodies, ghost values may never control runtime branching (`if`/`while`), flow into runtime variables, return from runtime functions, or be passed to runtime parameters, runtime fields, or runtime collections.

## Addresses and permissions

Memory can be managed by hand, and what makes it safe is proved in ordinary code, with no mark on the code that does it. A pointer is two values (see POINTERS.md):

- **`Addr<T>`, the address** of a `T`: a word that is Copy, compared with `=`, kept anywhere and offset, and that allows nothing by itself;
- **`Block<T>`, the permission** to a run of slots of `T` at an address: a *ghost* value, which only the validator has and which is erased before the program runs, and a *linear* one, which is used exactly once. Every operation on memory is given it.

```tersus
(p, b) = Addr::alloc(2);            // two empty slots, and the permission to them
b = Addr::write(p, 0, 10, b);       // the permission after the write
b = Addr::write(p, 1, 20, b);
x = Addr::get(p, 1, b);             // 20: a view of the slot, which stays filled
(y, b) = Addr::take(p, 0, b);       // 10, taken out: the slot is empty after
b = Addr::dropValue(p, 1, b);       // the value of the slot dropped where it is
return x + y + Addr::free(p, b);    // free gives 0
```

**What the validator knows of a permission** `b`, which a contract, an `affirm`, an invariant or a `define` says (the program cannot use them as values):

| Function | Is |
|---|---|
| `base(b)` | the address of slot 0 |
| `cap(b)` | the number of slots |
| `filled(b, i)` | whether slot `i` holds a value (`filled(b, i) = false` or `!filled(b, i)` says it is empty) |
| `at(b, i)` | the value in slot `i`, when it is filled |
| `count(b)` | how many slots are filled |
| `origin(b)` | the allocation the block is part of |
| `start(b)`, `extent(origin(b))` | where the block starts in its allocation, and how long that is |
| `frac(b)`, `full(b)` | the block's positive fractional ownership weight and the full exclusive weight (`1073741824`) |

`affirm whole(b);` (and `assume whole(b);`) expands the prelude proof predicate `pred whole(b)` exported from `std::core::types`: it asserts the three facts `start(b) = 0`, `cap(b) = extent(origin(b))`, and `frac(b) = full(b)`. User-defined `pred` declarations are likewise exported across modules and imported by name. `filled(b, i)` and `at(b, i)` are elements of two ghost arrays, so what the validator knows of arrays (`forall`, and what `set` keeps) it knows of them.

**Fractional sharing and cross-thread access.** `Block::share(b, k)` (with `0 < k < frac(b)`) splits a permission into two shares `(r1, r2)` over the same slots with `frac(r1) = k` and `frac(r2) = frac(b) - k`; `Block::unshare(r1, r2)` rejoins shares of the same slice with `frac(return) = frac(r1) + frac(r2)`. `Addr::get` requires only `frac(b) > 0`, whereas `Addr::write`, `Addr::take`, `Addr::dropValue`, `Addr::dropRange`, `Addr::resize`, `Addr::free`, and `Block::cast` require `frac(b) = full(b)`. `ReadSlice<E>` (in `std::thread`) pairs a fractional share with `ScopedThread::spawn` for race-free concurrent OS-thread reads and exact share recovery on `join()` with zero runtime overhead.

**The operations.** `p` is the address the permission is for, and `i` a slot of it (each operation needs `base(b) = p` and `0 <= i < cap(b)`):

| Operation | Needs besides | Gives |
|---|---|---|
| `Addr::alloc(n)` | `n >= 0` | `(p, b)`: `n` empty slots of a new allocation, whole |
| `Addr::get(p, i, b)` | slot `i` filled | `at(b, i)`, a view: `b` is lent, and the view is gone once `b` is changed or freed |
| `Addr::write(p, i, x, b)` | slot `i` empty | the permission with `x` in slot `i` |
| `Addr::take(p, i, b)` | slot `i` filled | `(at(b, i), b2)`: the value, moved out, and the permission with the slot empty |
| `Addr::dropValue(p, i, b)` | slot `i` filled | the permission with the slot empty; the value is dropped (what it owns is freed) |
| `Addr::dropRange(p, i, n, b)` | slots `i..i + n` filled | the permission with them empty |
| `Addr::resize(p, n, b)` | `whole(b)`, the slots from `n` empty | `(q, b2)`: the slots moved to a new allocation of `n`, at `q` |
| `Addr::free(p, b)` | `whole(b)`, `count(b) = 0` | `0`; the memory is given back |
| `Block::split(b, i)` | `0 <= i <= cap(b)` | `(lo, hi)`: slots `0..i` and `i..cap(b)` (at `Addr::offset(base(b), i)`), of the same allocation |
| `Block::join(lo, hi)` | the same origin, `start(hi) = start(lo) + cap(lo)` | one block of both |
| `Block::cast(b)` | `count(b) = 0`, slots of the same size (a list is three words, as native code holds it), aligned no more strictly, and both layouts known: each type is sized from its own declaration (an `Uninit<T>` as a `T`), with an address, a reference or a function one word and a permission (`Block<T>`) no bytes whatever they are to, so `struct Node { next: Addr<Node> }` is sized and a type parameter behind an `Addr<T>` does not matter; a type or size parameter the slot holds by value, a type without a declaration, and a type nested more than 16 values deep are refused | the permission to the same memory as slots of another type |

`Addr::null()`, `Addr::offset(p, i)` (`i` slots further on), `Addr::cast(p)`, `Addr::toInt(p)` and `Addr::fromInt(n)` need no permission: an address alone can do no harm. The validator knows `Addr::cast(p)` only as the term `cast(p)`, not as `p`: an offset counts slots of the address's own type, so an offset of a cast address is not the same address as an offset of `p`, and casting back gives `cast(cast(p))`. The base of a block from `Block::cast(b)` is `cast(base(b))`, so the cast of the block's address is what its operations take. Every operation that gives a permission back says the rest of what it knows: the same base, size, origin and start, and the other slots as they were.

What this proves, for a program that uses no assumption: every access is in bounds, no slot is read before it is written or written over, nothing is used after it is freed or freed twice, the address given is the one the permission is for, and no value is lost when memory is freed (`free` needs every slot empty, since natively nothing records which are filled, so it cannot drop them).

- **A permission is used exactly once**: by the operation that changes or frees its memory, by giving it to a call or returning it, or by putting it in a struct or a tuple that is. One that is still held at a `return`, or held by a local that is given another value, is an error (`b is a permission given at line 1:1 that is not used: ...`), and so is a use after it was used (`b was moved`). A struct or a tuple that holds one is used exactly once too. A permission is never copied (`clone(b)` is an error) or compared, and cannot be in a list, an array, a Box, a function value, or the type given to a type parameter.
- **A permission is ghost.** It can be a local, a parameter (`ghost b: Block<T>`, or `ghost b: &Block<T>` to lend it to a function that only reads), a field (`ghost blk: Block<T>`) or a part of a tuple, and it is taken out of all of them after validation: a struct's layout is its other fields, a function that returns one returns `0`, and nothing of it runs. `ghost` is what the reader sees: the type `Block<T>` is what makes a value ghost, and `ghost` before any other type is an error.
- **A library type holds the two together**, the equation as its invariant, so that a program that uses it never writes it (`struct Buffer<T> { addr: Addr<T>, ghost blk: Block<T> } invariant [{ affirm base(blk) = addr; affirm whole(blk); }]`). `examples/addresses.tersus` has such a buffer, a `Vec<T>` on an address (any element type, no filler value, `pop` gives the element back), a buffer split between two calls of a function that fills a block it is given, and a linked list in one block.
- **A long run of operations on one block** may need what `free` needs affirmed part way (see How Validation Works, What a check sees).
- **A function given a block by value says what it keeps** of it in its contract (its base, size, origin and start, and which slots it changed), as a loop that changes one says in its invariant. What the validator knows of the block it was given can be named with `define` (`define o = origin(b);`). A function that only reads a block is lent it (`&Block<T>`) and keeps every fact without saying so.
- **Natively** an address is a 64-bit number, a slot is a value as an element of an array is (8 bytes a word), `alloc`, `resize` and `free` call the runtime's allocator, and `dropValue` and `dropRange` free what the values own. `eval` keeps a heap of its own, and reports a read of an empty slot, a write over a filled one, a use of memory that was freed, and a free of memory that still holds a value: a proved program does none of them, so this checks what a program assumes.

## Linear types

`linear struct T { ... };` and `linear enum T { ... };` declare a type whose values are used exactly once, as a permission is: a handle that has to be closed, a request that has to be answered. A value of it is used by giving it on (to a call that takes it by value, into a struct or a tuple, or by returning it) or by a function of its own impl that takes it apart (reads a field of it, or matches it).

```tersus
linear struct Handle { fd: Int };

impl Handle {
    fn open(n: Int) -> Self { return Self { fd: n }; };
    fn close(self: Self) -> Int { return self.fd; };
};

h = Handle::open(3);
return h.close();   // without the close: `h is a value of a linear type given at line 8:1 that is not used`
```

- **The check is that of the moves** (`MirMoves`), with what a value holds followed along every path: a linear value still held at a `return`, or held by a local that is given another value, is an error, and so is a use of one after it was used (`h was moved`). A struct or a tuple that holds one, at any depth of nesting, is linear with it (the walk stops at a type with a drop, which uses what it holds itself).
- **It is never copied**: `impl Clone` and `impl Copy` for a linear type are errors, and it cannot be stored in a `List`, an `Array`, a `Box`, an `Uninit`, a function value, or an unmarked type parameter (`<T>`, which carries an implicit `T: Drop` bound so generic code may drop values of `T`).
- **Passing a linear type to generic code (`T: ?Drop`)**: a generic parameter binder on a function, struct, enum, trait, trait method, or impl may opt out of the default `Drop` bound with `?Drop` (for example `fn id<T: ?Drop>(x: T) -> T` or `struct Wrap<T: ?Drop> { x: T }`, and `T: Protocol + ?Drop` or `T: ?Drop + Protocol` in either order). Inside a `?Drop`-relaxed body, `MirMoves` tracks values of `T` as abstractly linear: every value of `T` must be consumed, returned, or forwarded on every path and cannot be discarded, overwritten, or held across an `await`. `?Drop` is only allowed on generic type-parameter binders (not in `where` clauses, associated type bounds, or non-type parameters), and negative impls (`impl !Drop`) are forbidden.
- **It is an ordinary value otherwise**: held, moved and freed by native code as a struct is. A function that may not end (`~`) is not excused from using one.

## Drops

`impl Drop for T { fn drop(self: Self) -> Int { ... }; };` gives a struct or an enum a drop: a function that native code runs where a value of `T` goes out of scope (at the end of its block, when its local is given another value, or with the struct, enum, list or box that holds it), before what its fields own is freed. It is how a type that holds a permission frees its memory without a call the program writes, and a type with a drop is not linear even when it holds a permission.

```tersus
impl<T> Drop for Vec<T> {
    fn drop(self: Self) -> Int {
        return Addr::free(self.addr, Addr::dropRange(self.addr, 0, self.len, self.blk));
    };
};

fn total() -> Int {
    v = Vec::new();
    v = v.push(1);
    return v.len;    // v is dropped here: its slots are emptied and its memory freed
};
```

- **The drop is given the value** and has to use what it holds that is linear (its permission), as any function does; the validator checks it as a function with the invariant of `T` on `self`. An enum whose variant holds a linear value directly (not inside a field type that has a drop of its own) cannot be given a drop: `self` is only read there, so the payload could never be used (`self is a value of a linear type that is not used`). It is not called by the program (`<V as Drop>::drop is a drop, which is called where a value goes out of scope`), and a generic drop (`impl<T> Drop for Vec<T>`) is made for each instance.
- **A value is taken apart** by `T { f: x, ... } = v;`, which gives each field to a local and uses `v` up without its drop. A function that makes a new value from the memory of an old one (`push` of a `Vec` that is moved to a bigger allocation) takes the old one apart, so its drop does not free what the new one holds. A field that is a permission cannot be moved out of a value with a drop by reading it (`the permission b (v.blk) is moved out of a value of V, which has a drop that would free the memory again`), except in its own drop, and neither can any other field that is not Copy, however deep in the place the value with the drop is (`o.w.v` when `w` has a drop, a field of a match binding, a field read through a Box): `cannot move v.xs out of a value of V, whose drop is given the whole value: write clone(v.xs) to copy it, or take the value apart, as in V { ... } = v;`. The drop is given the value whole, so a part of it is read, copied or taken with the rest, and a value is taken apart one level at a time (`O { w: w, ... } = o; W { v: x, ... } = w;`).
- **A look at a value with a drop is never copied.** `h = g.h` where `h` holds a value with a drop and cannot be moved out (because `g` has a `Drop` of its own, is lent, or is still used as a whole) makes `h` look at `g.h` in place for as long as `h` is used. Until then `g` may be read and lent (`&g`), but not given another value, moved (`..g` in an update moves it), lent for updating or changed through a reference (`g is given another value here while h still looks at g.h, which holds a value with a drop and cannot be copied: use h before that, or take the value apart`), and `h` is given no other value, as a parameter or anywhere else (`h looks at g.h, which holds a value with a drop, and is given a value elsewhere too: a look at a value with a drop is made in place, so give it a name of its own`). This holds for a part that is or holds a list or a Box of such values too, at any depth, and for a look taken through a reference (`r = &g; h = (*r).h;`, or the result of a call `from` an argument), which looks at what the reference is to for as long as `h` is used. It does not hold for a part whose type has a `Clone` of its own, which is copied by it; an instance of a generic type has one only when none of its type arguments is a value with a drop and no `Clone` (`impl<T: Clone> Clone for V<T>` gives none to `V<H>`). When the enclosing struct or tuple has no `Drop` of its own and neither the whole nor that field is used again, assigning a named local (`x = p.a;`, `g = o.g;`) moves the field out directly so the rest of `p`/`o` can be read or reassigned without disturbing `x`/`g`. In a generic function the rule is applied to each copy native code is made of: a copy that would change what such a look is a part of is refused when the program is built (`in f[...], block 4: w is given another value while v still looks at a part of it that holds a value with a drop and cannot be copied: ...`).
- **It is never copied**: Copy and no-function marker Clone impls for a type with a drop are errors, since copying its permission would free the memory again.
  Under explicit elaboration version 2, a checked bodied Clone may return an independently owned result for a Drop type; version 1 retains its legacy refusal. The parser expands source `impl Clone for T { };` into a field-wise body, which version 2 checks normally: copying a Block permission is still forbidden, and each field Clone and the generated contract must pass their checks.
- **Natively** the emitter makes a drop function for each type that owns something (`drop$T`): it calls the drop of the type first, then drops what the fields of the variant it holds own, or each element of an array. There is no runtime walk of a value to free it. Whether a local is dropped at all is decided by the ownership pass from the flow of the program: it inserts a drop only where the local still holds a value on every path, none where it was moved out or never given one, and a drop under a test of a flag local it keeps up to date where the paths differ. The same drops are inserted before an assignment or a call result that replaces what a local holds (the new value is made first when it is read from the local itself), so the emitter never drops what an assignment overwrites. The same is worked out for each field of a value: a field that was taken out is dropped where it was taken, and the rest of the value is dropped field by field at the end (under a flag for a field that was taken on one path, and under a test of the variant for a field of an enum), and a value whose owning fields were all taken out is not dropped at all. So a drop function is only ever called on a value that is whole, and native code neither clears what is moved out nor tests a value before it drops it.
- **Any non-`Copy`, non-`linear`, non-`ghost` struct or enum may implement `Drop`** (it need not hold a `Block<T>` permission). Primitive types (`Int`, `Byte`, `Bool`, fixed-width words, floats), tuples, and built-in `Array` cannot implement `Drop`, and negative impls (`impl !Drop`) are forbidden. Plain generic type parameters carry an implicit `Drop` capability bound by default (`<T>` means `<T: Drop>`); a type parameter may opt out on its binder with `T: ?Drop` (including alongside other bounds such as `T: Protocol + ?Drop`). A generic `impl Drop` must match the aggregate's declared generic domain — covering every generic parameter without specialization or repetition, with the exact same trait bounds (including `?Drop` vs `Drop`), associated-type equalities (`projEqs`), constant equalities (`where const ...`), and lifetime/type outlives constraints; extra impl-only constraints are rejected. `Uninit<T>` of a type with a `Drop` (or holding one) is linear, since nothing runs the inner drop unless the value is taken out.

## Uninit

`Uninit<T>` is room for one `T` that may hold nothing, laid out as a `T` with no tag: the empty slots of a buffer that needs no addresses.

| Operation | Needs | Gives |
|---|---|---|
| `Uninit::empty()` | | an empty one |
| `Uninit::new(x)` | | one that holds `x` |
| `Uninit::get(u)` | `filled(u)` | what it holds, a view: `u` keeps it |
| `Uninit::take(u)` | `filled(u)` | what it holds, moved out (`u` is used) |
| `Uninit::discard(u)` | `filled(u) = false` | `0`; an empty one is used up |

`filled(u)` and `at(u)` say what the validator knows of one. `array(n, Uninit::empty())` and `BoxSlice::filled(n, Uninit::empty())` are arrays/slices of them. An `Uninit` of a value that owns nothing (an `Int`, a struct of them) is copied as its bits; one of a value that owns something (a list) is linear, since nothing frees what it holds but taking it out, and so it is in no array. An `Uninit` is not compared. Natively an `Uninit<T>` is a `T`, and an empty one its words cleared; `eval` keeps an empty one as no value, and reports a read of it.

`replace(a, i, x)` moves `x` into element `i` of a list or an array and moves out the previous element as `(set(a, i, x), get(a, i))` without requiring `Clone`.

`mem::replace(&mut target, value)` moves `value` into the place referenced by `target` and returns the previous value without requiring `Clone`. The destination must be an explicit mutable reference or reborrowed `&mut` parameter of a type known not to hold references; it checks `writes(...)` and enclosing struct invariants and cannot appear in proofs or `shrinks` clauses.

## Interior Mutability (`std::cell` and `local_invariant`)

Verified zero-assumption inline interior mutability splits inline storage from its fractional ghost permission, mirroring `(Addr<T>, ghost Block<T>)` without heap allocation:

- **`std::cell`** (opt-in `import std::cell { RawCell, CellPerm, CellTag, Cell, RefCell, Ref, RefMut, BorrowError };`):
  - `@lang("raw_cell") linear struct RawCell<T>`: inline storage laid out identically to `T`, opaque to direct struct construction or field reads, linear so it cannot be dropped without consuming its full permission, and `!Sync` (cannot be shared by `&` across `Thread::spawn`).
  - `@lang("cell_perm") ghost linear struct CellPerm<T>`: zero-cost fractional permission token (`cellId`, `frac`, `full = 1073741824`, `at`) erased before ownership and native codegen.
  - `ghost struct CellTag { pub id: Int }`: zero-cost ghost identity tag (`c.tag()` ensures `return.id = cellId(*c)`) for binding a `RawCell<T>` to a `local_invariant` via `pub ghost tag: CellTag`.
  - Low-level operations: `RawCell::new(v) -> (RawCell<T>, ghost CellPerm<T>)`, `c.borrow(&p) -> &T`, `c.get(&p) -> T` (`T: Copy`), `c.borrowMut(&mut p) -> &mut T`, `c.replace(v, ghost p) -> (T, ghost CellPerm<T>)`, `c.intoInner(ghost p) -> T`, `p.share(k) -> (CellPerm<T>, CellPerm<T>)`, `CellPerm::unshare(p1, p2) -> CellPerm<T>`, `CellPerm::empty() -> ghost CellPerm<T>`, `p.discardEmpty()`, and the non-aliasing fractional-sum lemmas `CellPerm::disjoint(p1, &p2) -> p1` and `Block::disjoint(b1, &b2) -> b1` (proving `frac(a) + frac(*b) <= full(a)` for two distinct live permissions).
  - **`Cell<T>`**: inline, `!Sync`, zero-assumption interior-mutable container built on `RawCell<T>` + `local_invariant` with `Cell::new`, `replace`, `set`, `intoInner`, `Drop`, and for `T: Copy`: `get`, `swap`, `update`, and `duplicate`.
  - **`RefCell<T>`, `Ref<'a, T>`, `RefMut<'a, T>`, `BorrowError`**: inline, `!Sync`, zero-assumption dynamically borrow-checked container supporting both RAII guard methods (`tryBorrow`, `borrow`, `tryBorrowMut`, `borrowMut`, parameterized by explicit lifetime `'a` tied to `self: &'a Self` with elided shorthand `Ref<T>` / `RefMut<T>`, plus `Deref`, `DerefMut`, `RefMut::{get, getMut, set, replace}`, `Ref::release` / `RefMut::release`, and LIFO `Drop`) and scoped closure methods (`tryWithBorrow`, `withBorrow`, `tryWithBorrowMut`, `withBorrowMut`), plus `tryReplace`, `replace`, `intoInner`, `duplicate` (`T: Clone`), and `Drop`. Locals drop in reverse (LIFO) order at block and function exit so `Ref<'a, T>` / `RefMut<'a, T>` guards release before the `RefCell` they borrow.
- **Static-reference & dynamic-dispatch representation intrinsics (Phase 1):** Low-level primitives for building verified, zero-magic type-erased shared references (`DynRef<'a, V>`) without compiler-internal wide pointers:
  - `@lang("dyn_shared_witness") ghost struct SharedWitness<'a, V> { };`: must be declared as a zero-field `ghost struct` with exact parameters `<'a, V>` and no invariant; cannot be constructed directly, carries a shared borrow loan (not `NoRef`), is `Copy`/`Clone`, and is erased after validation while marking enclosing structs `@erasedBorrow`.
  - `intrinsic::staticRef(expr) -> &'static V`: promotes a compile-time constant struct/enum/array/primitive record (disallowing interior mutability and structs with invariants) to an immutable, address-significant LLVM global (`private constant`, no `unnamed_addr`, deduplicated across parallel emit stripes). `&'static` (`sref`) is preserved distinct from scoped `&` (`ref`) across link, monomorphization, erasure, and MIR verification.
  - `intrinsic::dynSharedSlot0(f)` / `intrinsic::dynSharedSlot1(f)`: usable only inside `intrinsic::staticRef`; coerces a synchronous shared-receiver function `fn(&T) -> R` or `fn(&T, A) -> R` (with optional contracts) to an erased vtable slot `fn(Addr<Byte>) -> R` / `fn(Addr<Byte>, A) -> R`. All `dynSharedSlot*` fields within a single `staticRef` record must agree on receiver type `T`.
  - `intrinsic::dynSharedErase(r: &'a T, table: &'static V) -> (Addr<Byte>, ghost SharedWitness<'a, V>)`: erases a shared reference `&'a T` paired with a direct, non-mutably-borrowed `intrinsic::staticRef` vtable `table` whose slot receiver type matches `T`, establishing `witnessAddr(w) = data && witnessTable(w) === table`.
  - `intrinsic::dynCheckShared(data: Addr<Byte>, table: &'static V, loan: &SharedWitness<'a, V>) -> Addr<Byte>`: requires `witnessAddr(*loan) = data && witnessTable(*loan) === table` and returns `data`; vtable slots loaded from `*table` may only be invoked with the pointer returned by `dynCheckShared` for the same `table`.
  - Proof accessors `witnessAddr(w) -> Addr<Byte>` and `witnessTable(w) -> &'static V` expose the ghost witness pairing facts inside invariants and contracts.
- **Interface generic parameters and checked interface obligations (Phase 2):** Generic structs, enums, functions, and `impl` blocks can declare trait-kinded interface parameters (`<trait I>`, `<trait I: Super>`) distinct from value-type parameters:
  - **Syntax & canonicalization:** Interface arguments instantiate `<trait I>` with either another interface parameter in scope (`I`) or a concrete trait specification `Trait<Arg..., Assoc = T, ...>` (qualified or unqualified; associated-type equalities are canonically sorted by name so `Foo<A = Int, B = Bool>` and `Foo<B = Bool, A = Int>` denote the same type identity). Duplicate associated-type bindings, unknown traits/associated types, wrong trait arity, GAT bindings in interface arguments, and using an interface parameter as a value type are rejected at parse/elaboration time.
  - **Checked obligations:** Generic bounds accept `T: I` (type `T` implements interface `I`, including all supertraits and associated-type equalities of `I`), `I: Super` (concrete or abstract interface `I` implies supertrait `Super` and its associated-type equalities), and `I: J` (interface implication across supertraits and active interface bounds, catching contradictory associated-type equalities). Both explicit call-site arguments and inferred interface arguments check these obligations.

- **`@notSend` and `std::rc`** (opt-in `import std::rc { Rc, Weak };`):
  - **`@notSend`**: struct/enum attribute (takes no arguments) enforced transitively by `MirMoves` at `Thread::spawn` boundaries — values whose type is `@notSend` (or contains a `@notSend` type through structs, enums, tuples, containers, or references) cannot be moved into, shared by reference with, or returned from `Thread::spawn`.
  - **`Rc<T>` and `Weak<T>`**: `@notSend`, zero-assumption, single-threaded reference-counted smart pointers backed by a packed single-word `local_invariant` control block (`s * 2^30 + w`) and a `RawCell<Option<T>>` payload slot. Supports `Rc::{new, clone, downgrade, strongCount, weakCount, ptrEq, tryUnwrap}`, `Deref<T>` (`*r`), `Weak::{upgrade, clone, strongCount, weakCount, ptrEq}`, eager `Drop` of `T` when the last `Rc<T>` drops even while `Weak<T>` handles remain alive, and full control-block deallocation when the last handle drops. Combines cleanly with `RefCell<T>` (`Rc<RefCell<T>>`) for shared single-threaded interior mutability.
- **`@sharesInner` and `std::arc`** (opt-in `import std::arc { Arc, Weak };`):
  - **`@sharesInner`**: struct/enum attribute (takes no arguments) marking shared-ownership handles whose clones provide concurrent read access to their payload across threads; `MirMoves` enforces that `@sharesInner` values containing `!Sync` `RawCell` or `local_invariant` payloads cannot cross `Thread::spawn` boundaries (captured, shared, or returned).
  - **`Arc<T>` and `Weak<T>`**: `@sharesInner`, zero-assumption, thread-safe atomic reference-counted smart pointers backed by an `atomic_invariant` (supporting `pub ghost` fixed context parameters) spinlock and lock-free `Deref<T>` (`*a`). Supports `Arc::{new, clone, downgrade, strongCount, weakCount, ptrEq, tryUnwrap}`, `Weak::{upgrade, clone, strongCount, weakCount, ptrEq}`, eager `Drop` of `T` executed outside the lock when the last `Arc<T>` drops even while `Weak<T>` handles remain alive (preventing re-entrant drop deadlocks), and full control-block deallocation on last drop. Safe to move into or share by `&` across `Thread::spawn` whenever `T` is `Send + Sync` (rejects `Arc<RefCell<T>>`, `Arc<Cell<T>>`, `Arc<Rc<T>>`, and `Weak<RefCell<T>>` across threads).
- **`@sharedMutable`**: struct/enum attribute (takes no arguments) marking heap-pinned or atomic types that allow interior mutation through `&self` (such as `std::atomic::AtomicU32`, `std::atomic::AtomicInt`, and every `atomic_invariant` struct) without marking them `!Sync`. Shared `'static` references (`&'static T`) reject any type that directly or transitively contains `@sharedMutable`, `@lang("raw_cell")` (`RawCell<T>`), or `@localInvariant` (`local_invariant`) through structs, enum variants, containers, tuples, arrays, or pointers.
- **`local_invariant` and `local(...)`**: single-threaded (`!Sync`), inline, non-atomic state-transition invariants with optional generic type parameters, `pub ghost` immutable context fields, and optional `[monotonic] step`:
  ```tersus
  local_invariant CellInv<T>(state: Int, pub ghost tag: CellTag, ghost perm: CellPerm<T>) {
      invariant [{
          affirm state = 0;
          affirm cellId(perm) = tag.id;
          affirm frac(perm) = full(perm);
      }];
  };
  ```
  Open with `local(inv) |cur, ghost st| { ... }` (binding runtime `cur: Int` and `ghost st: <Name>State<T>`) or `local(inv) |ghost st| { ... }`, returning `(outVal, nextState, ghost newSt)`. Single operations (`load`, `set`, and the `atomic_invariant` methods `load`, `cas`, `observe`, `loadAfter`) are called directly on the handle: the zero-binder `atomic(inv) { op }` and binderless `local(inv) { op }` wrappers stood for `op` alone and are retired, so the parser refuses them with a migration hint (`atomic(m) { m.cas(1, 0) }` is now `m.cas(1, 0)`, `local(c) { c.set(1) }` is now `c.set(1)`). In the head of an `if`, `while`, `match`, `if let`, `while let` or `for` range, a `{` after `atomic(...)` or `local(...)` opens that construct's block, so functions named `atomic` or `local` are called there as usual; likewise `local(x) | y` is bitwise or unless the `|...|` is a binder list (`|[ghost] st|` or `|cur, [ghost] st|`) followed by `{`. The body is checked to be non-reentrant (no nested `local(...)`, no runtime user/closure calls, no `return`, and no loops) and compiles to plain non-atomic loads/stores with zero assumptions. Both forms are parsed once into first-class syntax and lowered by the elaborator; the internal open/close/peek operations and temporaries have `$` names that source identifiers cannot spell, so no user identifier is reserved. Locals of the body are dropped after the invariant is closed.
- **`atomic_invariant` encapsulation and `attachShared`/`rawWordAddr`**: `atomic_invariant` handles and monotonic observation tokens (`*Obs`) are opaque invariant objects — they cannot be constructed directly outside `::new`/`::share`/`::observe` (in code or proofs), mutated or borrowed with `&mut` on their fields, destructured, or dissolved, and their internal `wordAddr`/`wordBlk` fields and `peek*` helpers are inaccessible outside generated methods. Monotonic observations bind to the invariant's `wordAddr` identity (preserved across `share()`) and `loadAfter(&obs)` requires a matching identity. On `atomic_invariant shared`, `attachShared` and `rawWordAddr` are reserved strictly for verified installed-`std` internals (`unitTrustedStd`); user code (including shadowed user `std` packages) must construct handles via `::new` and `::share`.

## Assumptions

What the validator cannot prove, a program says explicitly:

| Form | What is taken on trust |
|---|---|
| `assume e;` | a fact, which the rest of the path then knows, as after an `affirm` |
| `Block::assumeRaw(p, n)` | the permission to `n` empty slots at `p`, a whole allocation of its own, for memory the program did not allocate |
| `Block::assumeShared(p, n)` | the permission to `n` initialized shared-reference slots in an exclusively owned allocation at `p`; each is non-null and aligned, and points to a valid immutable scalar in Tersus’s native layout, separate from the buffer and live for the whole program |
| `extern fn` | the contract of a function of C, which has no body: `extern fn labs(x: Int) -> Int [{ }] [{ affirm return >= 0; }];` |
| `axiom` | a rule of proof (see Axioms And Proof Rules) |

An `extern fn` takes and gives words that C has too (an `Int`, a `Byte`, a `Bool`, an address) and permissions, which are ghost and are not given to it. Native code declares the C function of its name and calls it (the program is linked with the C library, so `malloc`, `free` and the like are there); `eval` cannot run one, and says so. A call of one checks its input contract and assumes its output contract, as for any function. The memory that a C function gives is reached with `Block::assumeRaw`:

```tersus
extern fn malloc(bytes: Int) -> Addr<Int> [{ affirm bytes > 0; }] [{ }];
extern fn free(p: Addr<Int>, ghost b: Block<Int>) -> Int [{ affirm count(b) = 0; }] [{ }];

p = malloc(16);
b = Block::assumeRaw(p, 2);
b = Addr::write(p, 0, 7, b);
(x, b) = Addr::take(p, 0, b);
done = free(p, b);
return x;
```

`tersus assumptions <file>` prints the assumptions the user's own code states, each with the line and column of its statement, or `No assumptions`. For the program above:

```
line 2:1: extern fn free
line 1:1: extern fn malloc
line 5:1: Block::assumeRaw
```

It lists every `extern fn` of the program, then every `axiom` (as `axiom name`, qualified as `pkg::module::file::name` outside the entry module), `assume e;` statement, `Block::assumeRaw` and `Block::assumeShared` of the other modules of the entry's package, of any other package it imports and of the entry module, in lowering order within a module (dead code included, and an assumption inside any expression, such as `return (p, Block::assumeRaw(p, n));`). The assumptions of the installed standard library are not listed: a module is trusted only when it is loaded from the installed `std` root (the compiler's own, or `--std-root`), not because its package is named `std`, so a package mapped with `--package-root std=dir` is listed like any other. That list, the installed standard library and the builtins are everything the program's proofs rest on. A line and column is the position of the statement in its own file. Memory the program did not allocate (from C, or the system) is reached with `Block::assumeRaw`, and a structure spread over many blocks (a linked list of nodes allocated one by one) needs one too, until the language has ghost collections of permissions.

## Traits And Impls

An `impl` gives a struct or enum functions of its own, and a `trait` names functions that several types provide, with the contracts every one of them must meet.

```tersus
struct Counter { value: Int };

impl Counter {                                   // functions of Counter that belong to no trait
    fn new(value: Int) -> Self { return Self { value: value }; };
    fn plus(self: Self, by: Int) -> Self { return Self { value: self.value + by }; };
};

trait Measure {                                  // signatures and contracts, no bodies
    fn size(self: Self) -> Int [{ }] [{ affirm return >= 0; }];
};

impl Measure for Counter {
    fn size(self: Self) -> Int [{ }] [{ affirm return = 1; }] { return 1; };
};

c = Counter::new(4).plus(1);                     // Type::function(...), and x.function(...)
n = c.size() + Measure::size(c);                 // through the trait
```

- **The functions of an impl are named in full**, `<Counter>::plus` for an impl of the type and `<Counter as Measure>::size` for an impl of a trait, and a call is an ordinary call of that function, checked and validated against its contracts like the call of any function. The short forms are resolved by the checker (below). An impl is written for a struct or an enum declared before it (not for `Int`, `Bool` or a list), and can be written only at the top of the program. A function sees the functions defined before it, so an impl comes before the code that calls its functions; the functions of an impl can call each other in the order they are written, and themselves. A function cannot be named like a variant (`Shape::Circle`), and defining the same full name twice is `Function already defined`.
- **`Type::function(...)` and `x.function(...)` need the name to be unambiguous.** If exactly one impl of the type defines `function`, that is the one called. If several do (the type's own impl and one of a trait, or two traits), the call is an error that lists the paths, and the program names the one it means:

  ```tersus
  c.label()                       // error: Counter::label is ambiguous
  Name::label(c)                  // the function of the trait Name, for the type of c
  <Counter as Name>::label(c)     // the function of the impl of Name for Counter, written in full
  <Counter>::label(c)             // the function of the impl of Counter itself
  ```

  The full form is also how a trait function with no `Self` parameter is called when it is ambiguous (`<Counter as Name>::make()`). Two functions of a type can have one name only when they come from different impls, and an ambiguity is only reported by a call that uses the short form.
- **`Self`** is the type the impl is for, in the signatures and the bodies of its functions: `Self`, `Self::Variant` (a variant of an enum), and `Self { ... }` as a literal. In a trait it is the type that implements the trait. A receiver may be `self: Self`, `self: &Self` or `self: &mut Self`, in a trait declaration and in its impls alike; a `&mut Self` receiver is called with `&mut` and the place, as any function lent a value for updating is.
- **`x.function(a, b)` is `Type::function(x, a, b)`** where `Type` is the type of `x` (a value cast to a variant, `(s as Shape::Circle).area()`, is a value of its enum). The checker decides it from the type of `x`, and fails if there is no such function, or if `x` has no type with functions (an `Int`, a list). `x.f(a)` always calls a function of the type: it is not a call of a field that holds a function.
- **`Trait::function(x, ...)`** calls the function of the type of the argument that the trait's signature gives the type `Self` (the first, if several do), and the type must implement the trait. A trait function with no `Self` parameter (`fn start() -> Self`) cannot be called through the trait, since nothing says which type is meant: write `Counter::start()`.
- **An impl of a trait has exactly the trait's functions**, with the types the trait declares and `Self` replaced by the type. A missing function, an extra one and a different type are type errors, and so is implementing a trait twice for one type. A trait and a type cannot have the same name.
- **Sub traits, `where` clauses, and default trait implementations.**
  - **Sub traits**: a trait may inherit from one or more supertraits (`trait Sub: SuperA + SuperB { ... };`), including parameterized and associated-type supertraits (`trait Sub<T>: Super<T, Item = Int>`). Implementing `Sub` for a type requires the type to already implement every supertrait, and a generic bound `T: Sub` automatically implies every transitive supertrait bound and associated-type equality.
  - **`where` clauses**: functions, traits, impls, inherent impl methods, and trait/default methods may carry a trailing `where` clause with trait bounds and associated-type equalities over rigid heads (`T`, `Self`, `T::Assoc`, `<T as Tr>::Assoc`), including across module boundaries.
  - **Default trait methods**: a trait may provide a body for any sync, `ghost fn`, or `async fn` method (`fn doubled(self: &Self) -> Int { return self.base() * 2; };` or `async fn doubled(self: &Self) -> Int { return await self.base() * 2; };`). Each default method body is validated once against the trait's bounds and any method-level `where` predicates (`Trait::$default::m`). Impls may inherit the default by omitting the method or override it with their own implementation (subject to the trait's signature, ghost/async parity, termination, and contract rules). Sync, `ghost fn`, and `async fn` default methods all work across module boundaries, including defaults that call private helpers in the trait's defining module.
  - **Async trait methods & contracts**: every `async fn m(...) -> R` declared on a trait desugars to a hidden compiler-managed associated type `type $m$Future: Future<Output = R>` (defaulting to `Trait::$default::m$Future<Self, ...>` when the trait provides an `async fn` default body, automatically bound to `<S as Tr>::m$Future<...>` for explicit impls, and exported across module interfaces), so generic `async fn`s, `async fn` trait defaults, and sync generic callers (`blockOn(x.m(...))` or `<F: Future<Output = R>>` helpers) lower polymorphically in `F0` to generic `<fn>$Future<...>` / `<fn>$State<...>` / `<fn>$Spec<...>` declarations and `BoundedDef`s instantiated via `MirCopies` with zero `tersus-mir 4` wire-format changes. Concrete post-monomorphization `$State` and `$Spec` checks in `pass check-spawns` reject instantiated generic futures that hold `linear` values across `.await`, form cyclic mutual async recursion, or capture a `linear` or interior-mutable value inside a contract-referenced `$Spec` field. Input (`[{ ... }]`) preconditions are enforced at call sites and preserved into `poll` (including across `.await`) via contract-referenced `<fn>$Spec<...>` ghost snapshots across concrete `async fn`s, generic `async fn`s, inherent generic `async fn`s, polymorphic `async fn` trait defaults, bounded/generic `async fn` trait impls, and generic callers (`TraitStub`); unmentioned parameters (including linear or interior-mutable `T`) are omitted from `$Spec`. Output (`[{ ... }]`) postconditions on concrete `async fn`s, generic `async fn`s, inherent generic `async fn`s, `async fn` trait defaults (including `Self::Item` projections), and bounded/generic `async fn` trait impls propagate via polymorphic `SpecPred<Out>`, `Future::Spec`, `ghost fn Future::spec`, `ghost fn SpecPred::holds`, and `blockOn` trait check wrappers (including awaited polymorphic callees, generic `<T: Tr>` callers via `TraitStub` through `blockOn` and nested `.await`, and cross-module callers, via general guard-directed `ValidatorFn::Symbol` e-matching in `lib/validation/saturation.tersus`; `return is Variant` via `ForallTemplate` / `stepRequireVariant` remains out of scope while `Option<T>` equality/identity `===`/`=` works). Standard-library leaf, timer, IO, and combinator futures (`Ready<T>` via `ReadySpec<T>`, `YieldNow` via `YieldNowSpec`, `Sleep` via `SleepSpec`, `ReadChunkFuture<R>` via `ReadChunkSpec<R>`, `ReadAllFuture<R>` via `ReadAllSpec<R>`, `ReadExactFuture<R>` via `ReadExactSpec<R>`, `WriteAllFuture<W>` via `WriteAllSpec<W>`, `FlushFuture<W>` via `FlushSpec<W>`, `CopyFuture<R, W>` via `CopySpec<R, W>`, `Join2<FA, FB>` via `Join2Spec<SA, SB>`, `Select2<FA, FB>` via `Select2Spec<SA, SB>`, and `Timeout<F>` via `TimeoutSpec<S>`) implement `Future::Spec` and bidirectional `SpecPred` so postconditions compose through both `blockOn` and `await` inside `async fn` — `await` inside `async fn` propagates `Future::spec(return)` postconditions from non-`$Future` constructors (`ready`, `yieldNow`, `sleep`, `sleepUntil`, `join2`, `select2`, `timeout`, `readChunkAsync`, `readAllAsync`, `readExactAsync`, `writeAllAsync`, `writeStrAsync`, `flushAsync`, `copyAsync`, and custom concrete/generic constructors) across both same-module and cross-module calls, including nested combinator compositions and `Result`-returning VGI bounds; because `ready(value)` snapshots `value` into ghost `ReadySpec<T>`, `T` must be non-linear and free of interior mutability.
- **The contracts of the trait bind every impl.** An impl may ask for less than the trait does (a weaker input contract) and promise more (a stronger output contract), but not the other way round. The checker adds to the program, for each function of the impl, a function that has the trait's contracts and calls the impl's function, and the validator checks it like any other:

  ```tersus
  fn "Measure for Counter::size"(self: Counter) -> Int [{ }] [{ affirm return >= 0; }] { return Counter::size(self); };
  ```

The call has to meet the impl's input contract, which the trait's input contract is assumed to give, and the impl's output contract has to give the trait's. The failure names the impl and the clause (`impl Step for Counter: advance does not meet what Step declares: could not prove by > 5`). Only the impl's contracts count, not what its body happens to establish: an impl whose body returns `4` meets `affirm return >= 0;` only if its own output contract says so. These functions show in `mir` and are compiled. A copy of a function with bounds calls them for its calls through a bound (Bounded types), and a proof in a copy names them, so a refusal there names one: `Could not prove: M for C::m(x) >= 0 (in f[C])`.
- **A call is to the impl's function**, so the caller knows the impl's contracts, which may be stronger than the trait's (`examples/traits.tersus`), except in a function with bounds, where a call through a bound knows only the trait's contracts (Bounded types). A function that may not end (`~`) can implement a trait, and the functions that call it have to be `~` as for any function.
- **A trait's contracts are type checked where the trait is written**, with `Self` as a type that has no fields, so they can mention the other parameters and `return` but not read a field of a `Self` value (`affirm self.value > 0;` in a trait is a type error). A contract calls the functions of the trait on `Self` (`size(self)`) and the functions of the program, and the check of an impl resolves them to the impl's. A contract may also be written over the trait's own type parameters (`affirm a > 0;` for a parameter of the trait's type): it is checked for each impl with the types that impl gives the trait.
- **`Clone`** is the trait that `clone(x)` and `x.clone()` call: `trait Clone { fn clone(self: &Self) -> Self [{ }] [{ affirm return = self; }]; }` in `lib/std/core/clone.tersus`, which the compiler imports for a program unless it declares a trait `Clone` of its own (see Implicit libraries). A struct or enum says it is Clone with `impl Clone for T { };`, which the parser writes out as the impl that clones the fields (of the same variant, for an enum), or with an impl that has a body, whose `clone` has to give the value of the value it clones. The written-out `Clone` and `Eq` impls call the builtin `size`, `get`, `clone` and `push` directly, so a module's own functions with those names do not change them. **`Copy`** is a trait with no functions: a struct or enum says it has it with `impl Copy for T { };`, and the checker checks the fields (see Moves, Clone And Copy). A function with a type parameter can bound it by either: `fn twice<T: Clone>(x: T) -> List<T>`.
- **`Eq`** is the trait `=` and `!=` call (see Equality).
- **Generic associated types (GATs, non-borrowing `NoRef`)**: trait associated types may declare type, size, and allocator-region parameters (`type Wrap<T>;`, `type Buf<n>;`, `type Slab<a: Alloc>;`, `type Matrix<T, n>;`, `type Mapped<T> = List<T>;`) with optional output bounds (`type Wrap<T>: Clone;`) and defaults (inline bounds on GAT parameters themselves are rejected for now). Impls must match the declared GAT parameter arity and kinds (type vs size vs region) and may rename parameters (including across module interfaces when a trait parameter name collides with an owner parameter); borrowed (`&T`/`&mut T`, including nested references) GAT definitions are rejected (`NoRef`), recursive GAT cycles / depth > 64 are rejected during normalization, and associated types (like type parameters) cannot bind to, take as GAT type arguments, or normalize to linear or permission-holding types (`holdsGhost`). Projections accept type, size, and region arguments (`C::Wrap<T>`, `B::Buf<n>`, `F::Slab<a>`, `Fixed::Buf<4>`, `IntFactory::Slab<System>`, `Container<Int>::Wrap<Bool>`, `<Boxed as Container>::Wrap<Int>`) across functions, bounds, and modules.
- **`Deref` and `DerefMut`** (`trait Deref { type Target; fn deref(self: &Self) -> &Self::Target from self; }; trait DerefMut: Deref { fn derefMut(self: &mut Self) -> &mut Self::Target from self; };`) say that a value of the type holds a target value and is looked into where a struct or an enum is looked at, through `&Self::Target from self` (or `&mut Self::Target from self` for `&mut *w`; see the next section). Both traits are in `lib/std/core/ownership.tersus` and re-exported by `lib/std/prelude/prelude.tersus`; declaring any prelude trait suppresses the prelude (see Implicit libraries). `Deref` remains single-target per type (a type implements `Deref` at most once).
- **Disjoint blanket impls (`impl<T: ...> Trait<...> for T`)**: a trait may have a blanket implementation whose target `Self` is a type parameter declared on `impl<...>` (with inline bounds, a trailing `where` clause, or no bounds — e.g. `impl<K: Eq> Equivalent<K> for K`, `impl<T> ToOwned<T> for T where T: Clone`, `impl<T> Borrow<T> for T`). Blanket impls support trait type arguments, associated types and constants, default trait methods, formal contracts (`requires`/`ensures`), and cross-module export/import through `AstInterface`. Coherence enforces strict disjointness in both declaration orders and across module boundaries: a blanket impl and a concrete or other blanket impl coexist when their `(SelfTy, In_1, ..., In_k)` headers do not unify (for example, `impl<K: Eq> Equivalent<K> for K` and `impl<'a> Equivalent<String> for Str<'a>` are disjoint because instantiating `K = Str<'a>` gives `Equivalent<Str<'a>>`, which does not unify with `Equivalent<String>`), while any pair whose headers unify (such as `impl<T> Tr<T> for T` with `impl Tr<Int> for Int`, `impl<T: Eq> Marker for T` with `impl Marker for Int`, or two blanket impls for the same trait with unifying headers) is rejected (`conflicting implementations of trait ...`). Built-in structural/language traits (`Copy`, `Clone`, `Drop`, `Eq`, `ExactEq`, `Deref`, `DerefMut`, `Future`, and `Fn`/`FnMut`/`FnOnce`) do not accept blanket impls. Trait resolution tries concrete and constructor-headed impls first and falls back to blanket impls with cycle protection, and generic inherent impl methods with inline or trailing `where` bounds accept lifetime-parameterized view arguments such as `Str<'a>` and `Slice<'a, T>` (including inside lifetime-polymorphic callers `fn f<'a>(...)`).
- **Parameterized traits & conversions (`From<T>`, `Into<T>`, `AsRef<T>`, `AsMut<T>`)**: a type may implement a parameterized trait multiple times for distinct trait type arguments (e.g., `impl From<Int> for Id` and `impl From<Bool> for Id`), disambiguated either by argument types (`Id::from(7)`), expected type (`let x: Id = 7.into();`, `f(p.asRef())`, `g(p.asMut())`), or an explicit qualified path (`<Id as From<Int>>::from(7)`). Generic functions may bound one type parameter on multiple instantiations of a parameterized trait (`T: From<Int> + From<Bool>`, `M: Conv<Int> + Conv<Bool>`) and address each impl's methods, associated types (`<M as Conv<Int>>::Out`, `<M as Conv<Bool>>::Out`), and associated constants (`<T as Tag<Int>>::ID`) via qualified paths. Overlapping impls whose `(SelfTy, In_1, ..., In_k)` headers unify are rejected (`conflicting implementations of trait ...`), while occurs-check-disjoint impls (such as `impl<T> Select<List<T>> for W<T>` and `impl<T> Select<T> for W<T>`) coexist. Under the orphan rule, an impl of a foreign trait for a concrete foreign `SelfTy` is allowed when a local type appears in the trait's input type arguments before any uncovered type parameter (e.g. `impl From<Local> for Int`). The four conversion traits live in `lib/std/core/convert.tersus` and are imported with the prelude. Implementing `From<T> for U` automatically enables `x.into()` wherever a `U` is expected; an explicit `Into<U>` impl takes priority when written, and the reflexive blanket `impl<T> From<T> for T` (`return === value`) lets every type satisfy `From<Self>`. `Int` implements `From` for `Byte`, `I8`, `I16`, `I32`, `U16`, and `U32`; `String` implements `From<List<Byte>>`, `From<Int>`, `AsRef<List<Byte>>`, and `AsMut<List<Byte>>`.
- **Heterogeneous key lookup & borrowing traits (`Equivalent<K>`, `ToOwned<K>`, `Borrow<Q>`)**: `std::eq` declares `trait Equivalent<K> { fn equivalent(self: &Self, key: &K) -> Bool; }` with disjoint blanket impl `impl<K: Eq> Equivalent<K> for K`, and `std::core::convert` declares `trait ToOwned<K> { fn toOwned(self: &Self) -> K; }` (`impl<K: Clone> ToOwned<K> for K`) and `trait Borrow<Q> { fn borrow(self: &Self) -> &Q from self; }` (`impl<T> Borrow<T> for T`); all three are re-exported by `std::prelude`. Standard view/wrapper impls provide `impl<'a> Equivalent<String> for Str<'a>`, `impl<'a> ToOwned<String> for Str<'a>`, `impl<'a> Equivalent<String> for CowStr<'a>`, `impl<'a> ToOwned<String> for CowStr<'a>`, `impl<'a, T: Eq> Equivalent<List<T>> for Slice<'a, T>` (zero-clone elementwise comparison without requiring `T: Clone`), `impl<'a, T: Clone> ToOwned<List<T>> for Slice<'a, T>`, `impl<T, a: Alloc> Borrow<T> for Box<T, a>`, `impl<E> Borrow<List<E>> for BoxSlice<E>`, `impl<T> Borrow<T> for Rc<T>`, `impl<T> Borrow<T> for Arc<T>`, `impl<T> Borrow<T> for Ref<T>`, and `impl<T> Borrow<T> for RefMut<T>`. `String`, `Str<'a>`, and `CowStr<'a>` share `hashBytes` so `s.hash() = s.asStr().hash()` for all byte sequences. `HashMap<K, V>`, `HashSet<K>`, and `std::interner::Interner<K>` accept heterogeneous borrowed queries (`Q: Hash + Equivalent<K>`) across all probe, lookup, and removal methods (remaining source-compatible with `&K` callers through the blanket impl) and provide zero-allocation-on-hit insertion helpers (`HashMap::insertIfAbsentBorrowed`, `HashSet::insertBorrowed`, `Interner::internBorrowed`) bounded by `Q: Hash + Equivalent<K> + ToOwned<K>`.
- `trait`, `impl` and `Self` are reserved (`Self` cannot be the name of a type or a trait); `implement` and `traits` are still ordinary names. Trait and impl blocks end with `;` like every declaration.

### Deref

A type that holds another can say so with `Deref` (`type Target;`) and optionally `DerefMut: Deref`, returning a reference borrowed from `self` so non-`Copy` / non-`Clone` inner values are looked into in place without copying:

```tersus
@lang("deref")
trait Deref {
    type Target;
    fn deref(self: &Self) -> &Self::Target from self [{ }] [{ }];
};

@lang("deref_mut")
trait DerefMut: Deref {
    fn derefMut(self: &mut Self) -> &mut Self::Target from self [{ }] [{ }];
};

struct W { v: P };

impl Deref for W {
    type Target = P;
    fn deref(self: &Self) -> &P from self [{ }] [{ affirm *return = self.v; }] { return &self.v; };
};

w = W { v: P { x: 4, y: 5 } };
return w.x + w.y;                       // 9: the fields of the P it holds
```

- **Where the look-through applies.** A field read (`w.x`), `&*w` (or `&mut *w` via `DerefMut`), `*w`, a test of the variant (`w is E::A`), a cast (`w as E::A`), a `match` on the value, the base of an update (`P { x: 9, ..w }`) and `shrinks w` all step through `Deref::deref`, in code and in proofs. Inherent visible fields of the wrapper type resolve first (field-before-deref precedence), and only a field it does not expose is looked up through `Deref`. A type can be looked through in steps (`W` to a `W` to a `P`).
- **What it does not do.** The functions of what is held are not the functions of the holder: a method is called on the value inside (`(*w.deref()).total()`, and `w.total()` is an error). A value of the type is not a value of what it holds anywhere else: it is not given where a `T` is wanted, and `=` on it is the Eq of the holder, not of what it holds.
- **`deref` is an ordinary function.** It is lent its value (`&Self`), returns `&T from self`, can be called in code and in proofs, and what a caller knows of the referent is its contract (`*return = ...`). Because `deref` borrows `&T`, reading fields or matching through `Deref` borrows in place without moving; to move non-`Copy` fields out of a `Box<T>`, use `Box::unbox(b)`.
- **`Box<T>` implements `Deref` directly in `std::core::types`.** `impl<T, a: Alloc> Deref for Box<T, a>` (`type Target = T;`) returns `Addr::getRef(self.addr, 0, self.blk)` (ensuring `*return = at(self.blk, 0)`), with no special-case auto-deref bypasses in the elaborator. Inside `std::core`, `Box`'s private `addr`/`blk` fields resolve first; outside `std::core`, field privacy causes `b.addr`/`b.blk` to resolve through `Deref` onto the inner `T`.

### A trait with types

A trait can have positional type parameters (which each impl supplies) or associated types (`type Elem;`), and a generic struct can implement it:

```tersus
trait Seq<E> {
    fn len(self: &Self) -> Int [{ }] [{ affirm return >= 0; }];
    fn at(self: &Self, i: Int) -> E [{ affirm i >= 0; affirm i < len(self); }] [{ }];
};

trait GrowSeq<E> {                                     // a trait may call the functions of the traits before it
    fn append(self: &mut Self, x: E) -> Int writes(self) [{ }] [{ affirm len(*self) = old(len(*self)) + 1; }];
};

struct Two<T> { a: T, b: T, n: Int } invariant [{ affirm n >= 0; }];

impl<T: Clone> Seq<T> for Two<T> {                     // the types of the trait are given by the impl, in its own names
    fn len(self: &Self) -> Int [{ }] [{ affirm return = self.n; }] { return self.n; };
    fn at(self: &Self, i: Int) -> T [{ affirm i >= 0; affirm i < len(self); }] [{ }] {
        if i = 0 { return clone(self.a); };     // at clones an element out, so T is bounded by Clone
        return clone(self.b);
    };
};
```

- **Positional trait parameters are written between `<>`** (`trait Seq<E>`), a type for each, and an impl gives the types the trait has (`impl<T> Seq<T> for Two<T>`; `impl Seq for Two<T>` and a wrong number are parse errors). An impl for a struct with parameters names them after `impl`, as in `impl<T> Two<T>`, and each of its functions is for any `T`.
- **Associated types are declared with `type Name;` inside the trait and defined with `type Name = Ty;` inside each impl.** The prelude's `@lang("sequence") trait Sequence { type Elem; size; ghost fn atSpec; getRef; getMut; set; isEmpty; firstRef; lastRef; getClone; }` and `@lang("growable") trait Growable: Sequence { push; }` use an associated `type Elem` rather than a positional type parameter, so `List<T, a>`, `Array<T, n>`, `BoxSlice<T>`, and `String` implement `Sequence` (and `List<T, a>` and `String` implement `Growable`) for any `T` without requiring `T: Clone`. Bounds constrain the element type with `S: Sequence<Elem = Int>` or `S: Sequence` + `S::Elem`.
- **A contract of a trait calls its functions on `Self`**: `size(self)` is the function `size` of the type that implements the trait, whichever it is. In an impl, and in the code that uses it, `size(self)` is that type's function, so a contract that is written with it means what the impl promises: `size(v) = self.n` here. The check that the impl meets the trait (the function the checker adds, see above) calls the impl and proves the trait's output contract from the impl's, with `size(return)` and the other calls resolved to the impl's functions.
- **Trait signatures can say `writes(...)` and `from`** just like function signatures. An implementation can narrow the write targets or reference sources, but cannot add to them; parameter names can differ because the checker matches them by position. `old(...)` in a trait postcondition reads the entry value of an update parameter. For example, `fn update(self: &mut Self) -> Int writes(self) [{ }] [{ affirm size(*self) = old(size(*self)); }];` says that an update preserves the size reported by the trait.
- **The invariant of the struct is what makes a promise like `affirm return >= 0` provable** for `size`: without `invariant [{ affirm n >= 0; }]` the impl's `size` could return a negative `n` and is refused (`Could not prove: return >= 0`).
- **`size(v)`, `get(v, i)`, `set(v, i, x)`, `push(v, x)`, `first(v)` and `last(v)` on a struct are calls of its impl's function of that name**, in the code and in contracts, so a library type is used with the names of the lists. `v.size()` and `Sequence::size(v)` are the same call. A struct without the function is an error (`Plain::size is not defined before this call`).
- **`getRef`, `ghost fn atSpec`, and default `Sequence` methods (`isEmpty`, `firstRef`, `lastRef`, `getClone`)** in the prelude's `Sequence` (see Returning a reference): `fn getRef(self: &Self, i: Int) -> &Self::Elem from self` gives a read reference to the element in place, with postcondition `*return === Sequence::atSpec(self, i)` against the erased specification helper `ghost fn atSpec(self: &Self, i: Int) -> Self::Elem`, so callers reading an element never require `Clone` and the source stays frozen while the reference is live. `Sequence` provides four default trait methods inherited by every impl (`List<T, a>`, `Array<T, n>`, `BoxSlice<T>`, `String`, and user types):
  - `fn isEmpty(self: &Self) -> Bool` (`return = (size(self) = 0)`),
  - `fn firstRef(self: &Self) -> Option<&Self::Elem> from self` (`Option::None` iff `size(self) = 0`, otherwise `Option::Some` pointing to `Sequence::atSpec(self, 0)`),
  - `fn lastRef(self: &Self) -> Option<&Self::Elem> from self` (`Option::None` iff `size(self) = 0`, otherwise `Option::Some` pointing to `Sequence::atSpec(self, size(self) - 1)`),
  - `fn getClone(self: &Self, i: Int) -> Self::Elem where Self::Elem: Clone` (`return === Sequence::atSpec(self, i)` — method-level `where Self::Elem: Clone` lets non-`Clone` element types still implement `Sequence`). The prelude free helper `fn getClone<S: Sequence>(s: &S, i: Int) -> S::Elem where S::Elem: Clone` delegates to `s.getClone(i)`.
- **Default trait methods in `std::io` and `std::string`**: `std::io::Read` provides default methods `readAll(self: &mut Self, limit: Int)` and `readExact(self: &mut Self, dst: &mut List<Byte>, n: Int)` (preserving their `Result::Ok` length postconditions and `writes(...)` clauses); `std::io::Write` provides default methods `writeAll<'a>(self: &mut Self, src: Slice<'a, Byte>)`, `writeSlice<'a>(self: &mut Self, s: Slice<'a, Byte>)`, `writeStrView<'a>(self: &mut Self, s: Str<'a>)`, and `writeStr(self: &mut Self, s: &String)` (with `Cursor` and `BufWriter<W>` overriding `writeSlice`/`writeStrView` for direct/buffered fast paths, and free helpers `io::readAll`, `io::readExact`, `io::writeAll`, `io::writeSlice`, `io::writeStrView`, `io::writeStr` delegating to the trait methods); and `std::string::Format` provides default method `toFormattedString(self: &Self) -> String`.
- **A function over any type that implements a trait** has a bound on its type (see Bounded types below). Not yet: a trait with sizes.

A wrong call reads like this:

```
Type error: Counter::nothing is not defined before this call (there is no such function, or its impl comes later)
Type error: Counter does not implement Measure
Type error: Counter::label is ambiguous, several impls define it. Call the one that is meant by its path: <Counter as Name>::label(...) or <Counter as Code>::label(...)
Type error: impl Step for Counter lacks the function start
Type error: impl Step for Counter: start is fn() -> Int, but Step declares fn() -> Counter
```

See `examples/traits.tersus`, and `examples/rejected/` for `trait_input_stronger`, `trait_output_weaker`, `trait_missing_function` and `trait_ambiguous_call`.

### Equality

`=` and `!=` in code are a trait, `Eq`: std's (`lib/std/eq/eq.tersus`), which the compiler imports for a program, or the trait its package's marker binds the role to (see Implicit libraries):

```tersus
@lang("eq")
trait Eq {
    fn eq(self: &Self, other: &Self) -> Bool [{ }] [{ }];
};

@lang("exact_eq")
trait ExactEq: Eq { };

struct Point { x: Int, y: Int };
impl Eq for Point { };                           // compares x, then y (auto-derives ExactEq)

enum Shape { Circle { radius: Int }, Empty };
impl Eq for Shape { };                           // the same variant, with equal fields (auto-derives ExactEq)

if Point { x: 1, y: 2 } != Point { x: 1, y: 3 } { ... }      // !Eq::eq(...)
```

- **`a = b` is `Eq::eq(a, b)`, and `a != b` is `!Eq::eq(a, b)`**, for every type but `Int`, `Byte`, `Bool`, the fixed-width integers and addresses, which implement `Eq` and `ExactEq` by the language and are compared as the words they are. Both sides are lent to `eq`, so they are still there after the comparison.
- **`impl Eq for T { };` is the impl that compares the fields**, each with its own `Eq` (in order, for a struct; of the same variant, for an enum), and automatically derives `ExactEq` when every field satisfies `ExactEq`. A field whose type has no `Eq` is an error that names it (`Q is compared with =, which needs it to implement Eq, and Q does not: write impl Eq for Q { }; to compare its fields`), and so is a field that is a permission. A struct with types, `impl<T> Eq for Pair<T> { };`, implements `Eq` for `T: Eq` and `ExactEq` for `T: ExactEq`. A type that holds itself in a `Box` or in a list of itself is compared by the impl calling itself on the parts, which `shrinks self` proves to end.
- **A list, an array of a size, a Box, and tuples implement `Eq` when their elements implement `Eq`, and `ExactEq` when their elements implement `ExactEq`**, by the impls in `lib/std/eq/eq.tersus`; `Option`, `Result`, `String`, `Str<'a>`, `BoxSlice`, and other structs/enums with empty `impl Eq` auto-derive `ExactEq` when their fields satisfy `ExactEq`. `F32`, `F64`, `CowStr<'a>`, `HashMap<K, V>`, `HashSet<K>`, and `BitSet` implement non-structural `Eq` (and not `ExactEq`), comparing IEEE-754 non-NaN value equality, underlying UTF-8 bytes, entries, element sets, and bit masks respectively (`RawF32` and `RawF64` do not implement `Eq` because `NaN != NaN` breaks reflexivity). `std::eq::Eq` requires every implementation to prove reflexivity (`self === other => return === true` and `return === false => self !== other`), symmetry (`ghost fn eqSym`), and transitivity (`ghost fn eqTrans`). `std::ops::Hash` is declared `trait Hash: Eq` with a checked consistency proof method `ghost fn hashEq(self: &Self, other: &Self) -> Int [{ affirm self = other; }] [{ affirm Hash::hash(self) = Hash::hash(other); }]`, so every `Hash` implementation (including `Str<'a>`, `CowStr<'a>`, tuples, and custom coarse-`Eq` keys) proves `a = b => Hash::hash(a) = Hash::hash(b)` at compile time.
- **An `impl Eq` with a body may implement semantic or coarse equality**: `Eq` itself does not require `eq` to agree with structural value identity, so a custom impl can ignore cached metadata or compare reduced values (such as rational numbers). To certify that a manual or bounded `impl Eq` agrees with value identity (`return === (self === other)`), write `impl ExactEq for T { };` in the same module as `impl Eq` (non-diverging `Eq` impls only): the compiler emits a mandatory ghost identity checker and rejects any impl that can return `true` for differing values (`Could not prove`).
- **What the validator knows**: for types implementing `ExactEq` (including primitive words and auto-derived `impl Eq` over `ExactEq` fields), `if a = b` establishes `a === b` in the true branch and `a !== b` in the false branch. For types implementing only coarse `Eq` (not `ExactEq`), `if a = b` establishes `Eq::eq(a, b)` and imports that `impl Eq::eq`'s postconditions (including guarded `forall` postconditions at runtime `if a = b` branches; proof-spelled `a = b` imports scalar postconditions), without implying structural identity of fields.
- **A type parameter is compared only with a bound**: `fn same<T: Eq>(a: &T, b: &T) -> Bool { return a = b; }` (or `T: ExactEq` when callers/proofs also need value identity). Without a bound, `=` on a `T` is `T is compared with =, which needs it to implement Eq: bound it, as in <T: Eq>`.
- **In a proof or `define`, `===` and `!==` are the validator's value identity**, total over every non-function, non-`Uninit`, non-permission type whether or not it implements `Eq`; they are allowed only in proofs (`affirm`, `assume`, contracts, invariants, `forall`) and `define` expressions (rejected in runtime expressions). Proof and `define` `=` / `!=` denote `Eq::eq` / `!Eq::eq`, matching runtime expressions: primitive words and `ExactEq` types lower directly to value identity, non-`ExactEq` `Eq` types call `Eq::eq` / `!Eq::eq`, and non-`Eq` types are rejected (migrate structural identity assertions on non-`Eq` or unbounded generic types from `=` / `!=` to `===` / `!==`). Because `pred` macros expand at parse time, `=` inside a `pred` resolves per call-site type (`===` should be used in `pred`s meant to assert structural identity on arbitrary types). Unary `!` is also accepted on boolean proof terms (desugared to `= false`, with prefix precedence so `!a = b` parses as `(!a) = b` and `!(a = b)` negates the comparison), and bare boolean calls such as `affirm Eq::eq(a, b);` are accepted in proofs. `std::eq` declares weakened `Eq` and `@lang("exact_eq") trait ExactEq: Eq` (both re-exported from `std::prelude`).

### Bounded types

A type parameter can name the traits its type has to implement, and the function is written once for all of them:

```tersus
fn total<S: Sequence<Elem = Int>>(s: &S) -> Int [{ }] [{ }] {
    sum = 0;
    i = 0;
    while i < size(s) [{ affirm i >= 0; affirm i <= size(s); }] shrinks size(s) - i {
        sum = sum + get(s, i);
        i = i + 1;
    };
    return sum;
};

return total(push(push([], 3), 4)) + total(array(3, 5)) + total(Vec::new(0).push(10));    // a List, an Array and a Vec: 7 + 15 + 10
```

```tersus
fn head<S: Sequence<Elem = E>, E: Clone>(s: &S) -> E [{ affirm size(s) > 0; }] [{ affirm return = get(s, 0); }] { return clone(get(s, 0)); };
fn add<S: Sequence<Elem = Int> + Growable<Elem = Int>>(s: S, x: Int) -> S { return push(s, x); };
```

- **A bound can be a function shape**, with an explicit receiver mode on `Fn`: `F: Fn(&self, x: Int) -> Int` (shared / reusable), `F: Fn(&mut self) -> Bool` (exclusive / updating), `F: Fn(self, x: Int) -> Int` (consuming / one-shot), or `F: Fn(x: Int) -> Int` (non-capturing thin function). Long forms `self: &Self`, `self: &mut Self`, and `self: Self` are accepted identically (`FnMut` and `FnOnce` are retired). The shape takes named or unnamed parameters (lent `&T` and `&mut T` parameters included), a result type after `->`, and optional contracts that name the parameters and `return`: `F: Fn(&self, x: Int) -> Int [{ affirm x != 0; }] [{ affirm return >= 0; }]`. Each distinct shape is a trait the compiler makes for it, with one function `call` whose receiver is `&Self` for `Fn(&self, ...)` / thin `Fn(...)`, `&mut Self` for `Fn(&mut self, ...)`, and `Self` for `Fn(self, ...)`, carrying the shape's contracts. Inside the body, `f(args)` (or `(&mut f)(args)` on an owned `Fn(&mut self, ...)` value) calls that trait's `call` through the bound (and `f.call(args)` is the same call written in full). When one parameter has several shape bounds, `f(args)` calls the one whose `call` takes that many arguments, and two that both take them are refused (`the call of F is ambiguous: its callable bounds ... and ... both take its arguments`). Trait and `impl` methods also accept `&self`, `&mut self`, and `self` as shorthand for `self: &Self`, `self: &mut Self`, and `self: Self`. Giving a type that implements only `Fn(&mut self, ...)` where `Fn(&self, ...)` is wanted is refused at the argument (`apply needs F to implement Fn(&self, ...), and Counter does not`).
- **A bound is written after the parameter**, `S: Sequence<Elem = Int>`, with the types it gives the trait (which may be other parameters of the function, `S: Sequence<Elem = E>, E`, including a sibling type parameter, as in `F: Fn<T, T>`) and `+` between traits. The bound is on a type, not a size.
- **A list implements `Growable`, and a list, an array and a `Box` of an array of elements that are Clone implement `Sequence`, each of the type of its elements** (`get` clones an element out, so the impls are `impl<T: Clone> Sequence<Elem = T> for List<T>` and the like, and a list of a struct with no `impl Clone` is not a `Sequence`; an array cannot grow, so `add(array(2, 1), 3)` is `add needs S to implement Growable, and Array<Int, 2> does not`). A struct or enum implements what its impls say, with the types they give. A list's, an array's and a Box of an array's are the impls for them in `lib/std/prelude/prelude.tersus`. An impl can be written for a list, a Box or an array for a trait of the program's own (`impl<T> MySeq<T> for List<T>`), with `Self` the type it names; none of them has a literal of that form, so the functions of such an impl are written with the functions the type has. In a program that declares the traits itself, where there is no impl for them, a list implements `Sequence` and `Growable` and an array and a Box of an array `Sequence` by being one.
- **The arguments decide the types, as for any type parameter, and the call is checked against the bounds**: `total(push([], true))` is `total needs S to implement Sequence<Elem = Int>, and List<Bool> implements Sequence<Bool>`.
- **The body is checked once, where the function is defined, against its bounds alone.** Inside it a type parameter is a type of its own: a value of it can be moved, borrowed and given to a function written for any type, and it has the functions of the traits its bounds name and nothing else, whatever types the function is called with. So `fn m<T: Show>(x: &T) -> Int { return x.measure(); }` is `m calls measure on a T, and no bound of it has a function measure` even when every type it is called with has a `measure`, `Size::measure(x)` there is `m calls Size::measure on a T, and its bounds do not say T: Size`, and `x = y` on two `T`s needs `T: Eq`. Cloning a value of a type parameter needs a bound that makes it Clone, `T: Clone` (or `T: Copy`, since a Copy type is Clone): `fn twice<T: Show>(x: T) -> List<T> { return push(push([], clone(x)), x); }` is `twice clones a T, and its bounds do not say T: Clone`, and so is the clone of a `List<T>`. The same holds in every function: one with no bounds clones no value of a type parameter (see Type parameters), and neither does one nested in a function with bounds, which cannot have bounds of its own and is not given those of the function it is in. In a package with no prelude there is no `Clone` trait to bound a type parameter by, so a function with bounds there cannot clone a value of one unless the package gets the clone library. Concrete types in the body are checked as they are anywhere else (`Hash::hash(5)`, the functions of `String`).
- **A call of another function with bounds in such a body is checked against the callee's bounds**, with the bounds of the caller's type parameters standing in for impls: for `fn m<T: Size>(x: &T) -> Int`, `fn calls<U: Show>(y: &U) -> Int { return m(y); }` is `m needs T to implement Size, and the bounds of calls do not say U: Size`, and a bound `U: Size` meets it. An impl with bounds is followed the same way (a `Pair<T>` with `T: Show` meets `Show` through `impl<T: Show> Show for Pair<T>`), and a size the caller's bound names (`U: Feed<Array<Int, m>>`) can be the size of the callee's (`T: Feed<Array<Int, n>>`).
- **A function with bounds is validated once, where it is written, with its type parameters**, whether anything calls it or not (one of the compiler's libraries where the program uses it). Inside it a value of a type parameter is known only by what the traits of its bounds promise: `x.m()` (or `M::m(x)`) promises what `M::m` promises, not what an impl promises more (`Could not prove: return >= 0 (in f)` for a body that needs more), and `M::m` of a value in one function with bounds and in another it calls is one function, so a contract stated through `M::m(x)` holds across them. Each function of a trait is written by the compiler as a function with bounds that has the trait's contract, `M for $Self::m`, which is what a call through a bound is to the validator. It is then made for each list of types it is called with: `total` above is `total[List<Int>]`, `total[Array<Int, 3>]` and `total[Vec<Int>]` (the names of the functions that the program is made of), which are not validated again, and a caller that knows the type knows the impl's contract of the same call, so it can use a copy's contract stated through `M::m(x)`. A contract such as `affirm size(s) > 0;` is asked of each call. Other functions with bounds, and the contracts of any function, can call it. A copy is not checked again, except for whether it ends: a call through a bound promises to end, a copy whose impl's function may not (`~`, a closure written `~` among them) is `~` itself, as is a copy that calls one, so a function that has to end cannot call it (`that go[Spin] ends: it may diverge, and f may not`), and any copy-only recursive cycle is checked after the copy step (`checkCopyTermination`): every non-wrapper function in a non-`~` copy-only cycle (and in any copy-only cycle touching a `ghost` function) must carry a `shrinks` clause, otherwise the cycle is refused (`recursive cycle involving … has no shrinks clause`). The body that checked against its bounds is lowered once, with its type parameters, and checked for moves once (a value of a type parameter is moved, unless a bound makes the parameter `Copy`), and each copy is made from it by putting the types in (MIR.md, "The copy step"). A call through a bound is, in each copy, what the type the copy is for gives: `x.show()` (or `Show::show(x)`) is the function of that type's impl of `Show`, a copy of it when that impl has bounds; `x = y` is a comparison of words for an `Int`, a `Byte`, a `Bool`, a fixed-width integer or an address, and the type's `Eq` otherwise; a clone is the type's `Clone` impl, as for a value of that type anywhere (a word, an address, a function and a tuple are copied as they are); and a sequence function of the prelude's `Sequence` or `Growable` (`size(s)`, `s.get(i)`) is, for a list, an array and a Box of an array, the prelude's impl of it (whose body is the builtin of that name), and the impl's function for another type; what a copy knows of such a call is the trait's contract, except that the size and get of a list, an array and a Box of an array are their builtins (the trait's contracts of those impls are written with them), so a copy does not know the frame of `set` or `push` that the builtins have. Each of these meets the trait's contract that the body was validated with: an impl is checked against its trait, a comparison of words, a copy of a value and `eqBoxedArrays` give what `Eq` and `Clone` promise (`return = (self = other)`, `return = self`). A program's own trait named `Sequence` or `Growable` is like any other trait: a call of its function is its impl's, and a list, an array or a Box of an array with no impl of it uses the builtin of that name. A type parameter may have the name of the trait's own parameter (`fn total<E: Sequence<Elem = Int>>(s: &E)`). Two rules depend on the types a call gives, so the call is refused when they do not hold: a type argument is not a function type and does not hold a permission, as for a function written for any type (`the type T of f would be fn(Int) -> Int, and a type parameter is not a function`), and a copy whose array would be too big for a frame is refused (`f cannot be made as f[Array<Int, 3>] for this call: …`). A method that two bounds of one parameter both have is refused where it is written (`show is ambiguous for T, whose bounds give several: write Show::show(...) or Disp::show(...)`). A call is refused when its types cannot be worked out, do not meet the bounds or give a bound the wrong size, and a body that does not check against its bounds, or uses a value after moving it, is refused where it is defined, whether anything calls it or not. A function with bounds that nothing calls has no copy.
- **Sizes written inside a bound are matched too**: `T: Feed<Array<Int, n>>` requires the implementation's array size to equal the size matched for `n`. These sizes are part of the concrete function and companion instance names; other sizes remain ordinary size parameters.
- **A function with bounds that calls itself** gives the types it was made for (`count(s, k - 1)`); one that gives other types (`f(push([], s))`, a bigger one each time) is an error, since there would be a copy of it for each depth.
- **Not yet**: the types of the call have to be written by it, so a function with a type parameter of its own cannot call one with bounds with a type made of it (for `fn grow<S: Growable<Elem = E>, E>(s: S, x: E) -> S`, `fn h<T>(l: List<T>, x: T) -> List<T> { return grow(l, x); }` is `the type S of grow would be List<T>, which is made of a type parameter of the function that calls`); and a function with bounds is not a value.
- **An impl's types can be bounded too**, `impl<K: Hash, V> HashMap<K, V> { ... }`, with the same spelling as a function's. The functions of such an impl are checked once against the impl's bounds and made for each list of types they are called with, as a function with bounds is, so inside them a call of a trait's function on a value of a bounded type is the function of its bound, and in each copy the impl of that type (`Hash::hash(k)` for a `K: Hash`). The bound is checked at each call (`m.insert(...)` is `<HashMap>::insert needs K to implement Hash, and Plain does not`). An impl of a trait can have bounds too, `impl<T: Same> Same for Pair<T> { ... }`: `Pair<T>` implements the trait for the types that meet them (`Pair<Cell>` does when `Cell` implements `Same`, and a call through the trait or a bound of a function with `Pair<Plain>` is `needs T to implement Same, and Plain does not`), the functions and the checks of them against the trait are checked against the impl's bounds once, and each check is validated once, with the impl's types as type parameters, whether or not anything makes a copy of it (`impl Same for Pair: same does not meet what Same declares`). Such a function may call itself for a smaller type, as the impl for `Pair<Pair<Cell>>` calls the one for `Pair<Cell>`. A trait with no functions (a marker such as `Copy`) has no impl with bounds. An impl can also be written for `Int`, `Byte` and `Bool` (`impl Hash for Int { ... }`), as it can for a list, a Box and an array: these are the types with functions that no struct declares.
- **A function of an impl of a type can have bounds of its own**, with or without bounds on the impl:

  ```tersus
  impl<T: Show> Pair<T> {
      fn with<U: Size>(self: &Self, u: &U) -> Int { return self.a.show() + u.measure(); };
      fn make<U: Size>(a: T, b: T, u: &U) -> Self { return Self { a: a, b: b }; };
  };
  x = p.with(Cell { v: 0 }) + Pair::with(p, Cell { v: 0 });
  ```

  Its bounds are the impl's followed by its own, so its body is checked once against both (`self.a` has `Show`, `u` has `Size`, nothing else), and it is called as any function of the impl is, `p.with(c)` or `Pair::with(p, c)`, with each call checked against both (`<Pair>::with needs U to implement Size, and Plain does not`) and a copy made for each list of types, as for any function with bounds. It may take `self` lent, lent for updating or by value, or no `self`, may hold nested functions, and crosses modules and packages by its signature and bounds. Its own type parameters are named apart from the impl's, since the bounds of both would fall on one parameter (`<W>::f names T twice among its own type and size parameters and its impl's: give one of them another name`, and a function with bounds anywhere names each parameter once), and one that takes `self` lent for updating is called with `&mut` and the place, `Counter::bump(&mut c, x)`, as any function lent a value for updating is (`c.bump(x)` is `an update reference (&mut T) is not lent silently`). A trait method (required or default) may declare its own method-level `where` predicates over `Self`, the trait's type parameters, associated-type projections (`Self::Elem: Show`, `Self::Out = Int`), or its own method type parameters (`fn runWith<U>(&self, u: &U) -> Int where U: Show`). Callers—both concrete and generic through a trait bound—must satisfy those method-level predicates at the call site; a conditional default method is inherited by any impl and callable whenever its predicates hold for the concrete or bounded receiver. An impl of a trait may repeat or weaken the trait method's bounds or `where` predicates (with method type parameters matched positionally), but cannot add predicates not declared by the trait or stricter than the trait declares (`... adds bounds or where predicates not declared by the trait` / `... adds stricter bound ... than trait declares`). A function nested in another or written in a block has no bounds of its own (`a function with bounds on its types can only be defined at the top of the program or in an impl of a type, not in a block or a function`). Not yet: a function of an impl with bounds of its own is not checked against the variants of the type, so one named like a variant (`fn Circle<T: Show>(...)` in `impl Shape`) is not refused as a function without bounds is (`Shape::Circle is a variant, and cannot also be a function`).

### Function objects

A struct or enum can be called like a function by implementing a function shape for it, which is how a stateful callable with named fields is written:

```tersus
struct Adder { n: Int };
impl Fn(&self, x: Int) -> Int for Adder { fn call(&self, x: Int) -> Int { return x + self.n; }; };
fn apply<F: Fn(&self, x: Int) -> Int>(f: &F, x: Int) -> Int { return f(x); };
a = Adder { n: 10 };
return apply(&a, 5);    // 15
```

The impl is written for the shape, with `call` taking the receiver the kind says (`&Self`, `&mut Self` or `Self`) followed by the shape's parameters, and it is checked against the shape's contracts as any impl is checked against its trait. A named function can meet a function-shape bound: its wrapper's `call` calls the function directly. A thin `fn` value can also meet a bound: its wrapper holds the pointer and `call` uses only the pointer type's contract. In both cases the ordinary trait check proves the wrapper meets the bound's contract.

### Closures

A closure is an anonymous function written where a value is wanted, which captures the variables of the enclosing function that its body uses:

```tersus
fn apply<F: Fn(&self, x: Int) -> Int>(f: &F, x: Int) -> Int { return f(x); };
fn twice<F: Fn(&mut self) -> Int>(f: &mut F) -> Int { a = f(); b = f(); return a * 10 + b; };
n = 10;
plusN = fn(&self, x: Int) -> Int => x + n;
count = 0;
counter = fn(&mut self) -> Int { count = count + 1; return count; };
return apply(&plusN, 5) * 100 + twice(&mut counter);    // 1512
```

- **Syntax.** `fn(params) [contracts] { body }`, or `fn(params) [contracts] => expr` for `{ return expr; }`. `move fn(...)` captures every variable by value. A closure has no name and no `shrinks` clause, and may be written `~` after its contracts (`fn() -> Int ~ => spin(0)`) when it may not end, as a function may: one that calls a function that may not end has to be. A nested `fn name(...)` declaration captures nothing, as before.
- **Captures.** Each variable the body uses is captured by how it is used: read only and `Copy`, it is copied in at creation (so a later update of the variable is not seen by the closure); read only and not `Copy`, it is borrowed (`&T`); assigned, borrowed for updating or given to a `&mut` parameter, it is borrowed for updating (`&mut T`); moved (given to a by-value parameter, returned, put in a value), it is taken by value. A function defined at the top of the program is not a variable here: the body calls it by name, as any function's body does, so the call is checked against its contract. With `move`, every capture is by value: `Copy` values are copied and others moved, and an update then changes the closure's own copy. Borrowed captures are reference fields of the closure's struct, so the usual loan rules apply while the closure is live: a variable it borrows for updating cannot be used by the enclosing function, and one it borrows for reading cannot be updated or moved.
- **Receiver modes.** A standalone capturing closure must declare its receiver mode (`fn(&self, ...)`, `fn(&mut self, ...)`, or `fn(self, ...)`); a non-capturing closure omits `self`, and an inline closure passed directly to a bounded parameter may omit `self` to take the bound's mode. A closure body is checked against its declared receiver mode: reading captures requires at least `&self`, updating requires `&mut self`, and moving a non-`Copy` capture or capturing a linear value requires `self`. Adaptation follows `&self` → `&mut self` and (when non-linear and not returning `from self`) `&self` / `&mut self` → `self`; non-capturing `Fn(...)` accepts only non-capturing closures and named functions.
- **Types left out.** A parameter's type, and the result type, may be left out where the closure fills a parameter bounded by a function shape: they are taken from the shape, with the call's type parameters first worked out from its other arguments. Where nothing gives them they are written, and a missing one is refused: `write the type of x: nothing here says what this closure takes`.
- **Contracts.** A clause of the closure's input contract that mentions only captured variables, not its parameters, is proved where the closure is made and assumed in its body (it is the closure struct's invariant, so for an `&mut self` closure it must hold again after each call). Clauses about parameters are checked against the bound's contract where the closure is given, as for a function object.
- **Calling directly.** A closure held in a local is called as `f(args)` for `&self` / `self` / non-capturing closures, and explicitly as `(&mut f)(args)` for `&mut self` closures. The closure's struct is `Clone` when every capture is `Clone` and none is borrowed for updating, and `Copy` when every capture is `Copy`, so the same closure can be given to two calls.

### Higher-order functions

The library has higher-order functions over lists and arrays, as free functions in the way `size` and `get` are free functions (in `lib/std/core/clone.tersus`, which every program has unless it opts out of the prelude). Each takes its closure through an `Fn` bound and borrows each element by `&T` so read-only traversals do not clone elements (inside a closure or named callback, dereference explicitly with `*x` or `(*x).field`; `filter` clones only the elements that pass):

```tersus
fn map<T: Clone, U, F: Fn(&self, &T) -> U>(xs: &List<T>, f: &F) -> List<U> [{ }] [{ affirm size(return) = size(xs); }];
fn filter<T: Clone, F: Fn(&self, &T) -> Bool>(xs: &List<T>, f: &F) -> List<T> [{ }] [{ affirm size(return) <= size(xs); }];
fn fold<T: Clone, A, F: Fn(&self, A, &T) -> A>(xs: &List<T>, init: A, f: &F) -> A;
fn any<T: Clone, F: Fn(&self, &T) -> Bool>(xs: &List<T>, f: &F) -> Bool;
fn all<T: Clone, F: Fn(&self, &T) -> Bool>(xs: &List<T>, f: &F) -> Bool;
fn find<T: Clone, F: Fn(&self, &T) -> Bool>(xs: &List<T>, f: &F) -> Int [{ }] [{ affirm return >= 0 - 1; affirm return < size(xs); }];
fn sortBy<T: Clone, F: Fn(&self, &T, &T) -> Bool>(xs: &List<T>, less: &F) -> List<T> [{ }] [{ affirm size(return) = size(xs); }];
```

What a caller can prove is said without calling the closure (a contract may not call one): `map` keeps the size, `filter` keeps at most the size, `find` gives the index of the first element that passes or -1, and `sortBy` (a stable bottom-up merge sort by the `less` closure, taking `&T, &T`) keeps the size. The array forms are named for the array, since a function name is defined once, and borrow elements by `&T` in the same way: `mapArray` and `sortArrayBy` give an `Array<U, n>` and an `Array<T, n>` of the same size, `filterArray` gives a `List<T>`, and `foldArray`, `anyArray`, `allArray` and `findArray` are the array forms of the rest, with the same contracts. See `examples/higher_order.tersus`.

`HashMap` and `HashSet` have the same three as free functions in their libraries, in bucket order as `entries()` and `elements()` are: `hashMapForEach(map, f)` and `hashSetForEach(set, f)` take an `Fn(&mut self, &K, &V) -> Int` (for a set, `Fn(&mut self, &K) -> Int`) through `&mut`, call it on every entry or key and give the count; a read-only closure is given as one too. `hashMapFold(map, init, f)` and `hashSetFold(set, init, f)` take an `Fn(&self, A, &K, &V) -> A` (for a set, `Fn(&self, A, &K) -> A`) and give the fold of it from the initial value. `hashMapRetainIf(map, f)` and `hashSetRetainIf(set, f)` take an `Fn(&self, &K, &V) -> Bool` (for a set, `Fn(&self, &K) -> Bool`), take the map or set by value and give a new one of what passes; they promise no count, as `entries()` promises nothing of what a scan finds. Updating closures bound to a variable (`f = fn(&mut self, k: &K, v: &V) -> Int { ... }; hashMapForEach(&m, &mut f);`) work through the validator as well as read-only closures.

### Variadic functions

A function can take any number of trailing arguments, each of its own type, through a pack of types:

```tersus
trait Measure { fn measure(self: &Self) -> Int [{ }] [{ affirm return >= 0; }]; };

fn total<..T: Measure>(args: &..T) -> Int [{ }] [{ affirm return >= 0; }] {
    sum = 0;
    for a in args { sum = sum + a.measure(); };
    return sum;
};

return total(3, true, 0 - 4);    // each argument has a type that implements Measure
```

- **`..T` is a pack of types**, written among the type parameters with bounds like any of them (`<..T: Measure + Named>`, or `<..T>` with none). A function has at most one, and its last parameter is the pack: `args: &..T` lends each argument, as a `&T` parameter is lent (the caller keeps it, and plain values and temporaries are accepted), and `args: ..T` takes each by value, moved unless it is `Copy`. Other parameters come first (`fn log<K: Hash, ..T: Format>(key: K, args: &..T)`). `..T` is the type of the pack parameter and of nothing else (`List<..T>` is `..T is a pack of types: only the pack parameter has it`).
- **A call needs no marker**: the arguments after the fixed parameters fill the pack, and a call with none gives an empty pack. Each argument meets every bound of the pack, and an argument that does not is named by its position: `show needs T (argument 2, P) to implement Measure`. A bound whose trait has positional type parameters is solved across the pack, so in `fn firsts<E: Clone, ..S: Seq<E>>(seqs: &..S)` every argument implements `Seq` for one `E`.
- **Result packs and pack tuples**: a parameter pack's bounds on a parameterized trait may introduce result packs paired one-for-one with each element of the pack (`fn runAll<..F: Fn(self) -> ..R>(fns: ..F) -> (..R)`, `fn heads<..S: Seq<..E>, ..E: Clone>(xs: &..S) -> (..E)`; result packs bind positional trait arguments rather than associated types such as `Sequence::Elem`). Inside the generic body, `(..R)` is a pack tuple built from `()` (empty) and `(e, ..rest)` (prepending element `k` onto a recursive slice starting at `k + 1`, with alignment checked once on the generic body and length `size(return) = size(args)` verified once). Each concrete call specializes `(..R)` to a first-class inline tuple type `(R0, R1, ...)` of arbitrary arity, which callers unpack with `() = e;`, `(a,) = e;`, or `(a, b, ...) = e;`.
- **Inside the body the pack is used through `size(args)`, `get(args, e)` and loops**, and it is no value of its own (`x = args;` is `args is a pack of arguments, not a value: use size(args), get(args, i) or a for loop over args`):

  | Form | Meaning |
  |---|---|
  | `size(args)` | the number of arguments |
  | `get(args, e)` | the argument at `e`, which must be fixed in each copy: numbers, `size(args)`, the index of a loop over the pack, and `+ - *` of those |
  | `for a in args { ... }` | the body once for each argument, in order |
  | `for i in lo..hi { ... }` | over a range whose bounds mention the pack and are fixed in each copy, as `0..size(args)`; after it `i` is `hi` |
  | `for i, a in args { ... }` | both |

  A loop over the pack needs no `shrinks`: its index runs from `lo` to `hi`, which the validator knows, and it can have an invariant of the program's, which holds where each iteration starts, before its element (`for i, a in args [{ affirm t >= 2 * i; }] { t = t + a.measure() + 2; }`), as a `for` loop can; the invariant cannot name the element, which is bound only inside each iteration (name the index with `for i, a in args` and read it as `get(args, i)`), and its reads of the pack are checked in range wherever it is checked. Its body cannot assign its index or its element, and loops nest.
- **Each element has a type of its own**, which has the pack's bounds and nothing else: `get(args, 0)` and `get(args, 0)` have one type, the element of a loop and `get(args, i)` on its index have one type, and any other two have two (`x = get(args, 0); x = get(args, 1);` is `expected the type of get(args, 0), got the type of get(args, 1)`). The element of a loop over the pack, and what its body reads of the pack at an index that is not a number, have a type of their own in each iteration, so a variable outside the loop cannot keep one (`xs = []; for a in args { xs = push(xs, clone(a)); };` is `xs would keep an element of args after the loop over it, ...`).
- **Ownership.** An element of a lent pack is read, and a variable given one is a view of it, as `x = p.xs` is for a lent `p`; it cannot be moved. An element of a pack taken by value at a number can be moved, once (`eat(get(args, 0)) + eat(get(args, 0))` is a use of `get(args, 0)` after it was moved); one at another index can be read and not moved. `for a in args` over a pack taken by value takes the elements, so each can be moved and no element is used after the loop (`size(args)` still is: it is a number); `for a in &args` reads them and keeps it.
- **Contracts** use `size(args)` and `get(args, e)`, and a `forall` over the indices of the pack, which each copy makes one fact for each argument:

  ```tersus
  fn total<..T: Measure>(args: &..T) -> Int [{ affirm size(args) >= 1; affirm forall i in 0..size(args): Measure::measure(get(args, i)) >= 0; }] [{ affirm return >= 0; }] { ... };
  ```

  A `get` needs its index in range, `0 <= e < size(args)`, as a `get` of a list does, in code and in a validation statement alike: the body is refused where an index may be out of range for some number of arguments its contract allows, and accepted under a branch or contract that rules it out (`Could not prove: index < size(list) (in f)` for `get(args, i + 1)` in `for i in 0..size(args)`). A read in a loop's invariant is checked wherever the invariant is (on entry and after each iteration), and a read in a contract is checked too, a `forall`'s for every index it ranges over: an input contract's under the input contract before it, an output contract's under the input contract and the output contract before it (`Could not prove: 0 < size(args) (in the contracts of f)` for `[{ }] [{ affirm get(args, 0) = get(args, 0); }]`). Validation statements, `define`s and contracts read the pack as code does, at the index of a loop over it too (`for i, a in args { affirm Measure::measure(get(args, i)) = Measure::measure(a); }`), and an element can be given to a generic struct or function like any value (`h = Hold { u: clone(get(args, 0)) };`). A `forall` that reads the pack at its index needs bounds every copy fixes, and one whose bounds name anything else is refused where it is written (`a forall over the elements of args is written forall i in lo..hi with bounds fixed in each copy ...`).
- **A function of an impl can take a pack** as any function of an impl can have bounds: `impl S { fn add<..T: Measure>(self: &Self, args: &..T) -> Int { ... }; }`, called as `s.add(2, true)` or `S::add(s, 2, true)`.
- **Each call is made into a copy for its arguments' types**, `total[Int, Bool, Int]` above, as a function with bounds is: in it the pack is one parameter for each argument, `size(args)` is a number, `get(args, k)` is the parameter at `k`, each loop over the pack is its body once for each argument, and an `if` whose test the copy knows keeps only the branch it takes (so `if size(args) > 0 { ... get(args, 0) ... }` is fine with no arguments). The body itself is checked once, against its bounds alone, and validated once, with the pack a list of its arguments of `size(args)` elements, whatever the calls give: its contracts have to say what it needs of the number of arguments (`[{ affirm size(args) >= 1; }]` for a body that reads `get(args, 0)` with no test of `size(args)`), and a copy is not validated again. Nothing makes a tuple, so a call with no arguments, one, or more than sixteen is the same.
- **Forwarding.** The pack, or a part of it, `slice(args, a, b)` (arguments `a` to `b - 1`), given as the last argument of a call to a variadic function fills the callee's pack, after the callee's fixed parameters and any plain arguments that come first in its pack (`g(x, args)`, `total(5, args)`). Each copy spreads it into the callee's arguments, so `f[Int, Bool]` forwarding `slice(args, 1, 2)` calls the same `g[Bool]` that `g(true)` does. The bounds of a slice are fixed in each copy, as an index of `get` is, and `0 <= a <= b <= size(args)` is a proof obligation of the body, for every number of arguments its contract allows: `Could not prove: lo <= hi (in r)` for `slice(args, 1, size(args))` with no argument ruled out, and `Could not prove: hi <= size(xs) (in f)` for `slice(args, 0, 3)` with no arguments and no guard. The caller's bounds have to say what the callee's pack needs of each element, which is checked where the forward is written (`f forwards args to h, which needs each element of its pack U to implement Measure, and the bounds of ..T in f do not say it: add Measure to them`), and the callee's contracts are proved where the forward is written, for every number of arguments the caller's contract allows. A lent pack is forwarded only to a lent pack; a pack taken by value can be lent to a lent pack and kept, or given to a pack taken by value, which moves it (`args was forwarded at line 3:12 to a pack taken by value and cannot be used after it`), apart from elements outside bounds written as numbers, which the call does not give: the head can be moved before, given in the same call (`g(get(args, 0), slice(args, 1, size(args)))`) or borrowed while the rest is forwarded. A forward in a `define` is refused as in a contract. Recursion of a function through a shrinking slice of its own pack needs no `shrinks` (it is measured by `size(args)`), while functions that call each other through packs each need one (`shrinks 2 * size(args)` and `shrinks 2 * size(rest) + 1` for a function that forwards its tail to a helper that calls it back):

  ```tersus
  fn sum<..T: Measure>(args: &..T) -> Int {
      if size(args) = 0 { return 0; };
      return get(args, 0).measure() + sum(slice(args, 1, size(args)));
  };
  ```

  A forward that grows the pack is refused as a function with bounds made for a bigger type at each call is (`f calls itself with the types Int, ...`), and one that gives the whole pack to its own function does not end (`f(args)` in `f`). The pack is forwarded only as the last argument, once, and only to a pack: `slice` anywhere else, a loop over a slice (`for i in a..b` and `get(args, i)` does that), and the pack given to a function with no pack are refused.

## Expressions

Expressions can be literals, variables, function calls, parenthesized expressions, infix operations, expression-valued `if`/`else` and exhaustive `match`. A value block contains statements followed by its result expression without a semicolon.

```tersus
5
[1, 2, 3]
x
size(x)
first(xs) + last(xs)
(10 - 5) - 5
```

The current infix operators are:

- Arithmetic: `*`, `/`, `%`, `+`, `-`
- Relations: `=`, `!=`, `<`, `>`, `<=`, `>=`
- Connectives of Bools: `&&` (and), `||` (or) and the prefix `!` (not)

Infix operators bind in five levels, tightest first: `*`, `/` and `%`, then `+` and `-`, then the relations, then `&&`, then `||`. Each level associates left, so `return = n + 1` reads as `return = (n + 1)` and `a + 1 < b * 2` as `(a + 1) < (b * 2)`. `!` binds tighter than all of them (`!a && b` is `(!a) && b`, and `!(a = b)` needs its parentheses). Use parentheses when the intended grouping is not clear.

### Connectives

`a && b` and `a || b` take two Bools and `!a` one, and give a Bool. They are lazy: `b` is evaluated only when `a` does not decide the result (`a` is true for `&&`, false for `||`), so `n != 0 && 10 / n > 1` does not divide by 0 and a call on the right is not made. The validator knows what the left side gave when it checks the right one, so a test can guard what follows it:

```tersus
while i < size(l) && get(l, i) != 0 [{ affirm i >= 0; affirm i <= size(l); }] shrinks size(l) - i {
    i = i + 1;
};
```

`get(l, i)` is valid there because `i < size(l)` holds when it is evaluated, and `if i >= size(l) || get(l, i) = 0 { ... }` is valid for the same reason. Both sides must be Bools (`x && true` for an `Int` `x` is `expected Bool, got Int`).

A condition is checked as the tests it is made of. After a `||` the validator knows only what both of the ways in have in common (it does not keep "this test or that one"), so inside `if a > 0 || b > 0 { ... }` nothing is known of `a` or `b` from the test, and a loop with `||` in its condition needs an invariant that does not depend on which test held. `&&` loses nothing: both tests hold in the body.

In a proof there is `&&` and not `||` or `!`: `affirm a > 0 && b > 0;` is the two statements `affirm a > 0; affirm b > 0;` (in a contract, an invariant or in a program), and a proof with `||` or `!` is refused. A fact that is a choice is written as the `if` that decides it.

## Builtins

The standard library seeds these builtin functions:

- `size(list)`: returns the length of a list.
- `first(list)`: returns the first element of a non-empty list.
- `last(list)`: returns the last element of a non-empty list.
- `get(list, index)`: returns the element at `index`, counting from 0. The index must satisfy `0 <= index < size(list)`.
- `toByte(x)` and `toInt(b)`: an `Int` from 0 to 255 as a `Byte`, and a `Byte` as an `Int` (see Bytes).
- `push(&mut list, x)` / `list.push(x)`: appends `x` to `list` in place and returns `0`. Free-function calls require an explicit `&mut` borrow (or an incoming `&mut` parameter); method syntax `list.push(x)` borrows the receiver mutably automatically.
- `pop(&mut list)` / `list.pop()`: drops the last element of `list` in place and returns `0`. The list must not be empty (`Could not prove: size(list) > 0` otherwise); the remaining elements stay in their places. There is no `pop` of an array, whose size never changes.
- **Methods.** The functions of a list can be written as methods: `l.push(x)`, `l.pop()`, `l.size()`, `l.get(i)`, `l.set(i, x)`, `l.first()`, `l.last()` are `push(&mut l, x)`, `pop(&mut l)`, `size(&l)`, `get(&l, i)`, `set(&mut l, i, x)`, `first(&l)`, `last(&l)`, and `size`, `first`, `last`, `get` and `set` are methods of an array and of a Box of an array too (`examples/list_methods.tersus`). A list literal is not given a method (`[1, 2].size()` does not parse): name it first.
- `set(&mut seq, index, x)` / `seq.set(index, x)`: replaces the element at `index` of a `List<T>`, `Array<T, n>`, or `BoxSlice<T>` in place and returns `0`. The index must satisfy `0 <= index < size(seq)`.
- `array(n, x)`: returns an array of `n` copies of `x`, an `Array<T, n>`. The size is a constant that is not negative (see Arrays).
- `#[1, 2, 3]`: an array written out, the elements being literals, an `Array<Int, 3>`.
- `+` and `-`: integer arithmetic.
- `*`, `/` and `%`: integer arithmetic. `/` rounds down and `x % y` is what is left, `x = (x / y) * y + x % y`, so it has the sign of `y` (`-7 % 3` is `2`, `7 % -3` is `-2`). Like `/`, a divisor must be shown to be non-zero.
- `=`, `!=`, `<`, `>`, `<=`, `>=`: integer relations returning booleans.

`first` and `last` have builtin input contracts requiring the list size to be greater than zero. The validator checks that with the arithmetic (see Arithmetic), so a call such as `first(l)` needs `size(l) > 0` to be known (from a literal list, a guard or an earlier `affirm`) and fails with `Could not prove: size(list) > 0` otherwise. They also export `return = get(list, 0)` and `return = get(list, size(list) - 1)`, so facts about the elements of a list (a `forall`, or `get(l, 0) = x`) reach `first(l)` and `last(l)`. Concrete evaluation still rejects empty lists and wrong argument types.

`push`, `set`, and `pop` update a sequence in place through a mutable reference and return `0`. Free-function calls borrow an owned destination explicitly (`push(&mut xs, x)`), including a field or an indexed place, while dot-method calls (`xs.push(x)`, `xs.set(i, x)`, `xs.pop()`) auto-borrow the receiver mutably. An existing mutable reference can be passed directly, and an incoming `&mut` parameter is reborrowed as in an ordinary call. `push` and `set` consume `x`, and `pop` drops the last element without returning it. The validator checks bounds and enclosing struct invariants; these operations require an element type that does not hold references and cannot appear in a proof or `shrinks` clause.

```tersus
xs = [1, 2];
xs.push(3);
xs.set(0, 9);
xs.pop();
affirm size(xs) = 2;
affirm get(xs, 0) = 9;
```

`get` and `set` have a builtin input contract requiring `index >= 0` and `index < size(list)`. It is checked with the primitive `checkRel` rewrite, so a call with a concrete list and index needs no proof, while a symbolic index must already be provable at the call site, usually from the enclosing function's contract or a loop invariant:

```tersus
a = [5, 6, 7];
x = get(a, 2);          // fine: 0 <= 2 < 3
// y = get(a, 3);       // rejected: 3 < 3 does not hold

// The contract has to show both bounds, since the body can only assume them.
fn at(lst: List<Int>, i: Int) -> Int [{
    rewrite checkRel i >= 0;
    rewrite checkRel i < size(lst);
    affirm i >= 0;
    affirm i < size(lst);
}] [{ }] {
    return get(lst, i);
};
```

`push` has a builtin output contract, `size(return) = size(list) + 1` and `get(return, size(list)) = x` (the new element sits at the old size), which is instantiated at every call. That is what lets a function that builds a list state its size in its own output contract (see `examples/build_list.tersus`). An empty list is the literal `[]`.

A call can be nested in the arguments of another (`push(push(l, 1), 2)`, `n + f(n - 1)`), and the output contract of the inner call is known for its result, so `size(return) = size(l) + 2` holds for the first and `r >= n` follows from `f`'s contract in the second.

`set` has the same input contract as `get`, and a builtin output contract, `size(return) = size(list)` and `get(return, index) = x`. Since lists are values, `set` does not change its argument: update a variable by assigning the result back to it.

```tersus
a = [1, 2, 3];
b = set(a, 1, 20);      // [1, 20, 3]; a is still [1, 2, 3]
a = set(a, 0, 9);       // [9, 2, 3]
// c = set(a, 3, 0);    // rejected: 3 < size(a) does not hold
```

So `push` and `set` say what they wrote, and a function can repeat it in its own output contract (see `examples/element_facts.tersus`):

```tersus
l = [4, 5];
r = push(l, 9);
define n = size(l);
affirm get(r, n) = 9;         // the new last element

a = [1, 2, 3];
i = 1;
b = set(a, i, 20);
affirm get(b, i) = 20;        // the element just written
// affirm get(b, 0) = get(a, 0);   // rejected: the other elements are not covered yet
```

Every other element is unchanged, which the contracts state with a `forall` (see `forall` below). `push(l, x)` exports `forall j in 0..size(l): get(return, j) = get(l, j)`, and `set(l, i, x)` exports the same with the guard `j != i`. Like any `forall`, they are used at the elements a program reads:

```
a = [10, 20, 30];
b = set(a, 1, 99);
affirm get(b, 0) = get(a, 0);   // an element before the one written
affirm get(b, 2) = get(a, 2);   // and one after it
// affirm get(b, 1) = get(a, 1);   // rejected: set changed this one
```

See `examples/frame_facts.tersus`. `examples/update_list.tersus` updates every element of a list in a loop.

Lists are built with `push`, updated with `set`, and read by `get`, `first` and `last`. A list holds elements of one type, and the element type is part of the list's type (`List<Bool>`).

## Statements

### Assignment

Assignments bind a variable in the current scope. If a variable already exists in the current or parent scope, assignment updates that existing binding.

```tersus
x = 5;
xs = [3, 6, 9];
n = size(xs);
```

### Local declarations

`let name = expression;` introduces a local instead of assigning an existing binding (a bare name always introduces a local variable even when it also names a declared struct; write `let Name { }` or `let Name { .. }` to match a struct constructor pattern in `let`). `let name: Type = expression;` also checks the initializer against that type, so an empty list can have an explicit element type. `let pattern = expression;` accepts any irrefutable pattern (wildcards `_`, tuples `(a, b)`, structs `Point { x, y }`, nested products) using pattern-binding view semantics (read-only bindings do not consume or dissolve the subject; `(a, b) = t;` and `T { ... } = s;` retain consuming destructuring/`Dissolve` semantics). Refutable patterns require `let pattern = expression else { ... };`: the initializer and `else` block are resolved in the pre-binding environment (so `else` sees outer shadowed names), initializer effects apply to both paths, `else` is checked in isolation so its reference mutations never leak into the success continuation, and every path through `else` must structurally leave the function (`return`, blocks, `with` blocks, or branches/exhaustive `match` whose every arm returns; `~`, `assume false`, loops, possibly nonterminating calls, and nested `fn` definitions do not count). On mismatch, transient test loans are released and any owned initializer or `Deref` temporary is dropped before entering `else`, without dropping an existing named or borrowed source. On success, pattern bindings enter the surrounding lexical scope directly, retaining any needed backing temporary until dependent bindings end in LIFO order. An initializer sees the previous binding; new locals are visible only after the declaration and only in their scope. They can be reassigned normally; `let` does not add immutability or require `mut`.

```tersus
let names: List<String> = [];
let x = 3;
{
    let x: Bool = true;
    x = false;
};
affirm x = 3;
let first = if size(names) > 0 { clone(get(names, 0)) } else { "none" };
```

### Return

`return` evaluates an expression, stores it as the return value of the program or function call, and ends it. Statements after a `return` do not run, including when the `return` is inside a nested block, `if` or `while`; since nothing can run them, the validator does not check them either (an `affirm` there is not proved).

```tersus
return size(xs);
```

A program that ends without `return` has no return value, and a function that does so fails evaluation.

### Blocks

Blocks introduce a nested statement queue and parent scope.

```tersus
x = [3, 6, 9];
{
    x = [1];
};
return size(x);
```

In the current implementation, assignment searches parent scopes before creating a new local binding. Reassigning `x` inside the nested block updates the outer `x` if it already exists.

### If / Else

`if` runs one of two blocks depending on a boolean condition. `else` is optional, and `else if` chains.

```tersus
x = 5;
label = 0;
if x < 4 {
    label = 1;
} else if x < 9 {
    label = 2;
} else {
    label = 3;
};
return label;
```

- The condition must have type `Bool`. It can use `&&`, `||` and `!` (see Connectives). The checker rejects nonboolean conditions before execution.
- Like `fn` definitions and blocks, an `if` statement is ended with `;`.
- Each branch is a block. Assignments to variables that already exist outside update them, and a variable first assigned inside a branch is local to it. Declare the variable before the `if` (`label = 0;` above) to use it afterwards.
- `if`, `else`, `let` and `while` are reserved words; `iffy` and `elsewhere` are still ordinary names.
- `return` is allowed inside an `if` body (see Early return below).
- Loops are described in the next section.

#### Expression results

An `if` expression requires `else`, and each branch ends with a compatible result expression without a semicolon. Earlier statements in a branch keep their ordinary meaning and local scope. The selected branch alone runs. The result may initialize a variable, be returned, passed to a call, or appear in a tuple, list, record or larger expression. Validation uses the same branch facts and sound joins as statement `if`, so guarded bounds and casts remain checked inside the branch rather than being evaluated before its guard.

```tersus
fn firstOr(items: &List<Int>, fallback: Int) -> Int {
    return if size(items) > 0 { first(items) } else { fallback };
};
let n = if true { let base = 3; base + 1 } else { 0 };
```

#### Single-variant conditions

An exhaustive `match` with one constructor and no field bindings still evaluates and type-checks its subject, but does not read a tag or call an implicit `Deref` provider. The checker can resolve the provider's `Target` type without evaluating the call. An unrelated subject type is rejected even though the arm needs no payload.

`if let pattern = subject { ... } else { ... }` tests any pattern (flat or structural, including wildcards, tuples, nested constructors, field shorthand, and trailing `..`) without requiring a full match. The subject is evaluated once. Pattern bindings exist only in the success branch and hide outer bindings; the failure branch sees the outer names. In both `match` and `if let`, a pattern cannot repeat a field or a binding name across an arm, place `..` before another field, repeat `..`, or bind a field hidden by module privacy. When a pattern needs an implicit `Deref`, its tag and field bindings use the same result, without calling the provider again for each field. Payload access is checked against the selected variant; read-only bindings do not consume the subject. `else` is optional for a statement and required when the condition produces a value.

```tersus
if let Shape::Circle { radius: radius } = shape {
    area = radius * radius * 3;
} else {
    area = 0;
};
```

When a by-value parameter names a particular variant (for example, `shape: Shape::Circle`), the validator checks the argument's current tag at the call. The callee can use that fact about the incoming value, but a write through a mutable alias does not carry the fact to the replacement value. Returning a value does not prove its tag to the caller. Before reading its variant payload or passing it to a narrowed parameter, prove the tag with a postcondition or a tag test.

#### Validating branches

The validator checks each branch assuming the condition holds (or, for `else`, that it does not), so a guard can make a builtin's contract provable:

```tersus
fn firstOr(lst: List<Int>, fallback: Int) -> Int {
    r = fallback;
    if size(lst) > 0 {
        define s = size(lst);
        rewrite eqToGtZero s;
        r = first(lst);
    };
    return r;
};
```

For a relation condition the branch assumes the relation (`size(lst) > 0`), and the `else` branch assumes its negation (`<` becomes `>=`, `>` becomes `<=`, and so on). Equality has no negation to record, so the `else` branch of `x = y` learns only that the condition is false. Every condition also records whether its boolean is `true` or `false`.

After the `if`, only facts that **both** branches establish are kept. For each outer variable a branch assigned, the validator introduces a fresh value that equals the variable's final value in either branch, and keeps a fact about it only if both branches prove it. A fact that holds only under the condition, including the condition itself, is not known after the `if`:

```tersus
fn f(n: Int) -> Int {
    y = 0;
    if n < 6 {
        y = 1;
        rewrite eqToGtZero y;
    } else {
        y = 2;
        rewrite eqToGtZero y;
    };
    affirm y > 0;   // both branches proved it, so this validates
    affirm n < 6;   // rejected: only the then-branch knew this
    return y;
};
```

The join reads what it keeps off the two branches' facts, without asking what the program needs later:

- every fact that held before the `if`, as it was (one about the old value of a variable a branch assigns stays about that old value, not the variable's new one),
- the facts both branches add once each branch's values are renamed to the joined ones, and
- for each variable the branches assign, the constants each branch bounds it by, and its distance from the value it was computed from directly and from the other end of each fact stated about it (`x = y + 1;` in one branch and `x = y + 2;` in the other keep `y + 1 <= x <= y + 2`), with the weaker bound of the two branches and nothing that either branch lacks.

```tersus
fn f(c: Int, y: Int) -> Int {
    x = 0;
    if c > 0 { x = 1; } else { x = 2; };
    affirm x > 0;           // the join keeps 1 <= x <= 2
    z = y;
    if c > 0 { z = y + 1; } else { z = y + 2; };
    affirm z > y;           // and y + 1 <= z <= y + 2
    if c > 5 { return 1; };
    return x;
};
```

The validator visits each block once and merges what arrives there, so a later `if` does not know which way an earlier one went, in a loop body as anywhere else: `y = 0; if c > 0 { y = 1; }; if c > 0 { s = s + 10 / y; };` is refused (the second test runs on the merge, where `y` is 0 or 1), and `if c > 0 { y = 1; s = s + 10 / y; };` validates. A return and the end of a loop body are checked once for each way into them.

In a loop, an `if` in the body does not have to restate the invariant or the variant in each branch (`examples/linear.tersus` searches by halving a range with an `if` that moves one end, and writes neither). The join derives nothing else: no congruence, no `forall` instance, no case split and no relation deeper than the definitions above, so a fact that needs those is lost there unless each branch states it in a form the join keeps (below).

This is sound but incomplete. A fact a branch establishes about values that existed before the `if` is dropped unless both branches establish it, so state it in both branches or after the `if` when you need it. A relation between two variables that each branch sets to constants is not kept: after `if c > 0 { x = 1; z = 2; } else { x = 3; z = 4; };` the join knows `1 <= x <= 3` and `2 <= z <= 4`, so `affirm x < z; if y > 5 { return 1; };` is refused even when each branch ends with `affirm x < z;` (directly before a `return`, the affirm is checked once for each branch and holds). An `affirm` at the end of each branch brings a fact back only where the join keeps that fact's form or compares one of its ends; it is not a general remedy. The output contract of the function is checked in the block of the `return`, once for each way into it, so `r = n; if c > 0 { r = r + 1; } else { r = r + 2; }; return r;` meets `affirm return > 0;` when `n > 0`.

#### Early return

A `return` inside an `if` body ends the function there, so a guard clause can handle a case and leave the rest of the function to the others:

```tersus
fn firstOr(lst: List<Int>, fallback: Int) -> Int {
    if size(lst) > 0 {
    } else {
        return fallback;
    };
    // Only reached when size(lst) > 0
    define s = size(lst);
    rewrite eqToGtZero s;
    return first(lst);
};
```

A branch that returned does not reach the statements after the `if`, so they are validated only under the paths that fall through. In the example above, `first(lst)` is checked assuming `size(lst) > 0`, since the else-branch returned, and the guard `if size(lst) > 0 { return fallback; };` would be rejected because the code after it only knows `size(lst) <= 0`.

Each `return` checks the function's output contract on its own path (for example `affirm return > 0;`, and what a `rewrite` in it needs, such as the input contract of a rule), so every path that returns has to entail it. What the function promises its callers is what the paths that return all establish about the returned value and the parameters. If some path reaches the end without returning, there is no return value: a program may do that, and a function that does so is rejected with `Return value not found`.

A `return` inside a `while` body works the same way, see Returning from a loop below.

### While

`while` repeats a block for as long as its condition is true.

```tersus
i = 0;
n = 0;
while i < 3 shrinks 3 - i {
    i = i + 1;
    n = n + 2;
};
return n;
```

The condition must evaluate to a boolean (it can be made with `&&`, `||` and `!`; see Connectives), the body is a block with the same scoping as an `if` branch, and the statement ends with `;`. A loop has to say why it ends, here with `shrinks 3 - i`, see Termination below; evaluation ignores that, and a loop whose condition never becomes false runs forever. A `return` inside the body ends the function or program. `break;` exits the
innermost loop and runs the code after it. `continue;` skips the rest of the
innermost loop's body and tests the `while` condition again. Both statements
must be inside a loop body in the same function or closure. Neither can jump
out of a block used as a value, a `while` guard, or an open `local(...)` invariant block.
A loop inside a block used as a value can still use `break` and `continue` in its own body.

#### `while let`

`while let pattern = expr [{ inv }] [shrinks measure | ~] { body };` follows the same verified loop rules as `while`, reusing the structural pattern grammar (`_`, bindings, tuples, nested constructors, field shorthand, trailing `..`). The subject `expr` is evaluated once on first entry and once per backedge, including the final mismatch; only a match binds the pattern variables and enters `body`. The loop invariant and `shrinks` measure are checked at the cutpoint **before** `expr` in the outer scope; pattern names exist only inside `body` (invisible in `expr`, invariants, measures, and after the loop). Owned per-attempt temporaries are dropped on mismatch before exiting and in LIFO order after body bindings on each backedge without dropping existing named or borrowed sources. An irrefutable pattern does not remove the termination obligation (`shrinks` or `~`). In `async fn`, a suspending `while let` initializer runs pre-`await` effects once per attempt across `Pending` resumptions and performs final mismatch cleanup; owned `Drop` locals and temporaries live across `await` (including straight-line code, branches, `let ... else`, `while`, `for`, and `while let` loops) are preserved in the coroutine `$State` (wrapped in `Option<T>` when conditionally initialized or moved) and dropped once in LIFO order on normal scope exit, overwrite, early `return`, or future cancellation (active inner future first, then outer locals), while live local borrows, linear values (including `Block<T>`), and partially moved multi-`Drop` aggregates across `await` are rejected explicitly.

#### Loop invariants

The validator does not unroll loops. A loop can carry an invariant, written with the same `[{ ... }]` contract syntax as functions, between the condition and the body:

```tersus
while i < 3 [{ affirm i <= 3; }] shrinks 3 - i {
    rewrite stepWithinBound i;
    i = i + 1;
};
```

The invariant is optional; without one the loop still validates but proves nothing about the variables it changes. Validation works like this:

1. The invariant must hold before the first evaluation of the condition.
2. At the loop header, variables that the body or the condition can change are treated as unknown. The validator assumes the invariant there; facts about unchanged variables are carried over.
3. The validator follows the effects of evaluating the condition into the body. Every path back to the header, including `continue`, must re-establish the invariant and shrink the variant. The invariant's `rewrite` statements run when it is being checked, and are skipped when it is assumed, exactly as for function contracts.
4. The guard-false exit uses the facts after evaluating the condition. A
   `break` is a separate exit: it uses the facts at the `break` and need not
   establish the invariant or shrink the variant. After the loop, only facts
   that follow on every reachable exit are available. For example, `while i < 3`
   gives `i >= 3` on normal exit, but not if the body can `break` with `i < 3`.

The invariant describes the state at the header; the termination clause that follows it shows that the loop ends. The validator reasons about integer comparisons itself (see Arithmetic below), so a counting loop needs no helper rules:

```tersus
i = 0;
while i < 3 [{ affirm i <= 3; }] shrinks 3 - i {
    i = i + 1;
};
affirm i >= 3;
```

`i = 0` gives the invariant on entry, `i < 3` gives `i + 1 <= 3` at the end of the body, and the negated condition gives `i >= 3` afterwards.

An invariant can use `forall` to describe a list that is built or updated element by element. The validator proves it for the new element and, with the frame facts of `push` and `set`, for the old ones:

```tersus
fn doubled(a: List<Int>) -> List<Int> [{ }] [{ affirm forall j in 0..size(a): get(return, j) = (get(a, j) + get(a, j)); }] {
    n = size(a);
    i = 0;
    out = [];
    while i < n [{
        affirm i >= 0; affirm i <= n; affirm size(out) = i;
        affirm forall j in 0..i: get(out, j) = (get(a, j) + get(a, j));
    }] shrinks n - i {
        out = push(out, get(a, i) + get(a, i));
        i = i + 1;
    };
    return out;
};
```

See `examples/parallel_sum.tersus`, `examples/build_list.tersus` and `examples/update_list.tersus`.

`while` is a reserved word; `whiley` is still an ordinary name.

#### Inferred invariants

The invariants of a loop are completed by the validator. For each variable the body assigns, it starts from what is known when the loop is entered:

- a variable that is a number there is at least and at most that number, the size of a list likewise (a list that is not a literal can still have a size the facts know, such as `push(push([], a), b)`, which has size 2), and two of these differ by what they differed by on entry;
- a term that starts at a variable the loop does not assign, next to a term that starts at a number, differ by that variable: `i = size(out) + lo` for a loop that starts at `lo` and pushes once per iteration (`slice` in `examples/packet_parser.tersus`);
- a variable (or the size of a list) that is not known to be a number is compared with the variables the loop reads but does not assign, with a variable an assignment copied into it or from it (`i = n`, `s = k`) when both still hold that value on entry, and, for a list, with the size it had on entry (a loop that `set`s its elements keeps it); the comparison (`=`, `<=` or `>=`) is a candidate if the facts already imply it: `i <= n` when `i` starts at `0` and `n` is `size(a)`, or `size(out) = size(a)` when `out` starts as a copy of `a`.

What "the facts already imply" means here is what the facts near those variables imply: the candidates are made and tried on entry against the facts a walk from the variables' values reaches at the largest budget of a check (see the Interpreter flow in README.md), so a variable with many facts (more than that budget) is kept but its facts are not looked at, as for any check. A relation that needs such a fact, or a variable the loop neither reads, assigns nor was copied from, is written as an invariant of the program's own. The work of finding the candidates does not grow with the rest of the function.

It keeps a candidate only if the body establishes it again, assuming the ones that are left. For a body without a `return` this is repeated until none is dropped (at most four rounds); for a body with one, a candidate that is not preserved is found from the error and dropped, one at a time (at most twelve). What is kept is an invariant like one the program wrote: it holds on entry, is preserved, and holds after the loop together with the negated condition. Eight terms (the numbers and the sizes of lists), twelve variables to compare with and thirty-two candidates at most are tried.

The elements of a list are never candidates. A loop whose result depends on an element it leaves alone states that element as an invariant of its own, together with the bound the read needs, since a `get` written in an invariant is a term and not a checked read: it brings no bound of its own, and the three routes that carry such a fact across a `push` — the push carrying the fact forward, a read of the pushed list traced back to it, and a goal about such a read split at the push — keep it only where the facts prove its index is in the list pushed to. `for i in 0..size(payload) [{ affirm size(out) = i + 2; affirm get(out, 1) = size(payload); }]` for the buffer whose length field is at index 1 (`encode` in `examples/packet_parser.tersus`).

```tersus
out = [];
i = 0;
while i < 3 [{ affirm i <= 3; }] shrinks 3 - i {
    out = push(out, i);
    i = i + 1;
};
affirm size(out) = 3;       // size(out) = i was inferred: both start at 0 and grow by one
```

This is what makes `size(return) = size(a)` follow from a loop that pushes once per element, with no `affirm size(out) = i`, and `size(out) = size(a)` follow from a loop that `set`s the elements of a copy (`examples/update_list.tersus`). A sum of two variables that stays equal to another variable (`s + i = n`, or `s + i = n + 5` when `s` starts at `5`) is inferred too; a relation that is not a constant distance, a plain comparison or such a sum still has to be written, such as a list that grows by the size of another list per iteration. If a loop is refused because one of its inferred invariants is not preserved, the error is about the invariant the program wrote instead.

#### Returning from a loop

A body that contains `return` is validated as paths, in the same way as an `if` with a `return`:

```tersus
fn firstOver(n: Int) -> Int [{ }] [{ affirm return <= 3; }] {
    i = 0;
    rewrite zeroWithinBound i;
    while i < 3 [{ affirm i <= 3; }] shrinks 3 - i {
        if (i + i) > n {
            return i;
        };
        rewrite stepWithinBound i;
        i = i + 1;
    };
    return i;
};
```

- The invariant must hold on entry, as before.
- Both falling through the body and `continue` must re-establish the invariant. Neither `return` nor `break` excuses paths that keep looping.
- A path that returns assumes the invariant, the loop condition and whatever its own `if` conditions say. It checks the output contract on its own path, so the contract holds only if every returning path entails it. Above, `return <= 3` holds for the `return i` in the body (from the invariant) and for the one after the loop.
- The code after the loop is validated from the joined state of the guard-false exit and all reachable `break`s. Returning paths do not contribute to that state.
- As for an `if`, a function where some path (including leaving the loop) does not return has no return value and is rejected with `Return value not found`.
- The variant of a loop with a `shrinks` clause must also be smaller on every path that keeps looping.

### For

`for i in lo..hi { ... }` counts `i` from `lo` up to, but not including, `hi`:

```tersus
fn total(a: List<Int>) -> Int {
    s = 0;
    for i in 0..size(a) {
        s = s + get(a, i);
    };
    return s;
};
```

It is a `while` loop and is validated as one: `lo` and `hi` are evaluated once, before the loop, and kept; `i` is set to `lo`; the loop runs while `i < hi` and adds `1` to `i` after the body; its invariant has `i >= lo` and `i <= hi`; and it shrinks `hi - i`, so no invariant or termination clause is needed. Inside the body `i < hi` holds, so `get(a, i)` above is in range, and on normal exit `i = hi` (the variable stays in scope). Written out, with names the program cannot use for `lo` and `hi`:

```tersus
lo = 0; hi = size(a); i = lo;
while i < hi [{ affirm i >= lo; }] shrinks hi - i {
    s = s + get(a, i);
    i = i + 1;
};
```

An invariant of the program's own goes between the range and the body, `for i in 0..n [{ affirm ... }] { ... }`, and is added to those; the loop also gets the inferred invariants above. A `return` in the body leaves the function. `continue;` advances the index before the next test; `break;` exits without advancing it, so `i` keeps its value at the `break`. The same rules apply to loops over sequence elements and variadic packs. A body that assigns `i` or takes `&mut i`, including inside an expression, branch or nested loop, is refused when the program is read (`The body of a for loop cannot assign its loop variable i`). A body may use `let i` to introduce a local shadow; its initializer still sees the previous binding, and assignments or borrows of that shadow do not change the compiler's counter. The generated step runs outside the user body's local scope, so the outer `i` is always the counter the loop advances; `lo` and `hi` must be integers. A range with `hi < lo` runs the body no times when the program runs, but the validator wants `lo <= hi` to be known, as the bounds of `i` are an invariant that has to hold on entry and that is what gives `i = hi` on normal exit: `for i in 0..n` needs `affirm n >= 0` in the contract (`size(l)` is known to be at least 0), and is refused otherwise with `Loop invariant does not hold on entry`. `for` is a reserved word; `form` is still an ordinary name. See `examples/for_loops.tersus`.

#### Through the elements of a list

`for x in list { ... }` goes through the elements, and `for i, x in list { ... }` also has the index:

```tersus
fn total(a: List<Int>) -> Int {
    s = 0;
    for x in a {
        s = s + x;
    };
    return s;
};

for i, x in a {
    affirm x = get(a, i);
};
```

It is the range loop `for i in 0..size(list)`, with `x` bound to `get(list, i)` at the start of each iteration. The list is read once, before the loop, so a body that assigns the variable the list came from does not change what is looped over. `x` is local to the body: it is not defined after the loop, and a body may assign it, which changes only that iteration's copy. `i` is the loop variable of the range loop (it stays in scope, is `size(list)` afterwards, and cannot be assigned); without it, the index is a variable the program cannot write. An invariant goes between the list and the body and can mention `i`, but not `x`. Nested loops, a `return` in the body and lists of lists work as they do for a range.

### Finite iterators

`import std::iter { FiniteIterator, CountUp, countUp };` brings in an opt-in pull interface. `countUp(n)` requires `n >= 0` and returns a `CountUp` cursor (with read-only `pos()` and `end()` accessors) that yields the integers from zero up to but not including `n`. On any `it: I` implementing `FiniteIterator`, `it.next()` advances the cursor and returns `Option<I::Item>`; the caller owns a yielded item and can keep it across later pulls. The trait does not require `Clone` or indexed access. Ordinary `for` loops are unchanged.

`FiniteIterator::remainingBound(it)` is a ghost upper bound on how many more items the cursor can yield, not a runtime length. It is nonnegative, strictly decreases on `Some`, and is zero after `None`. A positive bound need not imply another item: a filter might reject every remaining input. Consecutive pulls from the exhausted state can only return `None`. Progress describes calls that return; the usual termination check also rejects a `~` implementation called from a function that must end.

[The generic consumer](examples/finite_iterator.tersus) loops with `while true shrinks FiniteIterator::remainingBound(it)` and matches `it.next()` directly in either arm order: the `None` arm returns, and the `Some` arm uses `next()`'s strict-decrease postcondition to discharge the loop's `shrinks` obligation automatically.

`FiniteIterator` also provides lazy adapters (`map`, `filter`, `filterMap`, `take`, `skip`, `enumerate`, `zip`, `chain`) and terminal consumers (`fold`, `forEach`, `find`, `any`, `all`, `nth`, `last`, `count`, `collectList`) as default methods directly on the trait, so pipelines chain without colliding with `std::prelude`'s eager `map`/`filter`/`fold`/`any`/`all`/`find` free functions. Callable bounds use `Fn(&mut self, ...)` (accepting non-capturing lambdas and capturing closures while still rejecting `~` closures from terminating callers). `find`, `any`, `all`, and `nth` take `&mut self` (`writes(self)`) and carry progress postconditions so short-circuiting leaves the remaining iterator usable inside terminating loops.

Importing `std::iter` also adds `List::intoIter(self) -> ListIntoIter<T, a>` (the type is declared in `std::slice`; import it from there to name it), an O(1)-construction, O(1)-per-step forward owning cursor generic over any allocator `a: Alloc` (with read-only `pos()`, `len()`, `remaining()`, and zero-copy `asSlice()` accessors). Its `Block` invariant tracks `[0, pos)` as moved out, `[pos, len)` as live, and `[len, cap)` as uninitialized, so `Drop` drops each unconsumed element and frees the backing buffer exactly once on normal exhaustion or any early exit, with no `T: Clone` requirement or element shifting (for reference-free `NoRef` element types, matching `List::push`/`pop`/`set`'s `mem::replace` rule).

### Termination

Statements that are not loops or calls end by themselves. A loop and a function that calls itself have to say why they end, or say that they may not. The validator checks what they say, or reports the code that is not guaranteed to terminate.

**`shrinks e`** names what gets smaller, here called the variant. Which kind of shrinking it means depends on the type of `e`, which the type checker resolves before validation:

- An `Int` counts down to a bound. For a loop, `e` must be at least `0` where an iteration starts (assuming the invariant and the condition), and smaller where the iteration ends, on every path that reaches the end of the body. A path that returns does not need to. For a function, `e` is evaluated in the parameters. It must be at least `0` for any arguments that meet the input contract, and at every call the function makes to itself the variant of the arguments must be smaller than the variant of the call it is in (the arguments of the function when it started, even if the body has assigned its parameters since).
- A struct or enum value must be a part of the one before it: a field, a field of a field, or an element of a list it holds, which a `match` binding, `(t as Tree::Branch).left` or `get((t as Rose::Node).kids, i)` is. Such values are finite, so this ends, and there is no bound to prove.
- Any other type is an error: `shrinks needs an Int, an enum or a struct`.

`i` can be counted up or down: `shrinks n - i` needs `i <= n` to be known where the iteration starts, and the condition `i < n` supplies it. The validator compares a difference such as `n - i` by its two sides, so `n - i >= 0` is `n >= i`, `n - (i + 1) < n - i` holds because `i + 1 > i`, and when both sides move (`k - i` with `i = i + 1; k = k - 1`, which shrinks by 2) or the variant is a sum (`shrinks i + j`) linear arithmetic decides it.

```tersus
fn sumTo(n: Int) -> Int [{ affirm n >= 0; }] shrinks n {
    if n < 1 { return 0; } else { return n + sumTo(n - 1); };
};

fn countDown(n: Int) -> Int [{ affirm n >= 0; }] [{ affirm return >= 0; }] {
    i = n;
    steps = 0;
    while i > 0 [{ affirm i >= 0; affirm steps >= 0; }] shrinks i {
        i = i - 1;
        steps = steps + 1;
    };
    return steps;
};

fn leaves(t: Box<Tree>) -> Int shrinks t {
    return match t {
        Tree::Leaf => 1,
        Tree::Branch { left: l, value: v, right: r } => leaves(l) + leaves(r),
    };
};
```

**`~`** says that no guarantee is given. A loop or function that has it validates as before, apart from that, so its invariant and contracts are still checked (partial correctness). A function that contains a loop declared `~`, or that calls a function declared `~`, is not guaranteed to terminate either, and has to say so with `~` itself, or it is rejected with `Not guaranteed to terminate`. The program outside of functions may contain such code.

```tersus
fn settle(n: Int) -> Int ~ {
    while n != 1 ~ {
        if n > 1 { n = n - 1; } else { n = n + 1; };
    };
    return n;
};

fn settleTwice(n: Int) -> Int ~ {
    return settle(n) + settle(n + 1);
};
```

The clause is written after the invariant of a loop, and after the contracts of a function, before the body. Leaving it out is an error for a loop (`Loop must say how it ends`) and for a function that calls itself (`Not guaranteed to terminate: it calls itself`); a function that has no loop of its own and does not call itself needs nothing, and a call to it ends. Only code that can be reached counts: where the facts are contradictory, as in `if n > 0 { if n < 0 { return settle(n); }; }`, a call to a function that may not end is not an error. The variant (and so `Recursive call does not shrink the variant`) is checked for a function that calls itself, and for each function of a set of functions that call each other in a cycle, which can only be functions defined at the top level, by their names or through other names for them. In a cycle, every call of one of them by another has to shrink the callee's variant against the caller's, all of them have to say what shrinks in the same way (each an integer counting down, or each a value losing a part), or be declared `~` together (`Mutually recursive functions must say what shrinks, or be declared ~`). A function defined inside another can call the one around it only if both are declared `~`. A contract of a function of a cycle cannot call a function of the cycle in a proof, as a contract cannot call its own function.

`shrinks` only means something in these places and is otherwise an ordinary name. See `examples/termination.tersus`, and `examples/rejected/` for `loop_without_termination`, `loop_variant_not_shrinking`, `loop_variant_unbounded`, `recursion_without_variant`, `recursion_variant_not_shrinking`, `recursion_shrinks_not_a_part`, `diverging_call` and `diverging_loop`.

#### Where this is going

`shrinks e` is meant to be sugar. The intended general form is a termination proof that the program writes out in the validation language, in the style of proof rules and loop invariants: a block of `affirm`s about the state at the start of an iteration or call and the state at its end, which together show that the code cannot go on for ever. `shrinks` would then expand to the block for its type (a bound and a strict decrease for an `Int`, a part-of relation for a struct or enum), and programs whose argument is not a single shrinking value (a lexicographic pair, a list that loses an element, mutually recursive functions) could write their own. That needs obligations that relate two states, which nothing in the language does yet, so it is not implemented. A syntax for code that is known never to terminate may be added later.

### Functions

Functions are defined with `fn` and assigned to the given name. Each parameter and the return value has a type: `fn name(param: Type, ...) -> Type { ... }`.

```tersus
fn add1(i: Int) -> Int {
    return i + 1;
};

x = add1(4);
```

Function arguments are comma-separated. Function bodies are ordinary statement blocks.

A function defined at the top level can be called by the functions defined after it, by name. A call is checked against the callee's contract, as it is in the main program, so a caller must establish the callee's input contract and can use its output contract.

```tersus
fn positive(n: Int) -> Int [{ affirm n > 0; }] [{ affirm return > 0; }] { return n; };
fn inc(n: Int) -> Int [{ }] [{ affirm return = n + 1; }] { return n + 1; };
fn bump(n: Int) -> Int [{ affirm n >= 5; }] [{ affirm return > 5; }] { return positive(inc(n)); };
```

A function sees every function defined at the top of the program, before it or after it, and itself, so functions can call each other in a cycle (mutual recursion, see `examples/mutual_recursion.tersus`). Calling a function defined nowhere is a validation error (`Undefined variable`). A function defined inside another function's body is still local and ordered: it sees the functions defined before it there, and the one around it only as below.

A function can call itself. Its body is validated assuming its own output contract, and the contract is then checked against the body, so every recursive call must meet the input contract and the base cases must establish the output contract. Functions that call each other are validated the same way, each body against the contracts of the others. A recursive function also has to say why it ends: `shrinks` followed by an expression that gets smaller at each call, or `~`, see Termination. A function declared `~` is only partially correct: `fn spin(n: Int) -> Int [{ }] [{ affirm return = 0; }] ~ { return spin(n); }` validates.

```tersus
fn upTo(i: Int, n: Int) -> Int [{ affirm i <= n; }] [{ affirm return = n; }] shrinks n - i {
    if i < n { return upTo(i + 1, n); } else { return n; };
};
```
 A function name can be defined only once. A function defined inside another function's body is local to that body: functions defined after it there cannot call it. Only the order of the local definitions is enforced, by the type checker and the validator. An argument or local variable with the same name hides the function. See `examples/helper_functions.tersus` and `examples/recursion.tersus`.

A function body runs with its argument bindings and is expected to set a return value. If a function completes without `return`, the run fails (`Function did not return a value`), and the validator rejects a function that can do so.

### Argument Passing

Arguments are passed by value. Each argument expression is evaluated before the call and bound to the matching parameter in a fresh scope. A value that is not `Copy` (a list, a `Box`, a struct or an enum that does not say it is `Copy`) is *moved* into the parameter: the caller's variable holds nothing afterwards, and using it again is an error (see Moves, Clone And Copy). Nothing the function does to a parameter, including reassigning it, is visible to the caller.

```tersus
fn reset(xs: List<Int>) -> Int {
    xs = [];
    return size(xs);
};

xs = [1, 2, 3];
n = reset(clone(xs));      // the function is given a copy; without clone(xs), xs would be moved and could not be used below
return size(xs) - n; // 3, because the caller's xs is unchanged
```

A function body's scope has no parent scope, so assignments inside it never reach caller variables, unlike assignments in nested blocks. The number of arguments must match the number of parameters exactly, for both user-defined functions and builtins. A mismatch fails evaluation and validation.

#### Lent parameters

A parameter written `&T` is *lent*: the function only reads it, so a call neither moves nor copies it and the caller keeps it.

```tersus
fn total(a: &List<Int>) -> Int {
    sum = 0;
    i = 0;
    while i < size(a) [{ affirm i >= 0; affirm i <= size(a); }] shrinks size(a) - i {
        sum = sum + get(a, i);
        i = i + 1;
    };
    return sum;
};

xs = [1, 2, 3];
return total(xs) + total(xs) + size(xs);   // 6 + 6 + 3: xs is lent each time, and is still xs
```

- **The call does not say it.** `total(xs)` lends `xs` because the function says so; the arguments are checked against `T` (`argument 1 of f: expected List<Int>, got Int`).
- **In the function the parameter is a `T`** that it cannot assign (`a = push(a, 1)` is an error: assign a copy to another variable). Everything that reads it works as usual, and the validator treats it as the value it is, so contracts and proofs are unchanged.
- **What the function needs for itself it copies, and says so.** Returning the parameter, giving it to a parameter that is not lent, or using it where a value is taken (`push(a, 9)`) is an error (`a is lent (&T) to this function and can only be read: write clone(a)`): `push(clone(a), 9)` is a copy of its own, and the caller's value is as it was. A lent parameter given on to another lent one costs nothing.
- **What it saves.** An argument for a parameter that is not lent is moved into the function, so the caller needs a `clone` of it to use it again, and a value held inline is copied into the function (an array of 1000 words, a struct). A lent one is neither: natively the function reads the caller's words where they are.
- **A call cannot move what it lends.** A lent value is read until the call returns, so another argument of the same call cannot take it, a value that holds it, or a part of it, whether the call lends it by its signature or by a reference written `&`: `f(s, s.xs)`, `f(s, &s.xs)`, `f(s, &s)` and `f(&s, s.xs)` are errors (`s.xs is lent to this call, and s, which holds it, is moved by it too: write clone(s) where it is moved`). Move a different part (`f(s.xs, &s.n)`), give the call a clone (`f(clone(s), &s.xs)`), or end the borrow before the call (`f(s, size(s.xs))`). Nor can it lend for updating what it lends to be read, since the update would change what the call reads: `f(&mut s.xs, s.xs)`, `f(&mut s, s.xs)` and `f(&mut s.xs, s)` are errors (`s.xs is lent to this call and lent to it for updating too: write clone(s.xs) for the one that is read`). A Copy part of a value is read into a value of its own where the call is made, so `f(&mut s.n, s.n)` reads the value `s.n` had before the call; a whole variable is lent like any other (`f(&mut n, n)` is an error). Two elements of a list at known, different indexes are different places: `f(&mut get(xs, 0), get(xs, 1))` is accepted.
- **A function that lends is a different type** from one that does not (`fn(&List<Int>) -> Int` and `fn(List<Int>) -> Int`), since a call is made differently.

See `examples/borrowing.tersus`.

During validation, arguments are symbolic values. Proofs the caller has established about an argument are visible to the callee's input contract, which is how a call such as `spread(x)` can rely on `size(x) > 0` proven at the call site.

#### References

A *reference* is a local or a parameter that stands for a place (a variable, a field of one, an element of one, or through another reference) instead of holding a value of its own. `&T` is a reference that only reads the place; `&mut T` is one that may also update it. A reference is made with `&place` or `&mut place`, and the value at the place is read with `*r`. A reference may be a field of a struct or a variant of an enum, an element of a list, array or `Box`, and — under a `from` bound — a result; what keeps it sound is that the place it is to is frozen while it is live, wherever it is held.

```tersus
xs = [1, 2, 3];
r = &xs;              // reads xs where it is
a = size(*r);         // the last use of r
xs = push(xs, 4);     // xs is the program's again
```

- **A borrow ends at the last use of the reference**, including uses through what is borrowed from it (`&*r` is a *reborrow*). While a reborrow is live, the reference it is made from waits: assigning, reading or lending through that reference before the reborrow's last use is an error (`q = &mut x; p = &mut *q; *q = 2; *p = 1;`: `x is borrowed by p, so it cannot be changed through another reference while that borrow is live`), and what is done through the reborrow does not count against it. The same holds for an update parameter, a reference read out of a value and one a call returned (`fn g(n: &mut Int) -> Int { p = &mut *n; *n = 2; *p = 1; return 0; }`: `n is borrowed by p, so it cannot be changed through another reference while that borrow is live`). A write through a reference is a use of that reference, whatever it was made from: one that has been moved cannot be written through (`q = &mut x; p = q; *q = 1;`: `q was moved at … and cannot be used again`). `&mut *w.r` reborrows what the reference held in `w.r` is to, not the field. An incoming update parameter can be forwarded as `g(&mut *r)` or `g(r)`; the checker inserts a reborrow for `g(r)` rather than transferring the incoming permission. Giving a reference parameter to a read parameter, bare or as `&*r`, is accepted unless another argument borrows an overlapping place for updating. While a borrow is live, what it is to cannot be moved, assigned, or borrowed incompatibly: read borrows may coexist; borrowing for updating, or moving or assigning the place, waits until every live borrow of it has ended. While it is borrowed for updating, by an update reference or by a value that holds one (a struct, a list, a `Box`), it is not read or borrowed at all except through that borrow (`q = &mut x; y = x; *q = 1;`: `x is borrowed by q, so it cannot be read while that borrow is live`; `w = W { r: &mut x }; s = &x;`: `x is borrowed by w, so it cannot be borrowed while that borrow is live`). Arguments stay borrowed throughout the call, and a borrow used to make a value stays live while that value is made, so `f(s, &s.xs)` and `W { s: s, r: &s.xs }` are refused (Lent parameters). A reborrow given to a call ends when the call returns, so the reference it is made from may be used again after it (`n = g(&mut *q); *q = 2;`), unless the call's result is from that reborrow (a returned reference, or a returned value that holds one, keeps it until the result's last use) or the call may have stored it through another argument. A function stores no reference into its caller's storage: storing a value that can hold a reference through an update parameter, through `self`, or through a reference a parameter holds (in a field, an element of a list, a Box or the payload of an enum, whether the parameter is given by value, lent, or moved into a value of the function's own) is refused, whatever the reference is to (`fn put(h: &mut H, r: &mut Int) -> Int { *h = H { r: &mut *r }; return 0; }`: `a reference cannot be stored through h, which is the caller's: return the value that holds it instead`); writing a number through one is not (`*w.r = 5`). To fill a holder with new references, build it and return it. A call of any function whose body the checker sees at the call's types (an imported function's body is checked in its own module) stores nothing, so the caller's holders hold what they held. A call of a generic function, whatever types it is given (a copy of one with bounds or a pack only when a type argument may hold a reference), a call through a trait bound in a generic body and a call of a function value may store anything an argument lends or holds into any holder an argument reaches through update references (the value an update argument is to, and what the update references held by an argument given by value or for updating are to): a holder of the caller's is refused, even when the call is given nothing new, since it may move about the references the holder has (`fn wrap(c: &mut Two<&Int>) -> Int { return sw(&mut *c); }`: `this call may store a reference to what a parameter's references are to through c, which is the caller's`); the prelude's own `Sequence` and `Growable` functions called through a bound (`size`, `get`, `getRef`, `set`, `push`) take no update parameter and store nothing; a holder of the function's own borrows, while it is live, what every argument lends or holds (`k = putg(&mut h, &mut x); v = x; p = h.v;`: `x is borrowed by h, so it cannot be read while that borrow is live`). A value of a type the checker has no declaration for may hold a reference; a function value holds none, since none captures anything (a closure that captures is a struct of its captures), and nor does a value of a type parameter in its own generic body, which has no reference to that body's places: a call of the generic function asks again, at the argument's types. Two borrows of two fields of one struct are of different places, so both may update. So are borrows of two different elements of one list when both indices are known (`&get(xs, 0)` and `&mut get(xs, 1)` may be live together); an index that is not known counts as any element.
- **A read reference is Copy**, including a reference to a List, Box or other owning value. Copying the reference word keeps its pointee targets and extends their borrow through the last use of the copies; it does not copy or move the pointee. An update reference is not Copy.
- **Reading through a reference is a view** of the place (as a field read is): it is not a move, and taking the value for itself (returning `*r`, giving it where a value is taken) is an error for a value that is not Copy: write `clone(*r)`, or replace it through an update reference.
- **Dot calls borrow their receiver as the signature declares.** For `self: &Self`, `x.size()` lends `x` for reading. For `self: &mut Self`, `x.bump(n)` borrows `x` for updating, as in `Counter::bump(&mut x, n)`. The receiver must be a writable place (a variable, a field, an element such as `get(xs, i)`, or a place through an update reference such as `(*r).bump(n)`). A temporary or a place reached through `&T` cannot be borrowed for updating. The borrow starts before the other arguments are evaluated, so `x.bump(x.value + 1)` is rejected; compute the argument before the call. Free and qualified calls still require `&mut` for owned places, and the other arguments of a dot call follow the same rule.

#### Updating through a reference

A parameter written `&mut T` is lent *for updating*. An owned place is lent with `&mut` in a free or qualified call (`increment(&mut count)`), or implicitly as a dot receiver (`counter.bump(n)`). When the call returns, the caller has the new value. An incoming update parameter can also be forwarded bare (`increment(n)`); the checker inserts a reborrow without transferring the incoming permission. In the function, the parameter itself cannot be reassigned; write through it with `*n = *n + 1;`, `(*p).x = 5;`, or direct field/tuple mutation `p.x = 5;` / `self.count = self.count + 1;` (subject to the same `writes(...)` and `old(...)` rules), and read it as `*n` or `p.x`.

```tersus
fn increment(n: &mut Int) -> Int writes(n)
    [{ affirm *n < 100; }]
    [{ affirm *n = old(*n) + 1; affirm return = *n; }]
{
    *n = *n + 1;
    return *n;
};
```

- **`writes(...)`** after the return type says which places of the update parameters a function may change (`writes(n)`, `writes(p.x)`). Without it, every update parameter may be changed whole. An assignment through a reference anywhere else is an error that names the clause.
- **No reference can be stored through it.** A function may write values through an update parameter, but not a value that holds a reference (`*h = H { r: &mut *r }` is refused): build the holder and return it instead (Lent parameters, "A borrow ends at the last use of the reference").
- **`old(place)`** in a postcondition is the value the place had when the function was entered. It is the only way a promise relates the new value to the old one, and it may only name what an update parameter is to.
- **An update makes a new version.** Facts proved about a value are about a version of it: after `*r = v;` or a call through `&mut`, what was proved about the place before is about its old version, not a fact about the new one (an `affirm` of the old fact is refused), and facts about a different field of the same struct are kept. This holds through any chain of reborrows: after `q = &mut x; p = &mut *q; *p = 5;`, `x` and `*q` are 5. After a write through a reference read out of a struct, a list or a Box, nothing is known of any place a reference was lent into one; and whenever a place changes that a reference held in a struct, a list or a Box is to, nothing is known any more of what that value's references are to. In the interpreter the caller gets the new value when the call returns. Native code passes an update parameter by address, so an assignment through it writes the caller's place directly; there is no writeback step.

#### Returning a reference

A function may give back a reference to a place of one of its parameters: the result is written `-> &T from xs`, and the caller's reference is to the caller's place, frozen while it is live like any borrow.

```tersus
fn headOf(xs: &List<Int>) -> &Int from xs [{ affirm size(xs) > 0; }] [{ affirm *return = get(xs, 0); }] {
    return &get(xs, 0);
};

ys = [10, 20, 30];
r = headOf(ys);
return *r;   // 10; ys cannot be assigned or moved while r is live
```

- **`from` names the parameters the result may be from** (`from xs`, or `from (a, b)` when the body chooses between them). With exactly one reference parameter it may be left out; with several it is required. Every place the function returns has to be of one of them: returning a reference to a local is refused. With several candidates, all of them are frozen while the result is live, since which one it is is the callee's choice.
- **In a contract, `return` is what the reference is to** (`*return` is the same thing written as a place), so a promise about the result is a promise about the caller's place.
- A reference result is a local like any other reference: it can be read through, given on to a lent parameter, and returned by another function whose `from` it satisfies. An update reference (`&mut T`) can be returned too (`-> &mut T from xs`), and the caller may then assign through it. The origin of a result may come through a trait method (`Trait::getr(...)` uses the trait's own `from`). Indirect calls with reference results are not validated because `fn` types do not carry `from`. It cannot be returned by the program. Native code returns a reference as the address of the place, since a borrowed parameter is passed by address. `&b` for a Box borrows its owning handle; `&*b` borrows its payload. Sized non-array payload borrows work in native code, including a Box field or list element reached without an intermediate Box traversal. Native storage does not yet provide a borrowed whole-array view through a Box; cloning its unboxed sized array retains the owning whole-array materialization. For runtime-sized heap buffers, use `BoxSlice<T>` (`std::slice::BoxSlice`, in the prelude) instead of an unsized array.

#### Holding references in a struct

A field of a struct may be a read reference, so a value can hold the ends of what it looks at:

```tersus
struct Window { first: &Int, last: &Int };

fn ends(xs: &List<Int>) -> Window from xs [{ affirm size(xs) > 0; }] [{ }] {
    return Window { first: &get(xs, 0), last: &get(xs, size(xs) - 1) };
};

ys = [10, 20, 30];
w = ends(ys);
f = w.first;   // the reference the field holds
return *f;     // 10; ys is frozen while w, or a reference read out of it, is live
```

- **The holder freezes the places**, as a reference local does: while the struct is held (or a reference read out of it, or a borrow of it, is live), what its fields are to cannot be assigned or moved. A borrow of a field the holder owns (`&w.ys`, with `ys` a list) is a borrow of that field only, and freezes nothing the references are to. A field read gives the reference the field holds, with its own last use from there. An update reference read out of a value (a field, an element of a list, a Box) stands in for the value's own until that last use, so reading it out again or using `*w.r` before then is an error (`p = w.r; *w.r = 7; *p = 41;`: `x is borrowed by p, so another update reference to it cannot be read out of w.r while that borrow is live`).
- **Returning one is under the same `from`**: ordinary reference fields must come from the named parameters, and the caller's holder freezes those places. If the result contains reference-bearing permission slots, it also keeps the loans of other inputs that can lend or hold references.
- **Such a value goes anywhere a value goes**: it can be given to a function, put in a list, an array or a `Box`, and held in another struct, and the places its fields are to stay frozen while any of those is live. A field may be an update reference (`&mut T`), which the holder may then assign through (`*w.r = v;`), and a variant of an enum may hold a reference in the same way.
- **What is reached through a shared path is read-only.** An update reference reached through a shared reference or a parameter lent to be read (`&T`, a `&Self` receiver, an element of a `for` over such a value, a payload of a `match` on one, a Box it holds) cannot be written through, reborrowed for updating, lent to an update parameter, or given on (moved, put into a value, given to a call by value): `fn mutate(w: &W) -> Int { *w.r = 4; return 0; }` is an error (`... may be reached through a shared reference or a parameter lent to be read (&T), so nothing can be changed through it: it cannot be written through`). It can be read through, reborrowed to be read and lent on to be read. The rule follows the value wherever it may have come from: a holder that is a view of a lent value on one path, or on one turn of a loop, is read-only after the paths meet, and so is a part of it moved or matched there. To update through a held reference, lend the holder for updating (`fn mutate(w: &mut W)`, called as `mutate(&mut w)`) or give it by value; a closure that writes through a capture needs one it can update.
- **A holder can be stored in memory.** `Block<T>` carries the loans of its slots. `Addr::write` adds the stored value's loans; `Addr::take` gives them to the returned value and conservatively keeps them on the remaining permission, so the places they name stay frozen until that permission's last use: assign them after freeing it (`(r, b) = Addr::take(p, 0, b); d = Addr::free(p, b); x = 5;`). Operations such as split, join and resize preserve the permission's loans. Taking a value and freeing the block does not end the value's own loans. `Addr::get` carries the slot's loans but currently refuses a slot whose type may contain an update reference: use `Addr::take` instead. This restriction does not change how other shared holders work. An `extern fn` cannot receive a `Block` whose slots may hold references or return a value that may hold a reference.

Native validation supports holders with one stable mutable scalar reference leaf,
fixed variants, owned nesting and concrete finite List/Box member paths. A
by-value holder does not gain permission to mutate its own storage
or use `old` as though it were an update parameter. Calls give changed pointees
fresh logical values; precise postvalues come from verified output contracts.
Owner and dependent-holder invariants are checked on pointee writes. Unknown
aggregate/index mutation paths, unsupported multi-leaf layouts and unsized
references are refused.

## Moves, Clone And Copy

A value is moved to where it is wanted, and a copy is made only where the program writes `clone`. Int, Byte, Bool, functions and read references are *Copy*: they are copied wherever they are wanted, and a variable that holds one can be used again. Every other value is *moved* when it is given to a function, put in a struct, list or Box, assigned to another variable or returned, and the variable it came from holds nothing afterwards.

```tersus
xs = [1, 2, 3];
ys = xs;                 // xs is moved into ys
n = size(xs);            // error: xs was moved at line 2:1 and cannot be used again: write clone(xs) where it is moved to keep it

ys = clone(xs);          // a copy, which has the value of xs and shares nothing with it
```

- **`clone(x)` and `x.clone()`** call the type's impl of the trait `Clone` (in `lib/std/core/clone.tersus`, which the compiler imports for a program unless it declares a trait `Clone` of its own), and give a copy of `x` which has the value of `x` and shares nothing with it. A word (`Int`, `Byte`, `Bool`, a fixed-width integer), an address, a function and a reference are their own copy, with no impl to call. An array, a list and a `Box` are Clone when their elements are, by the impls in that library (a Box of an array of no size is cloned element by element). A struct or enum is Clone when it says so: `impl Clone for T { };` is written out as the impl that clones the fields, and asks every field to be Clone (`S does not implement Clone`, `impl Clone for T: the field s of T is S, which is not Clone` in the impl the parser writes); an impl with a body is checked against the trait's `affirm return = self;`. A linear type cannot be Clone; Drop follows the versioned rule above. `Clone::clone(x)` is the same call written by its trait.
- **`impl Copy for T { };`** makes a struct or enum Copy: it is copied wherever it is wanted, as a number is. It has to be `Clone` too, and every field has to be Copy, so a list never is. An array of Copy elements is Copy without saying so. For a struct with parameters, `impl<T> Copy for Pair<T> { };` is Copy for the types that are (`Pair<Int>` is, `Pair<List<Int>>` is not).

  ```tersus
  struct Point { x: Int, y: Int };
  impl Clone for Point { };
  impl Copy for Point { };        // a Point is used wherever it is wanted, as an Int is
  ```
- **A use of a moved value is an error**, along any path to it: after an `if` that moves it in one branch, and in the next iteration of a loop that moves it (`x was moved at line 5:9 and cannot be used again`). Assigning the variable gives it a value again, so `xs = push(xs, 1);` moves `xs` into `push` and gives the result back. A field can be moved out of a struct while the others are kept (`a = p.name;`), and the struct as a whole cannot be used after that.
- **A part of a value that is read is not a move.** `get(rows, i)`, `first`, `last`, a field, the contents of a `Box`, and the value a `match` or `for` is over are *views* of the value they come from: `size(get(rows, i))`, `row = get(rows, i)` followed by reads of `row`, and `for x in xs { total = total + size(x); }` move and copy nothing. Taking a view for itself is the move that is an error: `get(rows, i)` cannot be moved out of `rows`, which still holds it (`cannot move row (rows[..]) out of a list, which still holds it: write clone(row)`), and a field of a value that is lent cannot be moved out of it (`p.name is lent (&T)`). Write `clone(get(rows, i))`, `clone(p.name)`. These calls lend the original place to `Clone`, without first cloning the element, field, or collection into a temporary. Each element or field's custom `Clone` runs once on that path, including in a derived impl. Index expressions are evaluated from left to right before borrowing the selected element (so an index expression that mutates the collection selects from the post-mutation collection, without taking a hidden pre-index snapshot clone). A terminal Box-valued field can be lent as a Box. For a non-array payload with a lent Clone implementation, `clone(Box::unbox(place))` lends the pointee of a stable Box place through the existing `&*place` borrow, without consuming the source Box or cloning it first; recursive derived Clone and the library's Box Clone therefore visit each recursive child once. Sized boxed arrays retain whole-array materialization: native storage represents their elements as a List, not a Box slot containing an inline array. Their terminal Box handles can still be lent as handles. Other Box-traversing clone expressions retain the ordinary materialization path; optimizing those is outside this change. A named intermediate (`tmp = get(rows, i); copy = clone(tmp);`) retains the usual view materialization rules, and two explicit `clone` calls still make two clones. Incidental native copies are not additional logical `clone` operations: removing their extra custom-Clone callbacks from a directly cloned place corrects native behavior to match the documented view behavior and the interpreter. A variant field still requires proof of its variant. A user function named `get` remains a function call, not an indexed place; its result is evaluated before cloning. `clone(r)` copies a reference, while `clone(*r)` clones the value it refers to.
- **A struct update from a value that is still wanted** says `..clone(base)`: `P { n: p.n + 1, ..clone(p) }` clones the fields that are not given, one by one, and not the whole of `p`. It needs those fields to be Clone, not `P`. A base that is not a clone moves the fields that are not given.
- **`array(n, x)`** requires `x`'s type to be `Copy` (making `n` bitwise copies of `x`). **`Array::filled(n, x)`** (inline `Array<T, n>`) and **`BoxSlice::filled(n, x)`** (heap `BoxSlice<T>`) are standard-library constructors for any `T: Clone`, calling `x.clone()` `n` times and moving `x` in.
- **Type parameters.** `clone(x)` of a value of a type made of a type parameter needs the parameter bounded by `Clone` (or `Copy`, since a Copy type is Clone), in any function: one without bounds clones no value of a type parameter (`twice clones a T, and its bounds do not say T: Clone`, see Type parameters). `array(n, x)` of a type parameter requires `T: Copy`, while `Array::filled(n, x)` and `BoxSlice::filled(n, x)` require `T: Clone`. With the bound, `fn twice<T: Clone>(x: T) -> List<T>` is made for each type it is called with, as any function with a bound is (see Bounded types), so its `clone` is the type's own `Clone`, and a call with a type that is not Clone is refused (`twice needs T to implement Clone, and S does not`). The storage helpers in `lib/std/core/storage.tersus` declare explicit `T: Clone` bounds on element-cloning operations (`listGet`, `listFirst`, `listLast`, `listFilled`, `listCopyRange`), and runtime copies dispatch through checked `Clone::clone` impls (or bitwise `copyWords` for `Copy` types).
- **Views require undisturbed owners.** A view of any non-`Copy` value (`get(xs, i)`, a field, a cast, `Box::unbox`, a `for` loop source, or a `match` scrutinee) is made in place with no implicit copy: while the view is live, the owner may be read and borrowed for reading, but not reassigned, moved, lent for updating (`&mut`), or mutated through a reference (`for x in xs { xs.push(...); }` is refused; write `for x in clone(xs)` to iterate over an explicit snapshot). Similarly, a non-`Copy` local cannot mix owned values and views (or view two unrelated owners); give the view a name of its own or write `clone(...)`.

The check runs on the program after it is checked and lowered and before it is validated, and reports every use of a moved value it finds with the function and the line (`Lowering failed: Move error: in total, line 9:5: ...`). `lib/std/core/storage.tersus` is checked and validated through the same pipeline as every other module.

## Validation Statements

For a runtime check, use [`std::testing`](TESTING.md). `expect(x > 0);`
checks the current value when the program runs. It gives the validator no
proof of `x > 0`, so it cannot replace an `affirm` or a branch guard.

Validation statements are ordinary statements syntactically, but they are used by the validator rather than by concrete evaluation. Concrete evaluation skips them.

### `affirm`

`affirm` requires a proof to be entailed by the current proof context, and once proved it is added to the context as a fact. That matters when the proof links terms that the heuristics only know are related by arithmetic: after `affirm i = size(l) - 1;`, `get(l, i)` and `get(l, size(l) - 1)` are the same term. The proof may be present directly or match through known equalities, including equalities between the parts of a term: if `s = k` and `size(k) = l` are known then `size(s) + 1` is known to equal `l + 1`, with no `rewrite` needed to say so.

```tersus
x = 5;
affirm x = 5;
```

Proofs use expression-like syntax. Variables refer to symbolic values tracked by the validator. Concrete values can appear directly.

```tersus
affirm size(xs) > 0;
affirm y = (x + 1);
```

When an `affirm` (or a contract check) cannot be proved, the error shows the failed proof in this same syntax:

```
Validation failed: Could not prove: size(xs) > 0 (in main)
```

### `forall`

`forall` states a fact about every index in a range, for use in `affirm`, contracts and loop invariants. The validator can both prove and use a `forall`. Evaluation ignores it like any validation statement.

```tersus
affirm forall j in 0..size(l): get(l, j) = 0;            // 0 <= j < size(l)
affirm forall j in 0..size(l) where get(l, j) >= 0: get(l, j) < n;
affirm forall j where j >= 0, j < n, j != 2: get(l, j) = 0;
affirm x >= 0 => return >= 0;                            // implication
affirm return is Option::Some => (return as Option::Some).value > 0; // variant-guarded implication
```

- `forall j in lo..hi: P` is shorthand for `forall j where j >= lo, j < hi: P`, so the range is half open. `forall j in lo..hi where g1, g2: P` adds extra guards to the range, and `A => B` (or `A && B => C`, `A => B && C`, `A => B => C`) writes an implication (inside `forall`, its antecedent folds into the guards; outside `forall`, it is checked by assuming the antecedent in a scoped check and proving each consequent conjunct, and assumed as a zero-index template).
- Variant-guarded implications (`x is E::V => P((x as E::V).f)`) allow input contracts, output contracts, and struct invariants to state facts conditioned on an enum variant. While checking the consequent, `x is E::V` is assumed so `(x as E::V).f` is safe and non-matching paths satisfy the clause vacuously; at a call site (or struct read), the caller discharges the guard via `is`, `match`, or a known constructor (`E::V { ... }`) to obtain `P((x as E::V).f)`. When a direct check or loop `shrinks` bound does not hold from the goal's local slice alone, the validator also pulls in the guard facts of relevant zero-index implications (including variant-guarded postconditions over `&mut` parameters) within a bounded slice extension.
- `forall j where g1, g2, ...: P` holds `P` for every `j` for which all the guards hold. A guard is any relation.
- `pred name(p1, p2) [{ affirm ...; }];` declares a named contract predicate expanded at parse time wherever `affirm name(a1, a2);` or `assume name(a1, a2);` appears (in struct invariants, function contracts, loop invariants, or function bodies). `pred` remains valid as an ordinary variable name.
- To prove a `forall` (in `affirm`, an output contract, or a loop invariant) the validator takes an index that meets the guards, and proves the body for it from everything it knows. So `affirm forall j in 0..3: j < 3;` holds, a narrower range of a known `forall` holds when its bound is known to be within the original one, and an empty range holds for any body. Nothing proved inside that check is kept, so after `affirm forall j in 3..3: 1 = 2;` the check `affirm 1 = 2;` is still rejected, and so is a fact the body needed, such as `x != 0` for `10 / x`. Once a body `affirm forall ...;` succeeds, the proved `forall` itself is kept for subsequent checks in that function. If the body does not follow directly, the validator saturates and splits cases, as described in the next item. The name of the index does not matter. A `forall` cannot be passed to a rewrite rule as an argument.
- A `forall` is used at the elements a proof reads. Where it is assumed (an input contract, a loop invariant, a call's output contract, a proved body `affirm forall`, an axiom, or a struct invariant on elements of `List<S>`), the path keeps it (deduplicated structurally), with the values of the names it mentions. When a check does not follow from what is known, the validator saturates: it filters kept templates by relevance to the `get` reads in the slice (up to 32 matching templates, plus zero-index implications), instantiates each at each `get(l, t)` in the facts whose list is the forall's list, and adds `P` at `t` when the guards hold there. The frames of `set` and `push`, and facts that two lists agree over a range, are used the same way (and assumed contracts may use `set`, `push`, `pop`, and `last`). It repeats in rounds while new instances appear, but only at indexes that the facts or the goal name, or that an instance made from those. So an agreement such as `get(l, get(l, i).next).prev = i` is used at the node a link leads to once, and does not feed itself. An instance missing exactly one guard (a `set` leaves out its index, a `push` its new element) is split on: the check must hold in each case (equal and different, or below, equal and above), up to eight levels deep. That is how `examples/linked_list.tersus` shows that inserting a node keeps `prev` and `next` in agreement, with no help from the program. So with `forall j in 0..size(l): get(l, j) = 0` and `0 <= i < size(l)` known, `get(l, i) = 0` follows. When the body of a `forall` is an expression of the index rather than an element of another list (`get(out, j) = get(a, j) + get(b, j)`), that expression is the element of a list of its own, so `push` and the loop that builds a list carry it. `get(l, i)` is equal to the proof term `get(l, i)`, so `x = get(l, i)` gives `x = get(l, i)` as a fact.
- `j` is bound in the guards and in `P`. Other names refer to variables as usual, and `forall` does not nest.
- `assume false;` marks an unreachable path (contradicting the path context so subsequent checks on that path are skipped).
- Validation refusals include context when available (`[output contract]`, `[invariant of <Struct>]`, `[calling <callee>]`) and name any validator search cap reached (`[validator limit: ...]`). `tersus-exe check --all <file>` checks every function and reports all failures together; `check --fn <name> ... <file>` checks only the named functions.

### `define`

`define` introduces a proof variable by validating an expression and recording equality between the new proof variable and that expression.

```tersus
define s = size(xs);
affirm s > 0;
```

Proof variables are especially useful in function contracts, where they can be exported from input or output validation sections. A contract `define` may not collide with `return`, a function parameter, another non-function binding already in contract scope, or an earlier contract `define` of the same function. Contract `define` clauses are checked in clause order (earlier `affirm` and `rewrite` clauses are in scope; later clauses are not): callers must prove every input `define` well-defined (such as nonzero divisors for `/` and `%`, bounds, and callee preconditions), and providers must prove every output `define` well-defined on every normal return, even when no later `affirm` references that name.

Inside a function body, a `define prev = expr;` snapshot of a ref-free, non-linear value type (no references, `Block<T>`, `CellPerm<T>`, `RawCell<T>`, `linear` types, or nested permission/reference payloads) may be borrowed read-only as `&prev` (or `&prev.field`) directly as an argument to a `ghost fn` call:

```tersus
define prev = xs;
xs.set(0, 99);
lemma(&prev, &xs);
```

The snapshot `prev` retains its exact pre-mutation logical value and length across subsequent mutations (`set`, `push`), moves, or drops of the runtime owner `xs`, attaches zero loans to `xs`, and erases completely before ownership analysis and LLVM IR emission (emitting zero runtime instructions and zero implicit clones). Mutable borrows (`&mut prev`), assignments to `prev`, passing `prev` by value, capturing `prev` in a closure, passing `&prev` to any non-ghost function, storing `&prev` in a variable or struct, returning `&prev`, and borrowing any `define` snapshot whose type contains a reference, permission, or linear payload are all rejected at compile time.

### `rewrite`

`rewrite` applies a named proof-engine rewrite rule or a user-defined axiom/proof rule.

```tersus
rewrite eqToGtZero s;
rewrite myRule x;
rewrite refl x = 5;
rewrite eval y;
rewrite evalAll;
```

Primitive rewrite rules:

- `rewrite refl <proof>`: uses known equalities to derive reflected/substituted proofs, which are added to the context as facts. `affirm` already sees through equalities, so it is rarely needed for that, but it is a legitimate way to put a substituted fact in the context when a proof needs one. A function's output contract exports the facts that are recorded in the context, not what the equalities imply, so `refl` can still add a fact that a caller then receives.
- `rewrite eval <var>`: evaluates builtin-function proofs related to a variable when concrete inputs are known.
- `rewrite evalAll`: attempts builtin evaluation for all available evaluable proofs.
- `rewrite checkGtZero <proof>`: validates and inserts `<proof> > 0` when that proof is already entailed or when the proof term has a concrete positive integer value.
- `rewrite checkRel <relation>`: validates and inserts a relation such as `i < size(l)` when it is already entailed or when both sides have concrete values and the relation holds between them. It fails otherwise. `get`'s contract uses it.

The standard library (`std::core::types`, re-exported by `std::prelude`) also provides ordinary proved `proof` rules:

- `rewrite eqToLtPlus1 <proof>`: proves that the argument is less than itself plus one.
- `rewrite eqToGtZero <proof>`: exports the argument as greater than zero after its input contract validates through `checkGtZero`.

Unknown rule names parse as user rewrites and fail during validation if no matching rule has been defined.

## Axioms And Proof Rules

User-defined rules are validation-only declarations. Concrete evaluation skips them.

`axiom` registers trusted output proofs. Its input contract is checked at each rewrite site, but its output contract is assumed rather than validated:

```tersus
axiom positiveMeansOne(x) [{
    affirm x > 0;
}] [{
    affirm x = 1;
}];

x = 5;
rewrite eqToGtZero x;
rewrite positiveMeansOne x;
affirm x = 1;
```

`proof` has the same input/output contract shape, but the body must validate when the rule is defined. Only validated exported output proofs are made available to callers:

```tersus
proof keepPositive(x) [{
    affirm x > 0;
}] [{
    affirm x > 0;
}] {
    affirm x > 0;
};

x = 5;
rewrite eqToGtZero x;
rewrite keepPositive x;
affirm x > 0;
```

Rule names share one validation rule namespace. Defining the same name twice fails validation. Rule bodies contain validation statements only.

Rule declarations and applications obey three additional rules:

- **Binding parity and closedness.** Rule formal parameters must be distinct. A `define` inside a rule's input contract, body, or output contract may not shadow a formal parameter or an earlier `define` in scope. A `proof` rule's output contract is checked against its formal parameters and input-contract definitions only (retaining facts proved by the body, never body-local variable bindings), so body-local helper `define`s can establish facts about formal parameters without leaking body-only names into the output contract. Neither `proof` nor `axiom` input/output clauses may reference unbound ambient variables from the caller's environment. At a `rewrite` site, every rule argument is evaluated once (including definedness checks even for unused parameters) and bound into an isolated rule-local environment, so caller names cannot be captured by `forall` binders inside a rule's clauses.
- **Complete proof coverage.** Every declared `proof` rule must encode and pass validation; an unencodable `proof` rule fails validation rather than being skipped. Explicit `axiom` declarations remain trusted and attributed by `tersus assumptions`.
- **Acyclicity.** Rewrite dependencies across rule input contracts, bodies, and output contracts must be acyclic; direct self-rewrites and mutually recursive rule cycles are rejected before any rule is assumed.

## Function Contracts

Function definitions can include validation contract sections between the argument list and body:

```tersus
fn name(arg1: Type1, arg2: Type2) -> ReturnType [{ input validation }] [{ output validation }] shrinks e {
    body
};
```

Both contract sections are optional. If one contract section is present, it is treated as the input contract. To specify only an output contract, write an empty input contract first:

```tersus
fn add1(i: Int) -> Int [{}] [{
    affirm return = (i + 1);
}] {
    return i + 1;
};
```

A caller knows a function by its contracts alone. The validator does not read the body of a callee for facts, and it does not run a callee when the arguments are known, so `fn id(n: Int) -> Int { return n; }` promises nothing and `x = id(3); affirm x = 3;` is refused until `id` says `affirm return = n;`. The body is checked against the contracts once, where the function is defined, and can change without changing which callers are valid. (The builtins are the exception: their contracts are in the standard library, and a builtin on known values is evaluated.)

Input contracts are checked at call sites before the function body's exported proofs are instantiated. They are also assumed while validating the function body. Any `define` in an input contract is evaluated once on the entry argument values (before any `&mut` parameter updates and isolated from the caller's ambient proof definitions).

Output contracts are validated on every normal return after the body has been validated. Proofs involving argument names, `return`, and proof variables defined in the input or output contract can be exported to callers. Inside the function body, entry contract definitions begin in ordinary lexical scope and may be shadowed locally by a body `define` or a nested call's exported `define` for subsequent body statements, but output contract checks always read the immutable entry contract definitions rather than body-mutated exports. At direct call sites, output contracts likewise see the callee's saved entry definitions alongside post-call `&mut` values, `old(...)` snapshots, and `return`, and on normal return the callee's entry and output definitions are exported to the caller without replaying entry expressions in the post-call environment or disturbing unrelated caller exports.

Example:

```tersus
fn getFirstWithSize(lst: List<Int>) -> Int [{
    define s = size(lst);
    rewrite eqToGtZero s;
    affirm s > 0;
}] [{
    affirm s > 0;
}] {
    return first(lst);
};

x = [3, 6, 9, 12];
y = getFirstWithSize(x);
affirm y = 3;
affirm s > 0;
```

A contract can contain a `forall` (see `forall` above). In an input contract it is proved at every call, and assumed in the body. In an output contract it is proved after the body, and instantiated for the caller with the actual arguments and the result:

```tersus
fn keep(l: List<Int>) -> List<Int> [{ affirm forall j in 0..size(l): get(l, j) = 0; }] [{ affirm forall j in 0..size(return): get(return, j) = 0; }] {
    return l;
};
```

See `examples/forall_facts.tersus`.

### Functions In Contracts

A contract can call a function of the program. The call is checked and used exactly as a call in the code is: its arguments have to meet the input contract of the function, and the value of the call has the facts the function promises about its result.

```tersus
fn double(x: Int) -> Int [{ }] [{ affirm return = x * 2; }] { return x * 2; };

fn quadruple(a: Int) -> Int [{ affirm double(a) > 4; }] [{ affirm return = double(double(a)); }] {
    return a * 4;
};

return quadruple(3);              // double(3) > 4 is proved from double's promise: return = x * 2
```

- **What it knows about the call is the promise of the function**, never the body: `double(a)` is a term with the facts `double(a) = a * 2` that `double`'s output contract gives, as `x = double(a)` in the code would be. A function that promises nothing leaves `double(a)` unknown.
- **The arguments meet the input contract where the call is written.** `affirm pos(a) > 4;` with a `pos` that asks for `x > 0` needs `a > 0` first (`Could not prove: x > 0`), in an input contract, an output contract, an `affirm` or a loop invariant. The function must have been defined before, and a function that may not end (`~`) cannot be called, since it gives no value.
- **No update-capable calls in proofs or termination measures.** Proof-only expressions (`affirm`, `assume`, `define`, contracts, loop invariants, `forall` bodies) and `shrinks` measures do not execute at runtime and may not call update-capable functions — any function with `&mut` parameters, `writes(...)` targets, parameters holding mutable references (such as a struct containing `&'a mut T`), or mutable/one-shot closures (`Fn(&mut self, ...)` / `Fn(self, ...)`). Pure functions taking values or shared references (`&T`) remain allowed in proofs and measures; update-capable functions remain callable as ordinary executed calls.
- **The name is a function of the program**: `f(x)`, `Type::f(x)` and `Trait::f(x)` for an impl (the first when the function is not in an impl, the other two as in the code; `<Type as Trait>::f(x)` is written in full). A function with types or sizes (`fn count<T>(s: &V<T>)`) is called without them, as in the code. `x.f()` is not written in a contract.
- **`size`, `first`, `last`, `get`, `set` and `push` on a struct** are the functions of that name that its impl defines (`size(v)` for a `Vec<T>` is `Vec::size(v)`). On a list or an array they are the builtins, as before. In a contract of a trait, on a value of the type `Self`, they are the functions of the trait.
- **What a promise can say of a result stays true for any caller**: the function's output contract is exported with the calls it makes, so a caller learns `count(return) = count(s) + 1` from a function that promises it.

### A linked list in an array

Lists of structs hold data structures without references: the links are indexes. A doubly linked list is a `List<Node>` whose nodes name their neighbours by index, and what the validator can establish about it is that it is well formed. If every link of every node is a valid index, following a link with `get` can never fail, and an operation that keeps that true can be called safely. If the two directions agree, the node after `i` has `i` before it, and the node before `i` has `i` after it.

```tersus
struct Node { value: Int, prev: Int, next: Int };

fn walk(nodes: List<Node>, start: Int, steps: Int) -> Int
    [{
        affirm start >= 0; affirm start < size(nodes);
        affirm forall i in 0..size(nodes): get(nodes, i).next >= 0;
        affirm forall i in 0..size(nodes): get(nodes, i).next < size(nodes);
    }]
    [{ affirm return >= 0; affirm return < size(nodes); }]
{
    cur = start;
    taken = 0;
    while taken < steps [{ affirm taken >= 0; affirm cur >= 0; affirm cur < size(nodes); }] shrinks steps - taken {
        cur = get(nodes, cur).next;
        taken = taken + 1;
    };
    return cur;
};
```

`examples/linked_list.tersus` also inserts a node after another one (a `push` and two `set`s). Its input and output contracts are six foralls: the four range foralls above, and the agreement of the links in both directions:

```tersus
affirm forall i in 0..size(nodes): get(nodes, get(nodes, i).next).prev = i;
affirm forall i in 0..size(nodes): get(nodes, get(nodes, i).prev).next = i;
```

The validator proves that the insertion keeps all six, without help from the program, in a few seconds. The proof is a case analysis: for an arbitrary `i`, its neighbour is compared with `p`, `q` and the new index `n` (about six nested splits), and in each case the facts about the updated elements decide the goal. `examples/rejected/linked_list_link_out_of_range.tersus` is an insertion whose new node links one past its own index, and `examples/rejected/linked_list_link_disagrees.tersus` is one that forgets to point the old next node back at the new node, which keeps every link in range but breaks the agreement.

A forall is instantiated at the indexes the program reads, and an instance that mentions a further `get(l, k)` could be instantiated again at `k` without end. The search therefore instantiates foralls only at indexes that appear in the facts and the goal, or in one instance of a forall (the instance an agreement forall makes at `i` contains `get(l, i).next`, which is used, but the instance made at that is not). A proof that needs a deeper chain of instances needs the middle step as an `affirm`.

## Arithmetic

The validator decides integer comparisons itself, so `affirm`, loop invariants, `checkRel` and `if` guards need no helper rewrites for them. It treats `x - y <= c` facts as a graph and answers a goal by the shortest path between the two sides. The facts come from:

- relations in the context (`i < n`, `a <= b`, and `x != y`, which with `x <= y` or `x >= y` gives the strict relation),
- `x + c` and `x - c` where `c` has a known integer value,
- any term with a known integer value, and
- `size(l) >= 0`, and
- `x * 0`, `x * 1` and `x / 1`,
- `c * x` and `x * c` for any other known constant `c`: it is a node of its own, and whatever the graph says about two nodes `x` and `y` (or `x` and `0`) is said about `c * x` and `c * y` multiplied by `c`, so `n > 0` gives `2 * n > 0` and `n < m` gives `2 * n < 2 * m - 1` (any other product or quotient is an uninterpreted term, folded to a number only when both operands are known). Different constants are different nodes in the graph, so `2 * n` is not compared with `3 * n` there (linear arithmetic below does compare them).

A difference `x - y` of two unknown terms is a term of its own, which the graph says nothing about. A comparison of a difference with `0`, or with another difference that has a side in common, is decided by the other sides, which is what a loop variant such as `n - i` needs: `n - i >= 0` follows from `i <= n`, and `n - (i + 1) < n - i` from `i + 1 > i`. Other facts about a difference, such as `x - y = z` giving `x = y + z`, are left to linear arithmetic.

### Linear arithmetic

What the graph cannot say goes to a second step that solves the arithmetic of the check's facts (its slice, see How Validation Works) as a system of linear equations and inequalities (`Linear`, Fourier-Motzkin elimination with rounding for whole numbers): sums of two variables, multiples of a variable next to other variables, and division by a constant. The step is only run for a goal the graph did not decide, and only when some fact has a `+`, `-`, `*` or `/` that the graph could not take (otherwise the graph is already complete). The goal is entailed when the facts together with its negation have no whole-number solution.

```tersus
fn f(a: Int, b: Int) -> Int [{ affirm a >= 0; affirm b >= 0; affirm a + b <= 10; }] [{ affirm return <= 10; affirm return >= a; }] {
    return a + b;            // a + b <= 10, and a + b >= a because b >= 0
};
fn g(x: Int, y: Int) -> Int [{ affirm x >= 1; affirm 2 * x <= y; }] [{ affirm return >= x; }] {
    return y - x;            // y - x >= 2 * x - x
};
```

- `t = a + b`, `t = a - b` and `t = c * a` (`c` a known integer, `a` anything) are equations between the terms, so `i + j <= n` and `j >= 0` give `i <= n`, and `i + j = n` with `i = m` gives `j = n - m`.
- `t = a % c` for a known `c` is `a - c * (a / c)`: from `0` to `c - 1` for a positive `c`, from `c + 1` to `0` for a negative one. So `n % 4 < 4`, `(n + m) % 2 = 0` when both are odd, and `n % 8 = n` when `n` is from `0` to `7` follow. A divisor that is not a known number but is known to be positive (or negative), such as `size(l)` under `size(l) > 0`, still bounds the remainder, which makes `get(l, i % size(l))` safe for any `i`.
- `t = a / c` for a known `c` other than `1` rounds down: for `c > 0`, `c * t <= a <= c * t + c - 1`, and for `c < 0`, `a <= c * t <= a - c - 1`. So `n / 2 >= 0` and `n / 2 < n` follow from `n > 0`, `(i + j) / 2` is between `i` and `j` when `i < j`, and `n / 2 * 2 <= n <= n / 2 * 2 + 1` (but not `n / 2 * 2 = n`).
- Whole numbers: `2 * x <= 1` gives `x <= 0`, and `2 * x = 2 * y + 1` has no solution (the facts contradict each other, so everything after it is vacuously true).
- A product of two unknowns, `x * y`, and a division by an unknown, stay opaque. The step gives up, proving nothing, on a system of more than 300 constraints after elimination, so a long chain of sums with a goal that does not follow is slower and then refused.

```tersus
s = 3;
affirm s > 0;           // no rewrite eqToGtZero needed
y = s + 1;
affirm y != s;
```

`*` and `/` bind tighter than `+` and `-`: `2 + 3 * 4` is `14`. `/` rounds down (`-7 / 2` is `-4`). Integer literals can be negative (`x = -4;`, `[-1, 2]`, `3 - -2`). Dividing needs a divisor the validator can show is non-zero, checked like the index of `get`; evaluating `1 / 0` is an error, and so is a result that does not fit in `Int` (see Integers).

```tersus
fn average(total: Int, count: Int) -> Int [{ affirm count > 0; }] [{ }] {
    return total / count;
};
```

See `examples/arithmetic.tersus`.

A goal `x != y` is proved when `x < y` or `x > y` is, and a fact `x != y` is used the other way: when `x <= y` is known too, `x < y` is, which an `i != n` loop condition needs to keep `i` below `n`. Contradictory facts, such as the guard of an unreachable branch, prove every comparison.

## Arrays

`Array<T, N>` is the builtin for a sequence of `N` elements of one type. The size is a constant and part of the type, and the array is held inline, wherever it is made: in the frame of the function that has it, with no pointer to it, so making one costs no allocation and a copy is a copy of the words. The elements are any value that has a size: `Int`, `Bool`, a list, a struct, an enum, a `Box`, or another array (see Elements that own something).

```tersus
a = array(4, 0);          // #[0, 0, 0, 0]: four copies of 0, an Array<Int, 4>
b = #[5, 6, 7];           // an array written out (the elements are literals), an Array<Int, 3>
c = set(a, 1, 9);         // a new array, #[0, 9, 0, 0]; a is unchanged
return get(c, 1) + size(b) + first(b);
```

- **The size is a constant.** `array(n, x)` makes `n` copies of `x`, and `n` has to be a number or arithmetic on numbers (`array(2 * 3, 0)`), so that the compiler knows how much room the array takes. `n = 3; array(n, 0)` is an error. The arithmetic is the program's, so each step has to fit in an `Int` and a divisor cannot be 0 (`array(9223372036854775807 + 1 - 9223372036854775807, 0)` is refused for the overflow, not folded to 1). The size cannot be negative, and an array is limited to 8192 words (64 KB), counting the arrays inside it, since it lives in a frame. `array` cannot be used as a value (`h = array;`).
- **The type says the size, and so does the validator.** The validator knows `size(a) = N` for every local of the type `Array<T, N>` wherever it came from (a parameter, a result, a loop that sets it, a row of a grid), so a contract or a loop invariant never has to repeat it, and `get(a, 3)` on an `Array<Int, 4>` needs no proof.
- **The same operations as a list, minus `push`.** `size`, `get`, `first`, `last` and `set` work on an array with the same contracts and facts (an index in range for `get` and `set`, an array that is not empty for `first` and `last`; `set` gives a new array, in place on the local when the result is assigned back to it). `array(n, x)` also says `forall j in 0..n: get(return, j) = x`. `=` and `!=` compare two arrays of the same type element by element, when the elements implement Eq. An array has no `push`: its size never changes.
- **`Array::fromList(xs)`** is the array of the elements of the list `xs`, in their order. The list is taken (moved), and its elements are moved into the array, not copied: building the elements into a list with one `clone` each and making the array of it copies each element once. The size of the array is the size the result is used at (`Array<Int, 3>`, or a size of the function), and where that size is a number or a size of the function the validator has to be able to prove the list has that many elements (`the list given to Array::fromList has 3 elements, as the array it is made into does`). `Array::fromList` is written as a call and cannot be used as a value.
- **Arrays nest.** `Array<Array<Int, 3>, 2>` is two rows of three, six words in one block. `get(m, 1)` is a row (a Copy value, as the elements are), and `set(m, 1, row)` replaces one.
- **A value, not a reference.** An array of Copy elements is Copy, so giving it to a function gives the function a copy and it cannot change the caller's array; an array of anything else is moved (`clone(a)` to keep it). A function returns an array by value.

A function names the size in the types of its parameters and result:

```tersus
fn dot(a: Array<Int, 5>, b: Array<Int, 5>) -> Int {
    total = 0;
    i = 0;
    while i < size(a) [{ affirm i >= 0; affirm i <= size(a); }] shrinks size(a) - i {
        total = total + get(a, i) * get(b, i);
        i = i + 1;
    };
    return total;
};

fn squares() -> Array<Int, 5> {
    out = array(5, 0);
    i = 0;
    while i < 5 [{ affirm i >= 0; affirm i <= 5; }] shrinks 5 - i {
        out = set(out, i, i * i);
        i = i + 1;
    };
    return out;
};

x = squares();
dot(x, x);                   // fine
// dot(x, array(4, 1));      // rejected: argument 2 of dot: expected Array<Int, 5>, got Array<Int, 4>
```

See `examples/arrays.tersus`. Natively an array is `N` 8-byte words in the slot of its local (an element that is an array is its words, in line), an array given to a function is its address and the function copies it, and an array that a function returns is written into room the caller gives it. A result is printed as a list is, `[0, 9, 0, 0]`.

Fixed-size arrays always require a size (`Array<T, N>`); unsized `Array<T>` and `Array<T, ?>` are not part of the language. For a fixed-length heap-allocated buffer whose length is decided at runtime, use `BoxSlice<T>` (in `std::slice` and re-exported in the prelude):

```tersus
fn total(a: &BoxSlice<Int>) -> Int [{ }] [{ }] {
    sum = 0;
    i = 0;
    while i < a.len [{ affirm i >= 0; affirm i <= a.len; }] shrinks a.len - i {
        sum = sum + *a.atRef(i);
        i = i + 1;
    };
    return sum;
};

n = 3 + 2;
five = BoxSlice::filled(n, 2);              // n is any Int >= 0: BoxSlice<Int>
fixed = BoxSlice::fromArray(#[1, 2, 3, 4]); // convert Array<Int, 4> -> BoxSlice<Int>
return total(&five) + total(&fixed);        // 20
```

- **`BoxSlice::filled(n, x)`** makes `n` copies of `x` on the heap (`T: Clone`), with `n >= 0` decided at runtime (`return.len = n` and every element equals `x`).
- **`BoxSlice::empty()`** creates an empty `BoxSlice<T>` (`return.len = 0`) with no `Clone` bound or element value required.
- **`BoxSlice::fromArray(a)`** / **`BoxSlice::fromList(xs)`** (and `From<Array<T, n>>`, `From<List<T>>`) construct a `BoxSlice<T>` from an array or list; `s.intoList()` unwraps it back to `List<T>`, and `s.asRef()` borrows `&List<T>`.
- **`BoxSlice<T>` implements `Sequence<Elem = T>`, `Clone`, and `Eq`**, and exposes a verified `pub len: Int` field (`len = size(data)` and `len >= 0`), so struct invariants and contracts can reason directly about `s.len` and `s.atRef(i)` / `s.setAt(i, x)`.
- **Fixed-size `Box<Array<T, N>>`** remains an ordinary `Box` holding a fixed-size array whose size `N` is part of its type.

An array is a value like a number, so it can be a field of a struct or an enum and an element of a list (`examples/array_data.tersus`): `struct Image { id: Int, pixels: Array<Int, 4> }`, `enum Tile { Row { cells: Array<Int, 2> }, Block { id: Int, cells: Array<Int, 4> } }`, `List<Array<Int, 2>>`. Reading a field or an element gives a copy of the array, which the program can change without changing the struct or the list (`set` gives a new array), and a struct is updated around a new one with `..base`. The array's words are in line, in the struct (the variants of an enum are as wide as their fields) or one after another in the list, so no array is allocated apart.

### Size parameters

A function can be written for arrays of any size. `fn dot<n>(...)` declares a size `n` (any number of them: `fn grid<rows, columns>(...)`), which a call gives and which the types of the parameters use:

```tersus
fn dot<n>(a: Array<Int, n>, b: Array<Int, n>) -> Int {
    total = 0;
    i = 0;
    while i < n [{ affirm i >= 0; affirm i <= n; }] shrinks n - i {
        total = total + get(a, i) * get(b, i);
        i = i + 1;
    };
    return total;
};

return dot(#[1, 2, 3], #[4, 5, 6]) + dot(#[2], #[5]);   // 42
```

- **A call does not write the sizes.** The arguments decide them: `dot(#[1, 2, 3], ...)` makes `n` 3, every other use of `n` has to agree (`dot(#[1, 2], #[1, 2, 3])` is rejected: `argument 2 of dot: expected Array<Int, 2>, got Array<Int, 3>`), and a size that no argument decides is an error (`fn f<n>() -> Int` cannot be called). The sizes are the last parameters of the function, so a function value cannot have them, and `h = dot` is an error (a function with sizes is called). A function of an impl can have them (`impl S { fn f<n>(a: Array<Int, n>) -> Int { ... } }`), after those of the impl, but not one of an impl of a trait yet.
- **A size is an `Int` in the function.** The body and the contracts read it as a variable (`i < n`, `affirm n > 0`), and `array(n, x)` makes an array of it, with the size `n` in its type (the result type can say so: `-> Array<Int, n>`). It cannot be assigned, and a size in a type takes no arithmetic: `array(n + 1, 0)` is an error, since a size is a constant or a size parameter, which also keeps the number of copies finite.
- **It is validated once.** The validator knows of `n` that it is the size of every array whose type says `n` (`size(a) = n`), as it knows the constant of an array of a size, and nothing else: a caller proves what the contract asks of `n` for its own size. Callers know the function by its contract, as for any function.
- **Native code is made for each size.** An array is held inline, so a program that runs has a copy of the function for each list of sizes it is called with (`dot<3>` and `dot<1>` above), with the sizes replaced by the constants (`MirMono`). A size that a function passes on to another it calls is one of its own sizes, which the copy of it has replaced.

The limit of an array held in a frame (8192 words) is checked for a size that is a constant when the program is checked, and for one that comes from a size parameter when native code is made for that size (`tersus run` has no frame): `fn f<n>(a: Array<Int, n>) { b = array(n, a); ... }` called with `array(8192, 0)` builds an array of 8192 arrays of 8192 words, which `tersus build` refuses, naming the copy of the function (`f<8192>`). When native code is made, the limit also applies to every value a frame holds, so a tuple or struct of arrays that together take more than 8192 words (`(Array<Int, 8000>, Array<Int, 8000>)`) is refused even though each array fits.

See `examples/array_sizes.tersus`.

### Type parameters

A function can also be written for any type. A name that starts with a capital letter between the `<>` is a type; any other is a size:

```tersus
fn wrap<T>(x: T) -> List<T> {
    return push([], x);
};

fn pick<T>(first: Bool, a: T, b: T) -> T {
    if first { return a; };
    return b;
};

return size(wrap(40)) + size(pick(false, push([], 1), push(push([], 2), 3)));   // wrap of an Int, and pick of List<Int>s
```

- **The arguments decide the types.** `wrap(40)` makes `T` an `Int`, the `T` of that `pick` a `List<Int>`; every use of `T` in the signature has to agree (`pick(true, 1, true)` is `argument 3 of pick: expected Int, got Bool`). A type that nothing decides, as `nil()` for `fn nil<T>() -> List<T>`, is an `Int`, as the element of `[]` is when nothing decides it. A call does not write the types, and a function with type parameters is called, not named (`h = wrap` is an error).
- **The function knows nothing of `T`.** It is validated once, with `T` a type of its own: a value of it can be moved, borrowed, and kept in a list, an array or a `Box`, and `a + 1` for a `T` is an error, as are `a = b` (which needs `T: Eq`) and a copy of one. Contracts can speak of the values (`size(items)`, `get(items, 0)`) as usual.
- **A copy of a `T` needs a bound.** `clone(x)` or `x.clone()` of a value whose type is or holds a type parameter (`T`, `List<T>`, `Pair<T>`), a struct update `..clone(base)` of one, and `array(n, x)` or `BoxSlice::filled(n, x)` of a `T`, which make copies, need the parameter bounded by `Clone` (or `Copy`): `fn twice<T>(x: T) -> List<T> { return push(push([], clone(x)), x); }` is `twice clones a T, and its bounds do not say T: Clone`. With the bound, `fn twice<T: Clone>(x: T) -> List<T>` is a function with bounds (see Bounded types): its body is checked once against the bound, and it is made and validated for each list of types it is called with, which have to be Clone. The same holds for a function of an impl (`impl<T: Clone> Two<T> { ... }`, which can stand beside an `impl<T> Two<T>` for the functions that do not copy) and of an impl of a trait. A function nested in another cannot have bounds, so it copies no value of a type parameter. The copies the program does not write are not asked for a bound: native code's copy of a part of a value it reads, and the field-by-field copy that `impl<T> Clone for Pair<T> { };` gives a struct.
- **A function that calls itself** gives each of its type parameters as it is, in any order, or a type that does not use them (`f(b, a, n - 1)`, `f(1, n - 1)`). `f(push([], a), n - 1)` is an error: native code has a copy of the function for each type, and a type that grows at each call would need one for each depth.
- **A call ties the references it is given together.** The function may move a value of a `T` from one argument into a place another argument reaches, so at the call every holder an argument reaches through an update reference may hold any reference any argument lends or holds afterwards (Lent parameters, "A borrow ends at the last use of the reference").
- **Not a function.** A type parameter is a type of value: `id(inc)` for a function `inc` is an error, since native code has no copy of a function for it.
- **Native code is made for each type.** A program that runs has a copy of the function for each list of types (and sizes) it is called with, `wrap<Int>` and `wrap<List<Int>>` (`MirMono` finds them by matching the types of the parameters with the types of the arguments and of the local that gets the result), and so a `T` that owns something (a list) is moved, copied and freed in the copy for it, and one that does not is a plain copy.
- **Not yet**: type parameters of an enum, or of a function of an impl of a trait. A struct can have them (see below), and so can a function of an impl that is not of a trait.

See `examples/type_parameters.tersus`.

### Structs with types

A struct can have types as well as sizes: `struct Pair<T>` is a struct for each type, and `struct Vec<T, n>` one for each type and size. A parameter that starts with a capital letter is a type and any other is a size, as for a function; a type gives them in the order the struct declares them, and so does a literal.

```tersus
struct Pair<T> {
    a: T,
    b: T,
};

fn swap<U>(p: &Pair<U>) -> Pair<U> {
    return Pair<U> { a: p.b, b: p.a };
};

struct Holder<T> {
    items: BoxSlice<T>,
    len: Int,
};

q = swap(Pair<List<Int>> { a: push([], 1), b: push(push([], 2), 3) });
return size(q.a);   // 2
```

- **Each list of types and sizes is a struct of its own.** `Pair<Int>` and `Pair<Bool>` cannot be compared or given for each other (`argument 1 of f: expected Pair<Int>, got Pair<Bool>`), and the fields have the types (`field b of Pair<Int>: expected Int, got Bool`). A struct written with none (`fn f(p: Pair)`) is an error, as is a type that is a function.
- **A function with type parameters takes any of them**: `swap(Pair<List<Int>> { ... })` makes `U` a `List<Int>`, as it does for a list (`MirMono` matches the types of the instance's arguments), and native code is made for each type, so a `Pair<List<Int>>` owns its lists and is moved, copied and freed as a struct with them.
- **It is an ordinary struct otherwise**: held inline, read with `.`, updated with `..base`, held in a `Box`, a list or an array, compared, and printed as `Pair { a: ..., b: ... }`. It may hold itself in a `Box` or a list (`next: Box<Node<T>>`), not by value. A field can be a `BoxSlice<T>` and a contract can speak of it (`return.items.len = n`), which is the shape of a list that is a library type.
- **Generic enums** take type and size parameters the same way structs do: `enum Poll<T> { Ready { value: T }, Pending };`, `enum Either<L, R> { Left { left: L }, Right { right: R } };`, `enum Fixed<T, n> { Full { data: Array<T, n> }, Empty };`, and `linear enum Resource<T> { Held { v: T }, Closed };`. Variants are constructed as `Poll::Ready { value: 42 }`, `Poll<Int>::Ready { value: 42 }`, `Poll::Pending`, or `Poll<Int>::Pending`, and matched, tested (`is`), and cast (`as`) with either `Poll::Ready`, `Poll<Int>::Ready`, or `Self::Ready` inside an `impl<T> Poll<T>`. Derived `impl<T: Clone> Clone`, `impl<T> Copy`, and `impl<T: Eq> Eq` work over all variants, and recursive generic enums are held through `Box<Tree<T>>`. A returned variant prints with its own name and without the type arguments, as a generic struct does: `Poll::Ready { value: 42 }`, `Poll::Pending`.
- **What it cannot be yet**: a size of `?`, and a struct literal that leaves the types out (`Pair { a: 1, b: 2 }`): the types are written on struct literals. Their functions are written in an `impl<T>` (below).

See `examples/generic_structs.tersus`.

### Impl for a struct with parameters

An `impl` for a struct with types and sizes names them after `impl`, and gives them to the struct the way a type does:

```
struct Pair<A, B> { a: A, b: B };

impl<X, Y> Pair<X, Y> {
    fn make(x: X, y: Y) -> Self { return Self { a: x, b: y }; };
    fn first(self: &Self) -> X { return self.a; };
    fn flip(self: &Self) -> Pair<Y, X> { return Pair<Y, X> { a: self.b, b: self.a }; };
    fn again(self: &Self) -> Self { return Self::make(self.a, self.b); };
};

q = Pair::make(push([], 4), true).flip();     // Pair<Bool, List<Int>>
return size(q.b);                             // 1
```

- **Each function has the parameters of the impl** after its own, so `first` is a function `fn first<X, Y>(...)` that the arguments decide, and a copy of it is made for each list of types and sizes it is called with (`Pair<List<Int>, Bool>` and `Pair<Int, Int>` each get theirs). The names of the parameters belong to the impl: `impl<U> Box2<U>` is as good as `impl<T> Box2<T>`.
- **`Self` is the struct with the parameters of the impl** (`Pair<X, Y>` here): in the signatures, the literal `Self { ... }`, and `Self::make(...)`. A size of the impl (`impl<n> Packet<n>`) is a value in the body and the contracts, as it is for a function.
- **A call is written as for any impl**: `x.first()`, `Pair::make(1, true)` and `Pair::first(x)`, with the types of the instance deciding which copy, and a struct that is not given the types of the impl is a type error. An impl for a struct that has parameters has to name them (`impl Pair { ... }` is a parse error), and an impl with parameters for a struct that has none is one too.
- **A trait can be implemented for one** (`impl<T: Clone> Sequence<Elem = T> for Vec<T>`, see Traits And Impls). A bound on a parameter (`S: Trait`) is made for each type a call gives, see Bounded types.

### A list written in Tersus

The pieces above are enough to write a growable list as a library: a `BoxSlice<T>` that holds the elements, and the number in use, with an invariant that every function relies on and the trait of a sequence that it implements.

```
struct Vec<T> {
    data: BoxSlice<T>,
    len: Int,
} invariant [{ affirm len >= 0; affirm len <= data.len; affirm data.len >= 1; }];

impl<T: Clone> Vec<T> {                          // BoxSlice::filled copies the filler, and get clones an element out
    fn new(filler: T) -> Self [{ }] [{ affirm return.len = 0; }] {
        return Self { data: BoxSlice::filled(4, filler), len: 0 };
    };
};

impl<T: Clone> Sequence<Elem = T> for Vec<T> {           // Sequence is the trait above, with size, get and set (push is Growable's)
    fn size(self: &Self) -> Int [{ }] [{ affirm return = self.len; }] { return self.len; };
    fn get(self: &Self, i: Int) -> T [{ affirm i >= 0; affirm i < self.len; }] [{ affirm return = get(self.data, i); }] {
        return clone(get(self.data, i));
    };
    ...
};

v = Vec::new(0).push(5).push(6);
return v.get(1) + size(v);                      // 8
```

`push` writes into the array while `len < size(data)`, and otherwise makes an array twice the size, copies the elements over in a loop and writes the new one, so a Vec is native code with no support from the runtime that a list does not have (`examples/vec.tersus` has all of `new`, `size`, `get`, `set`, `push` and `pop`).

- **The invariant keeps `0 <= len <= size(data)` and a capacity of at least 1.** It is proved where a Vec is made (the literals in `new`, `set`, `push` and `pop`) and assumed for every Vec a function is given, so no function asks for it. `get` asks for an index in use (`affirm i < self.len;`), so `v.get(1)` on a Vec with one element is refused (`Could not prove: i < self.len`), and so is `pop` of an empty one (`Could not prove: self.len >= 1`).
- **A loop that pushes says what it keeps in terms of `size`**: `affirm size(v) = i;`, since `push` promises `size(return) = size(self) + 1` and the invariant says the rest.
- **The elements may own things.** The array clones the filler into every slot, `set` and the growth move and free what they replace, and a `Vec<List<Int>>`, a `Vec<Vec<Int>>` or a Vec of structs that own lists (and are Clone) is freed once (the native tests run these with the checks of the runtime on).
- **What it is not**: the list of a program. `List` is (see Lists In Native Code), with the literals, `for`, the methods and the proof facts of a list. A Vec is a library type that shows the features of this part of the guide, and `=` on two of them compares the unused slots of the arrays too.

**The prelude.** The traits `Sequence` (`size`, `get`, `getRef`, `set`) and `Growable` (`push`, for the sequences that can grow, which an array cannot) are in `lib/std/prelude/prelude.tersus`, and every program that mentions `Sequence` or `Growable` (or any other prelude trait, or `hashCombine`) has the prelude imported for it, so a struct that implements it needs nothing declared. A program that declares any prelude trait of its own does not get the library (and with it not `String`, `HashMap` or `HashSet` either), and a program that does not mention it is unchanged. The library is checked as its own module and linked with the program, so the line numbers in an error are the program's own, and it is validated with the program.

`Vec` itself is not in the prelude: a `List` is the same thing (see Lists In Native Code), with the literals, the methods and the proof facts of a list, so a program uses a list. `examples/vec.tersus` writes the library out in full as a program of its own: it is what the features of this part of the guide are for.

## HashMap

A `HashMap<K, V>` is a map from keys to values, in `lib/std/map/map.tersus`: a program that mentions `HashMap` has it imported for it (it imports the prelude, the equality library and the clone library, which it needs for the traits), the way it has `String`, and a program that declares a `HashMap` (or any prelude trait, such as `Hash`) of its own does not get it. The entries with one key are in a bucket chosen by the hash of the key (`Hash::hash(k) % size(buckets)`), and the entries of a bucket are scanned with `=` on their keys. When the count reaches four times the number of buckets the entries are spread over twice as many, so a map built by inserting is built in time in proportion to its count. A map is a value like a list: the map owns its entries, `insert` and `remove` give a new map, and a read clones the value out.

```tersus
counts = HashMap::new();
counts = counts.insert("the", 1);
counts = counts.insert("cat", 1);
counts = counts.insert("the", 2);          // the key is replaced: the count is still 2
n = counts.lookup("the", 0);               // 2 (0 when there is no such key)
t = counts.contains("cat");                // true
counts = counts.remove("cat");
return counts.size();                      // 1
```

- **A key type needs `Hash`, and only operations that clone keys or values need `Clone`** (`remove`, `entries`, and `clone` need `K: Clone, V: Clone`; `keys` needs `K: Clone`; `lookup`, `get`, `fetch`, `lookupOrElse`, `values`, and `valueAt` need `V: Clone`); `insert`, `insertIfAbsent`, `insertIfAbsentBorrowed`, `clear`, `reserve`, `contains`, `lookupIndex`, `lookupRef`, `lookupRefOr`, `lookupMut`, `entryRef`, `valueRefAt`, and `valueMutAt` require only `K: Hash` (since `trait Hash: Eq`) and clone nothing. The trait is in the prelude (`fn hash(self: &Self) -> Int` promising a result from 0 to 2147483646, plus `ghost fn hashEq(self: &Self, other: &Self) -> Int [{ affirm self = other; }] [{ affirm Hash::hash(self) = Hash::hash(other); }]`), and `Int`, `Byte`, `Bool`, `I8`, `I16`, `I32`, `I128`, `ISize`, `U16`, `U32`, `U64`, `U128`, `USize`, `()`, tuples up to arity 5, `String`, `Str<'a>`, `CowStr<'a>`, `List<T, a>` (`T: Hash`, `a: Alloc`, zero-clone via `getRef`), `Box<T, a>` (`T: Hash`, `a: Alloc`), `Option<T>` (`T: Hash`), `Result<T, E>` (`T: Hash, E: Hash`), `Slice<'a, T>` (`T: Hash`), and `Array<T, n>` (`T: Hash`) have impls. A struct or an enum gets one by writing `impl Hash for Point { fn hash(...) { ... }; ghost fn hashEq(...) { return 0; }; };` (for `ExactEq` types, `return 0;` discharges `hashEq` directly by congruence), combining the hashes of its fields with `hashCombine(h, x)`, one step of division-free bitwise mixing that keeps every step in range without overflow. Equal keys are proved to hash equal via `Hash::hashEq`; the hash is not made to resist anyone, so a key set chosen to collide makes the chains long (still correct, just slow).
- **The functions** are `HashMap::new()` (the types of an empty map are decided by what is put in it, as for an empty list), `withCapacity(capacity)`, `insert(k, v)`, `insertIfAbsent(k, v)`, `insertIfAbsentBorrowed(&q, v)` (probes with `q: &Q` where `Q: Hash + Equivalent<K> + ToOwned<K>`, allocating `q.toOwned()` only on miss), `remove(&q)`, `contains(&q)`, `lookup(&q, fallback)` (the value at the key, or the fallback), `get(&q)` (`Option<V>`), `lookupOrElse(&q, fallback)`, `fetch(&q)` (the value at the key, which the caller says is there), `lookupIndex(&q)`, `size()`, `isEmpty()`, `clear()`, `reserve(additional)`, `entries()` (every entry as an `Entry { key, value }`), `keys()`, `values()`, `lookupRef(&q)` (a reference to the value at the key, which the caller says is there, read where it is instead of cloned out), `lookupRefOr(&q, fallback)`, `lookupMut(&q)` (an exclusive `&mut V` reference to the value at the key, requiring the key to be present), `valueRefAt(idx)`, `valueMutAt(idx)`, `entryRef(n)` (a reference to the nth entry in the order of `entries()`, which the caller says is there, instead of cloning every entry out with `entries()`), and `lemmaKeyEq(k1, k2)`. All read, probe, mutable-lookup, and removal methods (`contains`, `lookup`, `get`, `fetch`, `lookupOrElse`, `lookupIndex`, `lookupRef`, `lookupRefOr`, `lookupMut`, `remove`) are single methods generic over `Q: Hash + Equivalent<K>`, so `&K` callers work unchanged via `impl<K: Eq> Equivalent<K> for K` (whose stronger `return === (self = key)` postcondition is exposed on its `TraitCheck` wrapper) while `HashMap<String, V>` also accepts `&Str<'a>` (static or scoped) and `&CowStr<'a>` with zero `String` allocation; unconditional mutations (`insert`, `insertIfAbsent`) take `K` by value. While a reference from `lookupRef`, `lookupMut`, `valueRefAt`, `valueMutAt`, or `entryRef` is live the map cannot be assigned or moved.
- **What the contracts say.** `HashMap` maintains a zero-`forall` ghost-erased linear-probing invariant (over the shared `std::table::TableCore` with Knuth Algorithm R backward-shift deletion) that proves full lookup-completeness against `mapEntryOf(entries, q)`: after `insert(k, v)`, `contains(k)` is proved `true`, `lookup(k, fallback)` / `fetch(k)` / `*lookupRef(k)` are proved to return `v`, `get(k)` returns `Option::Some { value: v }`, `insert` / `insertIfAbsent` / `reserve` preserve prior entries, `remove(k)` and `clear()` prove `contains(k)` is `false`, `lemmaKeyEq` proves cross-representative lookup for coarse `Eq` types via `Hash::hashEq`, and `HashMap::eq` is proved O(N) via `findEntryMap` with zero linear fallback. For heterogeneous `&Q` probes (`Q: Hash + Equivalent<K>`), `if m.contains(&q)` discharges the precondition of `fetch(&q)`, `lookupRef(&q)`, and `lookupMut(&q)`.
## HashSet

A `HashSet<K: Hash>` is an open-addressed set of dense contiguous keys (built on the same shared `std::table::TableCore` engine as `HashMap`), in `lib/std/set/set.tersus`: a program that mentions `HashSet` has it imported for it, and a program that declares a `HashSet` (or any prelude trait) of its own does not get it.

- **A key type needs `Hash`, and only operations that clone keys need `Clone`** (`remove`, `elements`, `fromList`, `extend`, `extendList`, `union`, `intersection`, `difference`, `clone`, and `hashSetRetainIf` need `K: Hash + Clone`); `new`, `withCapacity`, `size`, `isEmpty`, `clear`, `reserve`, `keyList`, `elementRef`, `contains`, `lemmaKeyEq`, `insert`, `insertBorrowed`, `isSubset`, `eq`, `hashSetForEach`, and `hashSetFold` require only `K: Hash` (since `trait Hash: Eq`) and clone nothing.
- **The functions** are `HashSet::new()`, `HashSet::withCapacity(capacity)`, `insert(k)` (takes `K` by value), `insertBorrowed(&q)` (generic over `Q: Hash + Equivalent<K> + ToOwned<K>`, probing without allocation on hit and calling `q.toOwned()` only on miss), `remove(&q)` and `contains(&q)` (generic over `Q: Hash + Equivalent<K>`, accepting both `&K` and borrowed views such as `&Str<'a>` and `&CowStr<'a>` on `HashSet<String>`), `clear()`, `reserve(additional)`, `isSubset(other)`, `size()`, `isEmpty()`, `keyList()`, `elements()`, `elementRef(n)`, `fromList(xs)`, `extend(other)`, `extendList(xs)`, `union(other)`, `intersection(other)`, `difference(other)`, and `lemmaKeyEq(k1, k2)`, plus `hashSetForEach`, `hashSetFold`, and `hashSetRetainIf`. While a reference from `keyList()` or `elementRef(n)` is live the set cannot be assigned or moved.
- **What the contracts say.** `HashSet` maintains the same zero-`forall` ghost-erased linear-probing invariant over `std::table::TableCore` as `HashMap`, proving full lookup-completeness against `setKeyOf(keys, q)`: after `insert(k)` (returning `true` when absent and `false` with unchanged `keys` when already present), `contains(k)` is proved `true`, `insert` / `reserve` preserve prior elements, `remove(&q)` and `clear()` prove `contains(&q)` is `false`, `lemmaKeyEq` proves cross-representative membership for coarse `Eq` types via `Hash::hashEq`, `isSubset` is proved against `setSubFirstMiss`, and `HashSet::eq` is proved O(N) via `hasSetKey` with zero linear fallback.

Similarly, `std::interner::Interner<K>` (`lib/std/interner/interner.tersus`) generalizes `contains(&q)` and `lookup(&q)` over `Q: Hash + Equivalent<K>` and provides `internBorrowed(&q)` (`Q: Hash + Equivalent<K> + ToOwned<K>`), returning the existing `0..N-1` ID with zero allocation on hit and calling `q.toOwned()` only on miss (while `intern(k)` continues to take `K` by value).

- **Future work.** Lists of references (`List<&Entry>` from a map or `List<&K>` from a set; see REFERENCES.md).


## Threads

A `Thread<'a, T>` (commonly written `Thread<T>`, eliding the leading lifetime parameter to `'_`) runs a closure and gives its result when it is joined, in `lib/std/thread/thread.tersus`: a program that mentions `Thread` has it imported for it, and a program that declares a `Thread` of its own does not get it.

```tersus
fn sumRange(lo: Int, hi: Int) -> Int [{ }] [{ }] {
    s = 0; i = lo;
    while i < hi [{ affirm i >= lo; }] shrinks hi - i { s = s + i; i = i + 1; };
    return s;
};
a = Thread::spawn(fn() -> Int => sumRange(0, 500));
b = sumRange(500, 1000);
return a.join() + b;    // 499500
```

- **`Thread::spawn(f)`** (`impl<'a, T: NoRef> Thread<'a, T>`) takes any `Fn(self) -> T` callable by value (`move fn`, borrowing read-only `fn`, named function `work`, or `&w` for a reusable `Fn(&self)` closure) and returns a `Thread<'a, T>` carrying `f`'s internal borrows transitively (`from f`) until **`t.join()`**. Any user lifetime-parameterized handle struct (such as `struct Handle<'a> { ... }`) may likewise declare `from(...)` on functions returning it.
- **Compiler-checked `NoRef` marker trait:** `@lang("no_ref") trait NoRef { };` (defined in `std::core::ownership` and exported by the prelude) is satisfied structurally by any type containing no `&T` or `&mut T` references at any depth (including primitives, `Addr<T>`, function pointers, boxed closures, and containers, structs, enums, `Block<T>`, and closures whose elements/fields/captures satisfy `NoRef`). Manual `impl NoRef` blocks are refused. `Thread::spawn` bounds its result type by `T: NoRef`, and any generic function can use `T: NoRef` to require reference-free types.
- **Borrowing and escaping:** when the closure captures no references (`move fn` or a named function), the returned `Thread<T>` carries no loans and can be returned from functions or passed freely. When the closure borrows outer data read-only (`fn() -> Int => size(&xs)`), the borrowed bindings stay frozen until `t.join()` and returning the `Thread<T>` past their scope is refused. Closures capturing `&mut` references and reference-bearing results are refused.
- **`&F` implements `Fn(self)` for `F: Fn(&self)`:** passing `&w` to any `Fn(self)`-bounded function (including `Thread::spawn(&w)`) borrows `w` read-only so `w` can be spawned multiple times or called again after `join()`.
- **What a caller can prove** is what the bound says, which is nothing: `t = Thread::spawn(fn() -> Int => 42); r = t.join(); affirm r = 42;` is refused, as `map` promises only the size. A fact about the result comes through its type, a struct with an invariant. A fact the closure needs about what it captured is a clause of its input contract that names only captures, proved where the closure is made (`move fn() -> Int [{ affirm k >= 0; }] [{ }] => work(k)`, see Closures); its calls are checked as any body's are.
- **A `Thread` is linear**: it must be joined exactly once, and the program cannot return a live thread handle from `main`. A thread handle cannot be stored in a list, so a dynamic number of threads is started recursively with `~` (`Thread::spawn(move fn() -> Int ~ => sumRange(lo, mid, depth - 1))`).
- **Launch failure**: when the OS refuses a thread, `Thread::spawn` exits the process with status 103, since its callers (such as `std::sync::parallel`) have no serial fallback. `Thread::trySpawn(f)` returns the same loan-carrying handle, which `t.isValid()` reports as unlaunched; `t.tryJoin()` consumes it and returns `Option::None` for a thread that never ran (its closure was already dropped) or `Option::Some` of the result, while `t.join()` on an unlaunched handle exits with status 103. `JoinHandle::spawn` reports failure through `isValid()` and joins to 0. `FixedThreadPool::new` keeps the workers that started and runs tasks inline when none did; `execute`/`spawnOn` on `ioThreadPool()` returns `PoolError::SpawnFailed` and retries starting the pool on the next call.
- **Native execution** runs each spawned closure concurrently on an OS thread (`SYS_clone` + shared-futex join in freestanding Linux binaries; `pthread_create` / `pthread_join` in hosted POSIX binaries). Output from concurrent threads interleaves in no fixed order. A failed hosted `pthread_join` exits the process with status 103 without reading or freeing the thread's state. At process exit the runtime shuts `ioThreadPool()` down for good on both backends. It waits for `execute` calls already in flight (including blocked sends) to finish, then closes the queue and joins every worker before freeing the pool's memory; `execute` calls that start during or after the shutdown, including ones from tasks still draining, return `PoolError::Shutdown`. A second, concurrent shutdown returns only once the first has finished. On a pool worker thread (a task calling libc `exit()`), the shutdown is declined: the pool keeps running, and the exit path only flushes standard output and error, leaving the timer driver, buffers, leak check and heap memory alone.
- **Structured fork-join (`std::sync::parallel`):** `import std::sync::parallel { parallel };` (explicit import, reserving `std::async::parallel`) runs arbitrary heterogeneous `Fn(self) -> ..R` (`..R: NoRef`) tasks concurrently — every task on a new worker OS thread — and returns their results as an inline tuple `(..R)`:
  ```tersus
  import std::sync::parallel { parallel };
  () = parallel();
  (only,) = parallel(fn() -> Int => size(&xs));
  (a, b, c) = parallel(fn() -> Int => sum(&xs), move fn() -> List<Int> => buf, &reusable);
  ```
  Each task may borrow outer bindings read-only, consume moved captures (`move fn`), name a top-level `fn`, or borrow a reusable `Fn` closure (`&w`); borrowed bindings are frozen during `parallel(...)` and mutable again as soon as it returns. `&mut`-capturing closures and reference-bearing results are refused. See `examples/parallel.tersus`.

## Bytes

A `Byte` is an `Int` that is from 0 to 255, and a different type, so that a function or a struct that says it holds one can be relied on to: an `Int` is not a `Byte` (`f(5)` for a `Byte` parameter is `expected Byte, got Int`), and nothing makes a `Byte` by accident. Two builtins go between them:

```tersus
b = toByte(200);          // x as a Byte: x has to be from 0 to 255, which the validator proves where the call is
n = toInt(b) + 1;         // b as an Int: arithmetic and order (+, -, *, /, <, ...) are on Ints
if b = toByte(200) { }    // Bytes are compared with = and != as they are
bs = push([], b);         // a List<Byte>, a Byte in a struct, a parameter, a result ...
```

`toByte(x)` is refused unless `x` is known to be in range (`x = readByte(); b = toByte(x);` is not, `if x >= 0 { b = toByte(x); }` is, since `readByte()` is from -1 to 255), and `toInt(b)` is `b` (in a proof too: `affirm toInt(b) < 255;` is a fact about `b`). The validator knows that every `Byte` is from 0 to 255, wherever it came from (a parameter, a field, an element of a list, a result), and needs nothing in a contract for it: `fn sum(a: Byte, b: Byte) -> Int [{ }] [{ affirm return <= 510; }] { return toInt(a) + toInt(b); }` validates. A `Byte` is one byte in memory in native code (in a struct, an array, a list or the memory of an address; see Layout) and is written as a number. A number written out where a `Byte` is wanted is that `Byte`, if it is from 0 to 255, and is refused if it is not (`coerce` in `lib/elaborate/`, which writes `toByte(n)`): in the argument of a function whose parameter is a `Byte`, in a field of a struct, in a `return`, in `writeByte(104)`, and so is a list of numbers written out where a `List<Byte>` is wanted (`P { bs: [1, 2, 3] }`, through the builtin `BytesFrom`, which the parser also writes for a string literal). It is only where the type is known: a variable that holds a number is an `Int` (`n = 65; writeByte(n)` is `expected Byte, got Int`, and `writeByte(toByte(n))` is the way), and so is `100 + 100`, since only a number that is written out is converted. A `String` is made of `Byte`s (see Strings; `examples/bytes.tersus`).

## Fixed-width integers

Tersus provides the full 12-type fixed-width integer matrix: signed `I8`, `I16`, `I32`, `I64` (`Int`), `I128`, `ISize` and unsigned `U8` (`Byte`), `U16`, `U32`, `U64`, `U128`, `USize` (`ISize` and `USize` are 64-bit on Linux x86-64 and nominally distinct from `I64` and `U64`). Integer literals support Rust-style radices (`0x`, `0b`, `0o`), `_` digit separators, type suffixes (`i8`..`usize`), and contextual coercion of unsuffixed literals up to 128 bits:

```tersus
struct Header { kind: U16, flags: Byte, length: I32 };

h = Header { kind: 7, flags: 1, length: -5 };    // unsuffixed literals coerce where the target type is known, and are refused out of range
n = h.length.toInt() + 10;                        // narrow word types provide from/toInt in std::word
x = I32::from(n);                                 // narrows an Int; the validator proves the range
return x.toInt() + h.kind.toInt();                // 12
```

- **Each is a type of its own**: an `I32` is not an `Int`, and `ISize` is not `I64`. Equality (`=` and `!=`) and ordering (`<`, `<=`, `>`, `>=`) work on all 12 integer types (signed comparisons for `I*`, unsigned comparisons for `U*`), and `Hash` is implemented for all 12 (including `I128` and `U128`).
- **Checked arithmetic with compile-time no-overflow proofs**: All 12 integer types support checked `+`, `-`, `*`, `/`, `%`, and unary `-` (`-x` desugars to `0 - x`) with bidirectional unsuffixed literal coercion. Across all 12 integer types (`I8`..`I128`, `ISize`, `U8`..`U128`, `USize`, including `I64` / `Int`), the validator proves at compile time that the mathematical result lies in `[MIN(T), MAX(T)]` (plus `divisor != 0` and signed `!(a = MIN && b = -1)`), emitting trap-free native-width LLVM `nsw`/`nuw` instructions with no runtime `@tersus_overflow` trap. Inside proof contexts (`affirm`, `define`, `rewrite`, `invariant`, `shrinks`), arithmetic and comparisons across all 12 integer types are mathematically unbounded.
- **Wrapping, saturating, bitwise, and compound-assignment operators**: All 12 integer types support Zig-style wrapping (`+%`, `-%`, `*%`, unary `-%`), saturating (`+|`, `-|`, `*|`), and bitwise (`&`, `|`, `^`, unary `!` overloaded with `Bool` logical NOT, `<<`, `>>` — arithmetic right shift on signed types and logical right shift on unsigned types) operators with bidirectional contextual literal coercion. Precedence (lowest to highest): `||` < `&&` < `= != < <= > >= is` < `|` < `^` < `&` < `<< >>` < `+ - +% -% +| -|` < `* / % *% *|` < unary `! -% & &mut *`. Compound assignment (`+=`, `-=`, `*=`, `/=`, `%=`, `+%=`, `-%=`, `*%=`, `+|=`, `-|=`, `*|=`, `&=`, `|=`, `^=`, `<<=`, `>>=`) works on variables, `&mut` derefs, direct struct fields, and tuple parts. Both `<<`/`<<=` and `>>`/`>>=` combine adjacent zero-whitespace `<`/`>` tokens in the parser so nested generics (`List<List<I32>>`) and nested projections (`<<X as Outer>::Mid as Inner>::Leaf`) never collide.
- **Shift-count proofs and bit-manipulation methods**: Shifts (`<<`, `>>`, `intrinsic::shl`, `intrinsic::lshr`, `intrinsic::shr`) require the validator to prove `0 <= shift < width(T)` where `width(T)` is the bit width of the left operand (`8`, `16`, `32`, `64`, or `128`). All 12 integer types also provide `minValue`, `maxValue`, `leadingZeros`, `trailingZeros`, `countOnes`, `swapBytes`, `rotateLeft`, and `rotateRight` in `std::word` (backed by native LLVM intrinsics with zero libcalls), plus range-checked `intrinsic::cast*` and equal-width `intrinsic::bitCast*`.
- **Freestanding OS intrinsics (`std::sys`)**: Effectful freestanding kernel/memory intrinsics (`intrinsic::syscall0`..`syscall6`, `runtimeState`, `rawLoadInt`, `rawStoreInt`, `rawLoadByte`, `rawStoreByte`, refused in proofs and `eval`) back `std::sys` (`lib/std/sys/{mem,linux,console,alloc,io,sha256,runtime}.tersus`). On Linux x86-64, `--freestanding` and `--freestanding-checked` link executables statically with `-nostdlib -static` and zero libc/libgcc/CRT dependencies (including pure-Tersus 128-bit division/remainder).
- **The validator knows the exact range of each integer type** (`[MIN(T), MAX(T)]` using arbitrary-precision `ValInt`) wherever it comes from (a parameter, a field, an element, or a result), so `x.toInt() < 2147483648` needs no contract.
- **Natively**, every integer type uses its native LLVM width (`i8`, `i16`, `i32`, `i64`, `i128`) in registers and memory (see Layout).

## Layout

Native code lays values out as C does, so that memory a program manages by hand can be shared with C (see Addresses and permissions, and `extern fn` in Assumptions):

- **An `Int`, an address, a function and a `Box` are 8 bytes**; a `Box` of an array of no size is 16 (the address and the number of elements). **A `Byte` and a `Bool` are 1 byte** (a `Bool` is 0 or 1), and a fixed-width integer as many as it has bits over 8.
- **A struct is its fields in the order they are declared**, each at an offset that is a multiple of its alignment (its size, for a number), and its size is rounded up to the largest alignment: `struct Header { kind: U16, flags: Byte, length: I32 }` is 8 bytes, as the same struct of C is.
- **An enum is a tag, a `U32`, and then the fields of its variant**, laid out as a struct from the first offset after the tag at which every variant's fields can start, with the room of the widest variant. C has no equivalent, so an enum is not given to C by address.
- **An array is its elements**, each the size of one apart, as in C; a `List<Byte>` (and so a `String`) is a byte an element.
- **Every place keeps a value's alignment**, up to 16 bytes: heap blocks, frame slots, the capture of a boxed closure (after a 32-byte header) and the argument of a thread job (after a 16-byte header), so an `I128` field is 16-byte aligned wherever its value lives.
- **What does not change**: the validator sees values and not bytes, so no proof depends on the layout, and `eval` holds values and has none. An array held in a frame is still at most 8192 words (64 KB).

## Strings

A string literal is written in double quotes and is a value of the struct `String`, which holds the UTF-8 bytes of its text as a list of `Byte`s (see Bytes):

```
name = "caf\u{e9}";            // Str<'static> pointing at [99, 97, 102, 195, 169] in .rodata
affirm size(name) = 5;         // the number of bytes, not of characters
greeting = "hi, ".concat(name);
greeting.push(toByte(33));
affirm size(greeting) = 10;
affirm get(greeting, 9) = toByte(33);
```

The escapes are `\n`, `\r`, `\t`, `\0`, `\"`, `\\` and `\u{hex}` (a character from U+0000 to U+10FFFF, not a surrogate). A literal cannot run over a line. `String` is a library type, in `lib/std/string/string.tersus`: a program that writes a literal or mentions `String` has it imported for it (it imports the prelude, the equality library and the clone library, which it needs), the way it has `Sequence`, and a program that declares a `String` (or any prelude trait, such as `Sequence`, or a trait `Format`, see Format) of its own does not get it: a literal then means its own `String`, so one without a `bytes: List<Byte>` field refuses literals. It implements `Sequence<Elem = Byte>` and `Growable<Elem = Byte>` over its bytes, so `size`, `get`, `getRef`, `set` and `push` work on it with the contracts of the traits (`get` gives a `Byte` and `push` and `set` take one, which is why every byte of a string is known to be from 0 to 255), a function over any `Sequence<Elem = Byte>` takes one, and `a.concat(b)` joins two (`b` is borrowed; the size of the result is the sum). Two strings are equal when their bytes are (`impl Eq for String { };`). Nothing looks at the bytes as characters yet.

`push` promises the size, the new byte at the end and the bytes before it unchanged, and `concat` promises the size of the result, the bytes of the first string at the same indexes (`forall j in 0..size(self.bytes): get(return.bytes, j) = get(self.bytes, j)`, so `toInt(get("ab".concat("cd"), 0)) = 97` is proved), and the bytes of the second after them (`forall j in 0..size(other.bytes): get(return.bytes, size(self.bytes) + j) = get(other.bytes, j)`), which a proof uses at the element it names (`affirm get(c.bytes, size(a.bytes) + 1) = get(b.bytes, 1);`, since a `forall` is only used at the elements that appear in the proof, and the index `2 + 1` is not the same term as `3`).

#### Numbers as text, slices and search

```tersus
String::fromInt(0 - 120)       // "-120": the decimal text of an Int (the least Int too)
s.slice(from, to)              // owned copy of the bytes from from up to, not including, to
s.asStr() / s.sub(from, to)    // borrowed Str slice into s (no allocation; implements Hash and Format)
s.find(b, from)                // the index of the first Byte b at or after from, or size(s) when there is none
s.findStr(needle, from)        // the index of the first occurrence of needle at or after from, or -1
s.contains(needle)             // whether needle occurs in s
s.startsWith("ab")             // whether the string starts with the bytes of another
s.endsWith("cd")               // whether the string ends with the bytes of another
s.cmp(other)                   // lexicographical byte order: -1, 0 or 1
s.asBytes() / s.intoBytes() / String::fromBytes(bs)   // borrow, unwrap, or wrap the underlying List<Byte>
```

`fromInt` promises at least one byte. `slice` needs `0 <= from <= to <= size(s)` (it is refused otherwise) and promises the size `to - from` and the bytes at the same places (`get(t, j) = get(s, from + j)`). `asStr` and `sub` return a borrowed `Str<'a>` fat-pointer view (`bytes: Slice<'a, Byte>`, 16-byte `{ ptr, i64 }` `Copy` + `Clone` aggregate passed by value in registers at runtime) without copying bytes; `Str` (re-exported from `std::prelude` alongside `Slice`) provides `size`, `isEmpty`, `get`, `sub`, `toString`, `same`, `sameString`, `startsWith`, `endsWith`, `contains`, `find`, `concat`, `then`, `concatString`, `thenString`, `format`, `formatInto`, `print`, `printError`, `Eq`, `Hash` (sharing `hashBytes` with `String::hash`), and `Format`. `String` adds `String::new()`, `String::fromStr(Str)`, `eqStr(Str)`, `pushStrView(Str)`, `concatStr(Str)`, and `thenStr(Str)`, while `HashMap`, `HashSet`, and `std::interner::Interner` handle borrowed `Str` lookups and conditional-owned inserts directly through `Equivalent` and `ToOwned` (`lookupIndex`, `contains`, `lookupRef`, `lookupRefOr`, `lookup`, `insertIfAbsentBorrowed`, `insertBorrowed`, `internBorrowed`), and `std::strkey` provides the coherent `StrKey<'a>` wrapper (`Hash + Equivalent<Str<'b>> + Equivalent<String>`) alongside proved `hashMapLookupIndexStaticStr` / `hashMapLookupRefOrStaticStr` for `HashMap<Str<'static>, V>` and `HashSet<Str<'static>>`. Generic borrowed slices `Slice<'a, T>` (`std::slice`, `Copy` + `Clone`, re-exported in `std::prelude` alongside `SliceSplit`, `Iter`, `Cow`, `Lines`, `Split`, and `CowStr`) provide `List::asSlice`, `Slice::fromList`, `Slice::fromBoxSlice`, `BoxSlice::asSlice`, `size`, `isEmpty`, `sub`, `splitAt`, `iter`, `get`, `first`, `last`, `toList`, `same`, `startsWith`, `endsWith`, and `contains`; `Str<'a>` adds `trimStart`, `trimEnd`, `trim`, `stripPrefix`, `stripSuffix`, `lines`, and `split`; and `Cow<'a, T>` and `CowStr<'a>` provide verified copy-on-write containers. Shared references and view structs support 2-state `'static` lifetimes (`&'static T`, `<'a>`, `Str<'static>`, `Slice<'static, T>`; omitting `'a` at use sites defaults to scoped `'_`, `&mut 'static` and `&'static` to interior-mutable atomics are refused, `&'static T` and `Str<'static>` satisfy `NoRef`, containers/`&mut`/contravariant fields are invariant, and top-level covariant read-only views shorten `'static` or `'a` to scoped). `find` needs `0 <= from <= size(s)` and promises an index from `from` to `size(s)` with none of the bytes before it equal to `b` (`forall j in from..return: get(s, j) != b`). `findStr` needs `0 <= from <= size(s)` and returns `-1` when absent; `cmp` promises `-1 <= return <= 1`. `startsWith`, `endsWith` and `contains` promise nothing about their Bool. See `examples/text.tersus`. Verified mutable slices `SliceMut<T, r: Alloc>` (`List::asSliceMut`, `len`, `isEmpty`, `subMut`, `asSlice`, `get`, `replace`, `set`, `swap`, `reverse`, `fill`, `toList`) provide exclusive in-place mutation, and `impl<'a> From<Str<'a>> for String` / `impl<'a, E: Clone> From<Slice<'a, E>> for List<E>` enable `.into()` conversions.

What is not there: contracts about every byte of a result (an invariant that every byte is from 0 to 255, which needs a `forall` in a struct invariant), comparisons other than equality, and input beyond the standard input: a returned string is printed as the struct, `String { bytes: [104, 105] }`, and `print()` (see Output) is how a string is written as text. A string literal can be written in a proof, where it is the `Str<'static>` of its bytes: `affirm s = "ab";` says what `s` is, and a function can ask for one in its input contract (`[{ affirm s = "hi"; }]`); it is proved where the validator knows the bytes (a literal, a `push` or `set` of one), not of the result of `concat`, whose bytes are only known through its promises (see below).

### Format

```tersus
line = "x = {}, name = {}, ok = {}\n".format(x, name, ok);   // x, name and ok are lent, so they are still usable
line.print();
```

`template.format(args)` is a variadic method of `String` (see Variadic functions): the template with each `{}` replaced by the text of the next argument, whose type implements the trait `Format`. Both are in `lib/std/string/string.tersus`:

```tersus
trait Format {
    fn writeTo(self: &Self, out: &mut String) -> Int writes(out) [{ }] [{ }];   // appends the text of self to out
    fn toFormattedString(self: &Self) -> String [{ }] [{ }] { ... };           // default: formats into a fresh String
};

impl String {
    fn format<..T: Format>(self: &Self, args: &..T) -> String [{ }] [{ }];
    fn formatInto<..T: Format>(self: &Self, out: &mut String, args: &..T) -> Int writes(out) [{ }] [{ }];
    fn formatPart(self: &Self, out: &mut String, from: Int, toHole: Bool) -> Int writes(out) [{ }] [{ }];
};
```

`Int` (decimal, with a `-` when it is negative, the least Int too), `Byte` (its number in decimal), `Bool` (`true` or `false`) and `String` (its bytes) implement `Format`.

- **The template is read once, left to right.** `{{` writes `{` and `}}` writes `}`. Any other brace, `{x}` included, is written as it is. Inserted text is not read again: `"{}{}".format("{}", 7)` is `{}7`.
- **A count that does not match is not an error.** A `{}` with no argument left is written as nothing, and arguments after the last `{}` are not written: `"a{}b{}c".format(1)` is `a1bc`, and `"a{}b".format(1, 2)` is `a1b`. The template is a `String` like any other, known only when the program runs, so nothing checks the count.
- **`formatInto(&mut out, args)`** formats onto the end of `out` in place and returns its new byte length, and `format` runs `formatInto` on an empty string. A type is made formattable with one method, which can format its parts into the same buffer:

  ```tersus
  struct Point { x: Int, y: Int };
  impl Format for Point {
      fn writeTo(self: &Self, out: &mut String) -> Int writes(out) { return "({}, {})".formatInto(out, self.x, self.y); };
  };
  s = "p = {}".format(Point { x: 3, y: 0 - 4 });   // "p = (3, -4)"
  ```

- **`formatPart` is a helper of `format`**: it appends the text of the template from an index up to the next `{}` and gives the index after it. A compiler library has no private functions, so it is a method of every `String`, but a program has no reason to call it.
- **No contracts.** None of these functions promises anything about the text, so `s = "ab".format(); affirm size(s) = 2;` is refused. A program that needs facts about the bytes builds the string with `concat`, `push` and `slice`.
- **`Format` comes with the string library**, which a program gets when it writes a string literal or mentions `String` (see Strings); naming `Format` does not bring it in. A program that names `Format` and does neither is refused with `unknown trait Format` (a `writeTo` names `String` in its signature, so a program with an impl has it). A program that declares a trait `Format` of its own does not get the string library, as one that declares a prelude trait does not: a literal is then refused (`a string literal needs the library String, ...`), and the program's `Format` is its own, for any type. A struct, an enum or a function named `Format` does not do this.
- **A `writeTo` of a program's own trait on `Int`, `Byte`, `Bool` or `String`** now has the library's beside it, so in a program with strings `x.writeTo(...)` on one of those is refused as ambiguous (`Int::writeTo is ambiguous, several impls define it. Call the one that is meant by its path: <Int as Format>::writeTo(...) or <Int as W>::writeTo(...)`): call it as `W::writeTo(x, ...)`.
- **Default `toFormattedString()`:** every `Format` implementation inherits `x.toFormattedString() -> String`, which allocates an empty `String`, calls `self.writeTo(&mut out)`, and returns it.
- **Not yet:** impls for lists, arrays and Boxes (with derived impls), and formatting options such as a width or a radix.

What it costs. The text is built in one buffer: each argument appends to it in place (an Int writes its digits straight into it), with no string of its own, and the buffer grows by doubling. String literals are zero-allocation `.rodata` `Str<'static>` fat pointers, so formatting with a literal template allocates only the output buffer. For the validator a call of `format` is one call with no contract to prove. Each number of arguments has one copy of `formatInto`, with two calls and a branch for each argument and no loop (the loop over the template is in `formatPart`, which is validated once as library code), and the copies for one number of arguments share a verdict whatever the types are. Validating a call with 1, 4 or 16 arguments measured under 0.2 s more than a program without one.

### Output

`writeByte(b)` writes the `Byte` `b` to the standard output, and its value is `b` (`writeByte(104)` writes an `h`: see Bytes for a number written out as a `Byte`). `s.print()` writes the bytes of a `String` and gives how many there are (it promises `return = size(s.bytes)`, so `n = "ab".print(); affirm n = 2;` validates). Both are only for what they do, so a call whose result is not used is a statement of its own:

```tersus
greeting = "Hello, ".concat("caf\u{e9}!\n");
count = greeting.print();
writeByte(10);
return count;          // writes "Hello, café!", a new line twice over, and then 14
```

A call written as a statement, `f(x);` or `v.f(x);`, is an assignment of its result to a name that no program can write; its contracts are checked as for any call. An expression that is not a call (`x + 1;`, `x;`) is not a statement. What a program writes comes first, and the value it returns after it, on a line of its own; the interpreter (`eval`) and an executable write the same bytes (the interpreter decodes them as UTF-8, so bytes that are not valid UTF-8 come out as U+FFFD there and as they are in an executable). `writeByte` is the one effect the language has: the validator knows only its value, so it does not reason about what has been written, and a program that fails (an overflow, say) does not write what it had written before in the interpreter, as it does in an executable. A program that writes and does not return ends without a new line after what it wrote in an executable, and with one in `eval`. `writeError(b)` is `writeByte(b)` on the standard error, and `s.printError()` is `s.print()` there; `run` and `eval` send it to the standard error of `tersus` and an executable to its own, so the two streams never mix (`Cli.runSourceStreams` gives the text of each). There is no way to write to a file, and no buffer type: `writeByte` stands for the system call `write(fd, ptr, n)` of step 30 of the roadmap.

### Input

`readByte()` is the next byte of the standard input, from 0 to 255, or `-1` when there is no more. The validator knows only that range, a fresh value at each call (`a = readByte(); b = readByte(); affirm a = b;` is refused), so a program tests what it relies on (`if c >= 0 { ... }`). Two functions of `String` read for you, both with a limit on the number of bytes, which is how a loop that depends on what is read still ends and what the validator proves (`size(return.bytes) <= limit`, with `limit >= 0` asked of the caller):

```tersus
line = String::readLine(100);   // up to the next new line (read and dropped), the end of the input, or 100 bytes
rest = String::read(1000);      // up to the end of the input or 1000 bytes
rest.print();
```

A function that reads, or calls one that does (`String::read`, `readLine`, and the functions of the program that call them), is not a function of its arguments: the validator does not say that two calls with the same arguments give the same value (`a = String::readLine(5); b = String::readLine(5); affirm a = b;` is refused), only what the function promises about each result, and a contract or an `affirm` may not call one (`A proof calls next, which reads the input`). A line longer than the limit is cut there and the rest is left for the next read. A loop over the bytes of the input without a limit is written with `~` (`while c >= 0 [{ ... }] ~ { ... }`), since nothing says the input ends. In an executable the input is the standard input; `tersus run` passes its own on, and `tersus eval` reads it the same way, as the program asks for it (a program that is itself read from the standard input with `-` has none left). For `readByte`/`String::read`/`readLine`, only standard input is read and a read that fails is the end of the input (filesystem, environment, and time access live in the `std::fs`, `std::env`, and `std::time` modules below).

### Arguments

`tersus run program.tersus one two` (and `eval`, and an executable that `build` made: `./program one two`) gives the program the words after its file. The prelude functions `argCount()` and `argByte(i, j)` (and `String::arg(i, limit)`) expose the low-level runtime argument bytes (0-based after the program name, returning `-1` when out of bounds, UTF-8 bytes regardless of locale). Like `readByte`, they are not known to the validator beyond their range (a count is not negative, a byte is from -1 to 255), a call of one is not the same value as another call with the same arguments, and a proof may not call one (`A proof calls argCount`):

```tersus
n = argCount();
i = 0;
while i < n [{ affirm i >= 0; affirm i <= n; }] shrinks n - i {   // it ends: the count is not negative
    String::arg(i, 1000).print();
    writeByte(10);
    i = i + 1;
};
return n;
```

The name of the program is not in `arg(i)` (use `std::env::programName()` for `argv[0]`).

### Environment and Paths (`std::env`)

Import explicitly via `import std::env { argCount, arg, args, programName, var, vars, currentDir, currentExe };`:

- **Arguments:** `argCount() -> Int` returns the count of user arguments (`argv[1..argc]`, or `0` if `argv == 0`); `arg(index: Int) -> Option<String>` returns `Option::Some` for a valid 0-based index and `Option::None` if out of bounds or NULL; `args() -> List<String>` collects `arg(0..argCount())` (stopping early on any NULL entry); `programName() -> Option<String>` returns `argv[0]` or `Option::None` if `argc <= 0` / `argv == 0`.
- **Environment variables:** `var(key: Str) -> Option<String>` looks up `key` in Linux `envp`, returning `Option::None` for empty keys, keys containing `=` or NUL (`\0`), or unset keys (no prefix aliasing). `vars() -> List<(String, String)>` returns every `KEY=VALUE` pair in `envp` split on the first `=` (skipping malformed entries with empty keys or no `=`).
- **Process paths:** `currentDir() -> Result<String, IoError>` wraps `getcwd` (retrying on `ERANGE`, doubling from 4 KiB up to 1 MiB, returning `IoErrorKind::InvalidInput` / `ENAMETOOLONG` beyond 1 MiB) and `currentExe() -> Result<String, IoError>` reads `/proc/self/exe` via `readlink` with the same growth bound.

### Time (`std::time`)

Import explicitly via `import std::time { Duration, Instant };`:

- **`Duration`** (`pub nanos: Int`, `invariant [{ affirm nanos >= 0; }]`, `Copy`, `Clone`, `Eq`, `Format`): non-negative nanosecond duration capped at `INT64_MAX` (`9223372036854775807` ns).
  - Constructors: `Duration::zero()`, `Duration::fromNanos(ns)`, `Duration::fromMicros(us)`, `Duration::fromMillis(ms)`, `Duration::fromSecs(secs)`, and `Duration::new(secs, nanos)`. Negative inputs clamp to `0`; inputs whose product or sum exceeds `INT64_MAX` saturate at `INT64_MAX` (exact boundary quotients `INT64_MAX / scale` compute exactly without premature saturation).
  - Accessors & arithmetic: `isZero()`, `asNanos()`, `asMicros()`, `asMillis()`, `asSecs()`, `subsecNanos()`, `checkedAdd`/`checkedSub` (`Option::None` on overflow/underflow), and `saturatingAdd`/`saturatingSub` (clamping to `[0, INT64_MAX]`).
- **`Instant`** (`pub secs: Int, pub nanos: Int`, `invariant [{ affirm secs >= 0; affirm nanos >= 0; affirm nanos < 1000000000; }]`, `Copy`, `Clone`, `Eq`): monotonic clock measurement backed by Linux `CLOCK_MONOTONIC` (`Instant::now()`, `Instant::{checkedAdd, saturatingAdd, checkedSub, saturatingSub, isBefore, isAtOrAfter}`, `sleep(dur)`, `sleepUntil(deadline)`; non-blocking async timers live in `std::async::timer::{sleep, sleepUntil, timeout, timeoutAt, Sleep, Timeout, Elapsed}`).
  - `checkedDurationSince(&earlier) -> Option<Duration>` returns `Option::None` if `self < earlier` and saturates elapsed differences above `INT64_MAX` ns; `durationSince(&earlier) -> Duration` clamps negative differences to `Duration::zero()`; `elapsed() -> Duration` measures `Instant::now().durationSince(self)`; `asMillis() -> Int` returns milliseconds since the monotonic epoch, saturating at `INT64_MAX`.

### Files

Files are read and written with `std::fs` (IO.md has the whole module). `readToString(path, limit)` is the file at `path` as a `String` of up to `limit` bytes, `read(path, limit)` the same as a `List<Byte>`, `metadata(path)` its `Metadata` (`size`, `fileType`, `mode`, `mtimeSec`), and `writeStr(path, s)` / `write(path, &bytes)` make the file hold those bytes and nothing else (it is made if it is not there). Each gives a `Result` whose error is an `IoError` with an `IoErrorKind` (`NotFound`, `PermissionDenied`, `InvalidInput`, ...); a `String` path is passed as `path.asStr()`:

```tersus
import std::fs { readToString, writeStr };

text = readToString("in.txt", 100000).unwrapOr(String::new());
if writeStr("out.txt", "copy of in.txt\n") is Result::Err {
    "could not write\n".printError();
};
return size(text);
```

A name is the bytes of the string. Each call copies it into a buffer of its own with a 0 after it, so calls on different threads do not share any state; a name that is empty, has a byte that is 0, or is longer than 4095 bytes is refused with `InvalidInput` rather than cut short. The functions are effectful (`~`) and not known to the validator beyond their types: a call is not the same value as another call with the same arguments, and a proof may not call one. There are no legacy byte-at-a-time file builtins (`pathByte`, `fileLoad`, `fileByte`, `storeByte`, `fileStore`) and no `String::readFile`, `String::fileSize` or `writeFile` methods; a program that used them calls `std::fs` instead (`String::readFile(p, n)` is `readToString(p, n).unwrapOr(String::new())`, and `s.writeFile(p)` is `writeStr(p, s.asStr())`).

### Linux OS Primitives (`std::os::linux`)

Import explicitly via `import std::os::linux { Memfd, SealedMemfd, raiseStackLimit };`:

- **`Memfd`** (affine, `Drop` closes fd): anonymous Linux memory-backed file created via `memfd_create(MFD_CLOEXEC [| MFD_ALLOW_SEALING])` (`Memfd::create(name: Str, sealable)`, `Memfd::fromBytes(name: Str, bytes, sealable)`, `Memfd::fromString(name: Str, text: &String, sealable)`, `Memfd::fromStr(name: Str, text: Str, sealable)`). Implements `Read`, `Write`, `Seek`, `readAt(offset, dst, maxBytes)`, `len()`, `asRawFd()`, `intoRawFd()`, `close()`, and `sealImmutable(self) -> Result<SealedMemfd, IoError>` (applies `F_SEAL_WRITE | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_SEAL` and verifies via `F_GET_SEALS`, closing the descriptor on any error).
- **`SealedMemfd`** (affine, read-only, `Drop` closes fd): immutable sealed descriptor returned by `Memfd::sealImmutable()` exposing `readAt`, `len()`, `asRawFd()` (for `execveat(AT_EMPTY_PATH)`), `intoRawFd()`, and `close()`.
- **`raiseStackLimit(minBytes: Int) -> Result<Int, IoError>`:** raises the calling process's soft `RLIMIT_STACK` via `prlimit64(0, RLIMIT_STACK, ...)` up to at least `minBytes` (clamped at `rlim_max`; `minBytes <= 0` raises soft to `rlim_max`), never lowering the current soft limit and handling unsigned `rlim64_t >= 2^63` / `RLIM64_INFINITY` (`-1`).

### Processes (`std::process` and `std::async::process`)

Import explicitly via `import std::process { Command, Stdio, Child, ChildStdin, ChildStdout, ChildStderr, Output, ExitStatus, id, exit, waitPid, tryWaitPid, setFdNonblocking, pollPipeEvents };` or asynchronously via `import std::async::process { AsyncCommand, AsyncChild, AsyncChildStdin, AsyncChildStdout, AsyncChildStderr, AsyncProcFuture };`:

- **Identity & exit:** `id() -> Int` returns the calling process PID; `exit(code: Int) -> Int` flushes stdout/stderr and terminates the calling process (all threads in its thread group).
- **`Command` & `Stdio`:** `Command::new(program: Str)` executes via `execve(2)` and `Command::fromExecFd(fd, argv0: Str)` executes an open executable descriptor (such as a sealed `memfd`) via `execveat(AT_EMPTY_PATH)`. Configure arguments (`.arg(Str)`, `.args(&List<String>)`), environment overrides (`.env(Str, Str)`), working directory (`.currentDir(Str)`), stdio streams (`Stdio::inherit()`, `Stdio::null()`, `Stdio::piped()`, `Stdio::fromRawFd(fd)`), and child `RLIMIT_STACK` (`.raiseStackLimit(Bool)`, `.stackLimit(minBytes)`). Embedded NUL bytes or negative descriptors are rejected with `IoErrorKind::InvalidInput` before `fork()`, and pre-`exec` failures (`chdir`, `execve`/`execveat`) are propagated back to the parent over a `CLOEXEC` error pipe as `IoError::fromErrno(...)`.
- **`Child`, pipes, and `Output`:** `spawn()` returns an affine `Child` (`Drop` closes un-taken pipes and non-blockingly reaps already-exited children). `takeStdin()`, `takeStdout()`, and `takeStderr()` yield affine `ChildStdin` (`Write`), `ChildStdout` (`Read`), and `ChildStderr` (`Read`) handles. `wait()`, `tryWait()`, `kill()`, `waitWithOutput()`, and `waitWithOutputBounded(maxStdout, maxStderr)` manage process completion; `output()` / `waitWithOutput()` concurrently drain stdout and stderr via `poll(2)` without pipe deadlocks, failing closed with `IoErrorKind::InvalidInput` when bounded caps are exceeded.
- **`ExitStatus`:** wraps the raw Linux `wait4(2)` status word with `success() -> Bool`, `code() -> Option<Int>` (`0..255` on normal exit), `signal() -> Option<Int>` (`1..126` on signal termination, `Option::None` for stopped/continued `0x7f` words), and `exitCodeCompat() -> Int` (`128 + signal` when signaled).
- **Async execution (`std::async::process`):** `AsyncCommand` (`spawn`, `status`, `output`, `outputBounded` + `*On<P: ThreadPool>` variants) and `AsyncChild` / `AsyncChildStdin` / `AsyncChildStdout` / `AsyncChildStderr` run blocking waits and pipe I/O on `ioThreadPool()` (or an explicit `ThreadPool`).

### Lists In Native Code

A `List<T>` is checked, validated and interpreted with the logical list model.
Native lowering uses the same bare `List` identity and the physical layout
owned by `lib/std/core/types.tersus`:

```tersus
struct List<T> {
    addr: Addr<T>,
    len: Int,
    cap: Int,
    ghost blk: Block<T>,
} invariant [{
    affirm base(blk) = addr; affirm whole(blk); affirm cap(blk) = cap; affirm count(blk) = len; affirm len >= 0; affirm len <= cap;
    affirm forall j in 0..len: filled(blk, j) = true; affirm forall j in len..cap: filled(blk, j) = false;
}];
```

`lib/std/core/types.tersus` owns the `List<T, A>` (`@lang("list_literal") @model(sequence)`) and `Box<T, A>` (`@lang("box") @model(box)`) structs, their physical `Addr`/`Block` invariants, and their `Drop` impls; `lib/std/core/storage.tersus` (`std::core::storage`) provides the `@model(...)` storage helper functions. List literals and container operations lower directly during elaboration to calls of those `@model(...)` functions (there are no separate `std::lists`/`std::box` modules or late `MirLists` pass). `std::core` compiles through the same pipeline as every other module, while `./tersus validate-self` physically verifies `std::core` storage against its `Addr`/`Block` invariants and callers validate against the abstract sequence/box model through `lib/mir/encode/` (see [MIR.md](MIR.md)).

- **List operations.** `size` reads `len`; `get`, `first` and `last` read the
  element in place. Construction, push, set and pop call `listNew`,
  `listPush`, `listSet` and `listPop`, except that a non-empty literal of
  numbers, Booleans or bytes (a string literal's among them) is copied from a
  constant array into an allocation of its own size. Set and pop drop the removed element;
  a full push grows the allocation with `Addr::resize`. The List Drop impl
  frees its live elements and allocation. Clones have independent storage.
- **Box operations.** A scalar `Box<T>` has one runtime field, `addr`;
  `Box::new` and `Box::unbox` (`@model(boxNew)` / `@model(boxUnbox)` on `Box<T, A>` in `std::core::types`) allocate and take its value. Its Drop impl drops the
  value and frees the slot. A Box of an array uses List storage:
  `BoxSlice::filled` and `BoxSlice::empty` delegate to `List` storage, and
  boxing/unboxing an inline array moves its elements into/out of that storage.
- **Names and linking.** Normal user compilation reserves `List`, `Box` and
  the native helper function names. Native linking also refuses a user/helper
  function collision, even if the body was copied exactly. Repeated copies of
  a helper unit deduplicate only with the same unit identity and contents.
- **Unchanged.** Runtime List fields remain `addr`, `len`, `cap` in that
  order; Box has only `addr` after erasure. Printing, equality, cloning,
  ownership, ABI and MIR wire representation retain their existing behavior.
  No storage means no helper units are linked. `tersus owned <file>` shows
  the resulting calls, moves and drops.

### Structs with sizes

A struct can have sizes too: `struct Packet<n>` is a struct for each size, and a type gives them, as `Packet<4>`. A field can use the size, or hold another struct of the same size:

```tersus
struct Packet<n> {
    id: Int,
    body: Array<Int, n>,
};

struct Frame<n> {
    kind: Int,
    packet: Packet<n>,
};

fn total<m>(p: Packet<m>) -> Int {
    sum = p.id;
    i = 0;
    while i < m [{ affirm i >= 0; affirm i <= m; }] shrinks m - i {
        sum = sum + get(p.body, i);
        i = i + 1;
    };
    return sum;
};

a = Packet<3> { id: 7, body: #[1, 2, 3] };
return total(a) + total(Packet<1> { id: 1, body: #[10] });   // 13 + 11
```

- **Each size is a type of its own.** `Packet<3>` and `Packet<2>` cannot be compared or given for each other (`argument 1 of first: expected Packet<3>, got Packet<2>`). The sizes are written in a type and in a literal (`Packet<3> { ... }`, `Packet<m> { ... }` in a function that has the size `m`), as many as the declaration has, each a number or a size of the function. A struct with sizes written with none (`fn f(p: Packet)`) or with `?` is an error.
- **A function with sizes takes any of them.** `fn total<m>(p: Packet<m>)` is called with a `Packet<3>` and its `m` is 3, as it is for an array; the size is decided by the arguments.
- **It is an ordinary struct otherwise**: held inline (a `Packet<4>` is the words of its fields), read with `.`, updated with `..base`, held in a `Box` or a list, compared, and printed as `Packet { id: 7, body: [1, 2, 3] }`. A struct with sizes may hold itself in a `Box` (`next: Box<L<n>>`), not by value.
- **What it cannot be yet**: methods and traits for a concrete size specialization (`impl Packet<4>`), and unsized fields (use `BoxSlice<T>` for a runtime-sized heap buffer). Both structs and enums take type and size parameters (`struct Packet<T, n>`, `enum Fixed<T, n>`).
- **How it is made.** A struct with sizes is declared once and is a struct of its own, named by the sizes (`Packet<4>`), for each list that the program uses: the checker makes it the first time the name is looked at, the lowering declares the ones the program mentions (`completeInstances`), and a function with sizes is made for each size by `MirMono`, which renames the structs it uses with the sizes put in. The executor treats `Packet<n>` and `Packet<3>` as the one struct `Packet`.

See `examples/sized_structs.tersus`.

### Elements that own something

An element can be a list, a struct, an enum, a `Box`, or an array of those. An array that holds one owns it as a struct owns its fields: it is moved with the array, cloned with it (a clone shares nothing with the original), and freed with it, and replacing an element frees the one it held. An array of such elements is not Copy, and its elements have to be Clone to make an array of copies of one.

```tersus
a = array(3, push([], 1));            // Array<List<Int>, 3>: three lists, each [1]
a = set(a, 1, push(push([], 2), 3));  // the second is replaced, and the list it held is freed
l = clone(get(a, 0));                 // a copy of the first (the element itself stays in a)
l = push(l, 9);                       // does not change a
return a;                             // [[1], [2, 3], [1]]
```

- **`array(n, x)` copies `x` into each slot** (a list or a struct that owns one is cloned `n` times, so it has to be Clone); `set(a, i, x)` takes `x`. `get`, `first` and `last` read the element in place, as for a list, and `clone(get(a, i))` is a copy of it. Equality (with the elements' Eq) and printing go through the elements.
- **A literal is for Int, Bool and arrays of them**: `#[[1], [2]]` is an error (make the array with `array(n, x)` and `set`), since a literal is a constant that is written out.
- **Not a function**: an array of functions is an error.
- **Frame limit.** The 8192 words an array held in a frame can have are counted in words of the elements (`Array<P, 3000>` for a struct of 3 words takes 9000).
- **On the heap.** `BoxSlice::filled(n, x)` and `BoxSlice<T>` hold elements of any of these types too and free them when dropped.

## Custom Allocators And Regions

Custom allocators and region types let code parameterize allocation by a region (`a: Alloc`) and scope local allocators with `with` blocks (`ALLOCATORS.md`).

- **Traits and standard allocators**: `Allocator`, `BulkFree: Allocator`, and `System` are in the prelude (`lib/std/core/ownership.tersus`). `import std::alloc { Arena, ArenaMark, LocalHeap, Pool, StatsAlloc, Checked, Fixed, trimHeap, liveSlabBytes };` provides:
  - `Arena`: bump allocator over OS pages with geometric chunk growth (`Arena::new(bytes)`, `Arena::withChunkSize(initial, maxChunk)`, `Arena::unbounded()`, `ar.reset()` via `&mut Self`, `ar.used()`, `ar.capacity()`, `ar.mark()` / `ar.rewind(mark)`), implementing `Allocator`, `BulkFree`, and `Drop`.
  - `LocalHeap`: single-threaded lock-free 39-class slab allocator (16 B–16 KiB slabs plus direct OS pages for larger blocks; `LocalHeap::new()`, `lh.liveCount()`, `lh.liveBytes()`, `lh.mappedBytes()`), implementing `Allocator` and `Drop`.
  - `Pool`: fixed-slot O(1) free-list slab allocator (`Pool::new(slotBytes, slabBytes)`, `pl.slotSize()`, `pl.liveCount()`, `pl.overflowCount()`), with direct `pageFree` overflow for oversized allocations, implementing `Allocator` and `Drop`.
  - `StatsAlloc`: instrumented wrapper over the system allocator (`StatsAlloc::new()`, `st.allocCount()`, `st.resizeCount()`, `st.freeCount()`, `st.liveCount()`, `st.liveBytes()`, `st.peakBytes()`, `st.totalAllocated()`, `st.resetCounters()`), implementing `Allocator` and `Drop`.
  - `Checked`: per-allocation checking allocator (`Checked::new()`, `ck.liveCount()`, `ck.liveBytes()`), implementing `Allocator` and `Drop` (fails on drop if allocations remain live).
  - `Fixed<cap>`: zero-syscall bump allocator over an inline `Array<Int, cap>` (`Fixed::fromArray(array(64, 0))`, `fx.used()`, `fx.remaining()`, `fx.canAllocBytes(bytes)`, `fx.reset()`), implementing `Allocator` and `BulkFree`.
  - `System`: zero-sized global allocator; erased to direct `Addr::alloc`/`Addr::resize`/`Addr::free` during monomorphization (backed by 43 homogeneous per-class slabs covering 16 B–1 MiB with O(1) automatic `munmap` past a bounded warm reserve, plus direct `mmap`/`munmap` for >1 MiB blocks). `trimHeap()` unmaps all globally cached warm empty slabs back to the OS (exiting threads also flush their per-thread caches via `allocThreadExit`), and `liveSlabBytes()` reports total OS-mapped bytes currently held in pooled `System` slabs.
- **Region parameters and implicit regions**: built-in `List<T, a: Alloc>` and `Box<T, a: Alloc>` (and any struct or enum containing them, such as `String`, `HashMap`, `HashSet`, or user records) carry an implicit region parameter when a region is omitted. Functions that mention a region-bearing type receive an implicit context region (`ctx`), while top-level code defaults to `System`. Inside `with ar { ... }`, list literals, string literals, `Box::new`, `clone`, and calls to region-polymorphic functions allocate in `ar`. Explicit region parameters (`a: Alloc`) can still be written on types and functions (`struct Slab<T, a: Alloc> { ... }`, `fn makeSlab<a: Alloc>(...) -> Slab<Int, a>`). Borrows (`&T`) accept any region of `T`; `&mut T` preserves region identity. Inside a region-polymorphic function, `a.alloc(n)`, `a.resize(p, n, b)`, and `a.free(p, b)` dispatch to the specialized allocator kind (`&K` handle threaded automatically by `MirMono`; erased for `System`).
- **The `with` block**: `with ar { ... }` lends `ar` immutably for the block and introduces a fresh scoped region named `ar`. Values whose type mentions `ar` (including `Block<T, ar>`) cannot escape via `return`, assignment to an outer variable, or use after the block, and are dropped on every exit. `with System { ... }` switches the context back to `System`.
- **Permission helpers & CLI**: `Block::assumeResized(b, q, n)` and `Block::retire(b)` support custom `Allocator` implementations; `tersus sig <file> <function>` prints a function's elaborated signature including its region parameters.

## Current Limitations

- Variadic functions (see Variadic functions): a contract or a validation statement cannot forward the pack (`forwarding args in a contract or a validation statement is not supported yet`), a growth of a fixed type is refused even in a recursion whose pack shrinks, and a function with a pack is not a value.
- Equality (see Equality): `Eq::eq` cannot be called by name on a Box of an array of no size (`=` can), the impl that compares the fields cannot compare a type that holds itself through a list of lists or through another type (that would be two functions that call each other, which no function can do), and the validator proves `return = (self = other)` from branches that return `true` and `false`, not from a `return` of another comparison (`return self.x = other.x && ...`).
- No `break` or `continue`. `for` goes through a range or the elements of a list, not by a step other than `1` or backwards.
- Termination is checked for loops and for a function that calls itself, but only for a single `shrinks` value: an integer that counts to a bound, or a struct or enum value that loses a field (or is an element of a list it held) at each step. Nothing else is a variant: not a lexicographic pair of integers, and not the length of a list that shrinks (`size(l)` is an integer that can be used, but one that shrinks only if the program says so). The intended direction is a termination proof written out with `affirm`s, of which `shrinks` is the sugar (see Termination). A program that cannot show termination is declared `~`, can loop forever, and `run` will not return. Validation does not hang on this: it never runs a function of the program (see Function Contracts).
- A condition is one relation or boolean: there is no `&&` or `||`, so a guard with several parts is nested `if`s or sequential early returns (see `parse` in `examples/packet_parser.tersus`). The intended form is short-circuit sugar for nested `if`s, with a boolean value that a proof can mention left out.
- The recursion of a function over a tree whose children are in a list (`enum Type { TFn { args: List<Type>, ret: Box<Type> } }`) cannot say that it ends: `shrinks` knows a field or a part of a field to be smaller, not an element of a list, so a function that goes through the elements and calls itself on each is declared `~` (`printType` in `lib/data/codec/codec.tersus`). A function that recurses on a position in a list of tokens can (`shrinks size(ts) - pos`, as `typeAt` does there).
- The proof of a function that puts text together carries the facts of every `concat` it calls (the size and the bytes of each result), and the time to validate it grows quickly with the number of them: ten in a chain took about thirty seconds. A function can add a method to `String` that says nothing of its result (`impl String { fn then(self: Self, other: &String) -> Self [{ }] [{ }] { return self.concat(other); }; }`, as `lib/mir/emit/emit.tersus` does) when it does not need the facts.
- A local variable cannot have the name of a generic function of the program: `fn done<T>(...)` and then `done = 1;` in another function is accepted by the checker and the validator, and the native build fails (`Ownership failed: ... names the function done, which is not there`).
- An empty list passed directly to a generic call still needs enough context to determine its element type. Use `let fields: List<Field> = [];` when that context is absent, then pass `fields`; a function with an explicit `List<Field>` result can return `[]` too.
- `Array<T, N>` is a second sequence type beside `List<T>`: an array is held inline with its size in the type (or on the heap, in a Box), and `h = size;` is the function for lists, so `h` cannot be applied to an array. An array literal holds literals only (`#[1, 2]`); an array of variables is made with `array` and `set`. A list is what `push` makes, and in native code it is made of an array (see Lists In Native Code).
- Strings are a library struct of bytes (see Strings); there are no floats or interpolation. Lists accept arbitrary expressions of one element type; array literals remain literal-only.
- Arithmetic is linear (see Arithmetic): comparisons, sums and differences, multiples by a known constant and division by a known constant. A product of two unknowns, and a division by an unknown, are evaluated when their operands are known, but otherwise opaque. `x / c` is rounded down, so `x / c * c = x` is not known.
- The size of a list is known for a literal, after `push` and `set`, and after a loop that grows it by a constant amount per iteration of a counter (see Inferred invariants). A list that a loop builds in a way that is not a constant per iteration needs its size in the invariant.
- `rewrite refl` adds a substituted copy of every fact, so it gets slow as the number of known facts grows (inside a loop body it took over a minute in one list-building program). `affirm` and loop invariants do not need it, so use it sparingly and on a context that is not large.
- `forall` is only used at the elements a program reads with `get`; a body without a `get(l, j)` is never instantiated, and there is no `exists`. When a proof needs an element the program does not read, mention it in an `affirm` (see How Validation Works).
- Addresses (see Addresses and permissions): no ghost collections of permissions, no permissions finer than a slot and no address of a local (POINTERS.md, Order of work and Decisions). A fact that has a `forall` (a slot of a block that is filled, say) is not kept where two paths meet: a function that changes a block in one branch of an `if` returns in that branch, as `push` of the `Vec` in `examples/addresses.tersus` does.
- Drops (see Drops): only a type that holds a permission has one. The ownership pass drops a local only where the flow of the program leaves it holding a value, under a flag local where the paths differ, so a value that was moved out is not dropped; and the drop of a value whose bytes are all 0 (a part of it was taken out) is not run either.
- Branching expressions and value blocks are runtime code, not proof terms; a `define` or termination measure cannot contain their control flow. Pattern alternatives, field shorthand and wildcard/default arms are not supported.
- No block comments; only `//` line comments.
- The body of a named function is evaluated with its argument bindings, the standard library, and the top-level functions defined before them. It does not capture other variables (a closure expression does: see Closures), a function can call itself and the other functions defined at the top of the program, and a function name can be defined only once.
- Traits are checked and called, not used as types: a function over "any type that implements `Measure`" is a function with a bound (see Bounded types), made for each type it is called with, so `Measure::size(x)` is `Type::size(x)` for the type of `x`, decided when the program is checked. Impls are for structs and enums, and for a list, a Box, an array, `Int`, `Byte` and `Bool`, with no default bodies, no associated types or constants, and the contracts of a trait speak of `Self` only through the functions of the trait. A trait does not say whether its functions end, so a generic function over a trait would have to assume the worst, which is why generics are not in this step.
- The CLI has no REPL. A standalone file, or `-` on standard input, can import configured external roots; without root inputs it remains one source-only program. A file inside a package (see Modules) is compiled with the modules it imports and linked into one program, and every command (`check`, `eval`, `mir`, `owned`, `llvm`, `build`, `run`, `assumptions`) works on that linked program.
- A plain `fn` call cannot use an input or output contract from a named target. Use an explicitly contracted function type when the caller needs those facts (see [Function values](#function-values)).
- Source files are read as UTF-8 whatever the locale is (and `tersus` prints in UTF-8), so a program with a letter that is not ASCII in a name loads under any locale.
- A program has no input or output: it computes and returns one value, which `run` and an executable print.
- A copy is made only where the program writes `clone`, with these exceptions that are costs and not meanings: native code copies a part that is only read when what it was read from changes first, and a `for` loop over a variable that is used again after it. Recursion that is very deep, or a recursive value that is very long to free or copy, can overflow the stack of the process (see the roadmap in `README.md`).
- A function with no bounds copies no value of a type parameter: `clone` of one, and `array(n, x)` of one, need the parameter bounded by `Clone` (or `Copy`), which makes the function one that is made for each list of types it is called with (see Type parameters). A function nested in another cannot have bounds, so it cannot clone a value of a type parameter at all.
- Named lifetime parameters (`'a`, `'b`, `'static`), named mutable borrows (`&'a mut T`), and outlives bounds (`'a: 'b`, `T: 'a`, `T: 'static`) are supported on functions, structs, enums, traits, trait methods, impls, and lending Generic Associated Types (`type Item<'a> where Self: 'a;`; see `REFERENCES.md` § Named Lifetimes and § Associated Types, GATs, and Lending GATs). Proof-gated lifetime rebinding (`affirm 'a: 'b;` and `affirm T: 'a;` in blocks and function/trait `requires` preconditions; a statement assertion holds only for the rest of its own block, `if` branch, `match` arm, or `let ... else` failure block, and `affirm S: 'static;` for a concrete type `S` is discharged statically only when `S` holds no borrowed reference, otherwise the validator must prove it; `expr as &'b T` / `expr as &'b _` / `expr as &'b mut T` / `expr as &'b mut _` / `expr as 'b` / `expr as PairView<'c, 'd>`, and `affirm live(r);` call witnesses) is checked by the validator with zero runtime cost. Lifetimes are erased before codegen; `'static` mutable references (`&'static mut T`) are refused.

## Dynamic Types (`DynRef<'a, trait I>`, `DynRefMut<'a, trait I>`, and `DynBox<trait I>`)

`DynRef<'a, trait I>`, `DynRefMut<'a, trait I>`, and `DynBox<trait I>` are ordinary 16-byte standard-library structs in `std::dyn::dyn` (imported via `import std::dyn { DynRef, DynRefMut, DynBox };`; `VTable`, `SharedWitness`, `ExclusiveWitness`, and `OwnedWitness` are internal implementation types in the same module). Ordinary `&T`, `&mut T`, and `Box<T>` remain thin 8-byte pointers with zero compiler-magic wide pointers and zero trait opt-ins:

- **Borrowed shared erasure (`DynRef::borrow`):** `let d: DynRef<Shape> = DynRef::borrow(&s);` erases a shared reference `&T` into a `Copy` `DynRef<'a, Shape>` backed by a static `VTable<Shape>` and a ghost `SharedWitness<'a, VTable<Shape>>` preserving borrow lifetime and aliasing invariants. Default trait methods, generic struct/enum impls, and blanket impls automatically synthesize verified monomorphic slot thunks when needed. Expected-type inference seeds `DynRef::borrow(...)` and `DynRefMut::borrow(...)` from `let` annotations, function/method arguments, struct/enum fields, returns, list/tuple literals, `if`/`else`, and block expressions. A declared parameter or field type seeds only when its interface names none of the callee's or constructor's own uninstantiated parameters (`H { r: DynRef::borrow(&s) }` for `struct H<'a, T> { r: DynRef<'a, Conv<T>> }` needs an annotation; `H<Int> { ... }` or a caller-scoped `T` seeds); passing `&T` directly where `DynRef<I>` is expected is rejected because dynamic dispatch is always explicit.
- **Borrowed exclusive erasure (`DynRefMut::borrow`, `asRef`, `reborrow`):**
  - `let m: DynRefMut<Counter> = DynRefMut::borrow(&mut x);` erases an exclusive reference `&mut T` into a non-`Copy`, non-`Clone`, `@notSend` `DynRefMut<'a, Counter>` backed by the same canonical `VTable<Counter>` and a move-only ghost `ExclusiveWitness<'a, VTable<Counter>>` (`@erasedBorrow`, `needsDrop = false`).
  - `m.asRef()` borrows a shared `DynRef<I>` tied to `m` (`from self`), preserving `witnessType` and `witnessState`. `m.reborrow()` creates a shorter-lived `DynRefMut<I>` (`from self`) so callers can pass a mutable view to a helper without moving `m`.
  - Functions taking by-value `DynRefMut<I>` parameters may name them in `writes(a)` and `old(a)` (field-level `writes(a.f)` is rejected). `writes(...)` enforces every incoming origin of the mutated view — rejecting writes through another parameter `b`, reassigned `a = b; a.inc()`, or branched `if c { a } else { b }`.
- **Owned heap erasure (`DynBox::new`, `DynBox::fromBox`, `DynBox::asRef`, `DynBox::asMut`, `Drop`):**
  - `let b: DynBox<Shape> = DynBox::new(val);` allocates `val` once in `System` and erases it into a `DynBox<Shape>` carrying a ghost linear `OwnedWitness<VTable<Shape>>`. `DynBox::fromBox(bx)` moves an existing `Box<T, System>` directly with zero extra allocation or clone.
  - Payload admission requires a concrete, deeply `NoRef`, `System`-only type `T` (borrowed payloads and non-`System` arena/custom allocator regions are rejected).
  - `b.asRef()` borrows a `DynRef<I>` and `b.asMut()` mutably borrows a `DynRefMut<I>`, both tied to `b`'s lifetime (`from self`) and preserving `witnessType` and `witnessState`. Both shared (`self: &Self`) and mutable (`self: &mut Self`) trait methods (direct and inherited) forward directly on `DynBox<I>` (mutable methods require owned or `&mut DynBox<I>`, rejecting shared `&DynBox<I>`).
  - `impl<trait I> Drop for DynBox<I>` dispatches through the vtable's `drop_fn` slot (`intrinsic::dynDropOwned`) to run the concrete payload's nested `Drop` destructor and free its `System` allocation (including zero-sized payloads). Indirect recursion cycles through `DynBox` destructors or mutable trait methods are rejected by termination checking.
- **Method dispatch, shared returned loans, receiver-dependent contracts & trait hierarchies:**
  - Calling `d.method(args...)`, `m.method(args...)`, or `b.method(args...)` checks wrapper methods first, then direct methods on `I`, then transitive supertraits (from both `trait Sub: Sup` and `where Self: Sup`, including parameterized and associated-type supertraits). Reaching the same declaring trait along multiple diamond paths is unambiguous; distinct declaring supertraits with the same method name are rejected with a diagnostic directing the caller to upcast first. The supertrait search covers at most 256 interfaces and 16 levels; a method call or upcast whose search the limit cuts short is refused (`cannot resolve this DynRef method or upcast: the supertraits of I exceed the search limit ...`) rather than resolved against the part it saw.
  - Shared methods returning `&Elem from self` (where `Elem` is ref-free, e.g. `Sequence::getRef`) attach the receiver's shared loan via `intrinsic::dynAttachSharedLoan`, preventing mutation while the returned `&Elem` is live and preventing dangling returns.
  - Logical state versioning (`witnessState(w) -> Int`) enables receiver-dependent contracts over pure/ghost trait queries (such as `Sequence::size`, `Sequence::atSpec`, `Growable::push`, and user trait queries using `old(...)`). Mutable trait calls advance `witnessState` to a fresh state while preserving `(witnessAddr, witnessTable, witnessType)`, automatically invalidating stale payload facts across mutations while establishing the method's postconditions (including `old(...)`).
- **Supertrait upcasting (`From` / `Into`):** `DynRef<'a, Sub>` -> `DynRef<'a, Sup>`, `DynRefMut<'a, Sub>` -> `DynRefMut<'a, Sup>`, and `DynBox<Sub>` -> `DynBox<Sup>` convert zero-allocation whenever `Sub` implies `Sup` with matching supertrait vtable layout, via `.into()`, `From::from(...)`, `DynRef::from(...)` / `DynRefMut::from(...)` / `DynBox::from(...)`, and generic `From` / `Into` bounds (`U: From<T>`, `T: Into<...>`). `DynRef` and `DynRefMut` preserve their original borrow loan, lifetime `'a`, `witnessType`, and `witnessState`; `DynBox` transfers unique ownership (dissolving the source owner with zero double-drop). Downcasts, unrelated trait conversions, and upcasting a borrowed `&DynRefMut` via `.into()` are rejected.
- **Proof-gated concrete casting (`is` / `as`):**
  - Proof query `witnessType(w) -> Int` tracks the concrete erased payload across `DynRef::borrow`, `DynRefMut::borrow`, `DynRefMut::asRef`, `DynRefMut::reborrow`, `DynBox::new`, `DynBox::fromBox`, `DynBox::asRef`, `DynBox::asMut`, and concrete `From`/`Into` supertrait upcasts. In proofs (`affirm`, contracts, struct invariants), `x is T` elaborates to `witnessType(x.loan/owner) = tag(T)`.
  - Runtime `x is T` compares `x.table` against canonical, address-significant, non-mergeable `VTable<T, I>` globals (1 pointer comparison for `DynBox`, 2 for `DynRef` and `DynRefMut` so both `borrow` and `DynBox::asRef`/`asMut` match) and establishes `(return => x is T) && (!return => !(x is T))`.
  - `x as T` requires proof that `x is T` and emits no runtime branch. A `DynRef<'a, I>` yields `&'a T`. A mutable cast reborrows the view: `&'view mut DynRefMut<'loan, I>` yields `&'view mut T`, not a reference that lasts for the whole payload loan. A local or temporary view yields a scoped borrow. The cast enforces `writes(...)` and rejects shared `&DynRefMut`. Casting an owned `DynBox<I>` transfers its allocation to `Box<T, System>` without running `DynBox::drop`. Both `is` and `as` require `T` to be concrete, deeply `NoRef`, `System`-only, droppable, and to implement `I`.
