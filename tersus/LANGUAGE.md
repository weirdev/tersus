# Tersus Language Guide

Tersus is an imperative language for writing computations alongside proofs. Its validator, itself written in Tersus, checks contracts, assertions, invariants and termination. For a hands-on introduction, see [Writing Tersus programs and proofs](WRITING_TERSUS.md). Run the marked examples in this guide with `./tersus test LANGUAGE.md`.

This guide describes the implementation in this package. Production source and module files are parsed in-process by the native Tersus parser (`lib/parser/syntax/`) inside the unified freestanding `tersus` binary, which cold-builds with `clang` from the two verified seeds (`bootstrap/tersus.sha256` for `tersus.ll` and `bootstrap/runtime.sha256` for `runtime.ll`, see `bootstrap/build.sh`). Native tool failures are errors, not a parser fallback; there is no Haskell grammar backend or interpreted parser mode. Parser diagnostics retain the Tersus parser's wording. Runnable programs are in [`examples/`](examples/README.md).

The parser bootstrap uses the embedded `parser` package and its shared
`data::codec` / `data::ast` imports, including generated Unicode predicates.
Imported constructors are seeded under their source spellings; canonical
identities retain their declaring package, including enum arms reached through
aliases. Imports do not make unrelated sibling declarations visible.

## Program Shape

A program is a block of statements separated by semicolons. The final semicolon is optional, and repeated semicolons are accepted.

```tersus test:check-pass
x = [3, 6, 9, 12];
y = size(x);
affirm y = 4;
```

Whitespace can be spaces, tabs, or newlines. Identifiers start with a Unicode letter and continue with Unicode letters or ASCII digits. Accented and CJK names are valid; emoji, combining marks and underscores are not identifier characters. The native parser uses generated Unicode predicates for letters and uppercase type parameters.

## Tests in source files

A test belongs to the file that declares it, so it can inspect a private field without making it public. Start with these declarations:

```tersus test:check-pass
struct Counter { value: Int };
fn increment(n: Int) -> Int
    [{ affirm n < 9223372036854775807; }]
    [{ affirm return = n + 1; }]
{
    return n + 1;
};
```

Append these test fragments to the same `.tersus` file. Named tests cannot be nested in a Markdown doctest. Run `./tersus test tests/unit/counter.tersus` for the [complete example](tests/unit/counter.tersus).

```text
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

```text
fn  let  if  else  match  while  for  in  return  break  continue
struct  enum  trait  impl  import  as  is  true  false  Self
move  mut  ghost  linear  extern  builtin  axiom  proof
affirm  assume  rewrite  define  forall  invariant  shrinks
pub  pred  where  async  await  type  const
```

- `Self` is valid as a type/constructor path head inside `impl` and `trait` blocks; `return` is valid in postconditions; lowercase keywords may still appear as logical module path segments in `import` declarations.
- Clause words `from`, `writes`, and `old` remain contextual identifiers so they can continue to be used as ordinary names outside their clause positions.

## Declaration Attributes

Any top-level declaration (`struct`, `enum`, `trait`, `impl`, `fn`, `extern fn`, `builtin fn`, `ghost` declarations, `linear` declarations, `axiom`, `proof`, `pred`, with optional `pub`) or method inside an `impl` block may be preceded by one or more stacked attributes:

```tersus test:check-pass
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
- Struct lang items: `@lang("range")` (`Range`), `@lang("list_literal")` (`List`), `@lang("box")` (`Box`), `@lang("string_literal")` (`String`, must be a non-generic struct with a single `List<Byte>` field; an owned string literal can elaborate to it; a borrowed literal has type `Str<'static>`), `@lang("context")` (`Context`), `@lang("system_allocator")` (`System`), `@lang("thread")` (`Thread`), `@lang("os_thread")` (`OsThread`), `@lang("raw_cell")` (`RawCell`), `@lang("cell_perm")` (`CellPerm`), `@lang("dyn_shared_witness")` (zero-field ghost witness struct `<'a, V>` with no invariant, used by `intrinsic::dynSharedErase` and `intrinsic::dynCheckShared`).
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

```tersus test:check-pass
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

Files name each other with a logical import before any declaration. These alternative import fragments use the [modules example package](examples/modules/app/main.tersus), not standalone source:

```text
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
- `std::ops`: `Sequence`, `Growable`, `getClone`, `Hash`, `hashCombine`, `Range`
- `std::slice`: `BoxSlice`, `Slice`, `SliceMut`, `SliceSplit`, `Iter`, `Cow`, `sortListBy`, `sortByInPlace`, `sortStringsInPlace`, `sortIntsInPlace`
- `std::string`: `String`, `Str`, `Format`, `Lines`, `Split`, `CowStr`
- `std::map`: `HashMap`, `hashMapForEach`, `hashMapFold`, `hashMapRetainIf`
- `std::set`: `HashSet`, `hashSetForEach`, `hashSetFold`, `hashSetRetainIf`
- `std::thread`: `Thread`, `ReadSlice`
- `std::future`: `Future`

Ordinary import resolution, visibility, and ambiguity apply: declaring a top-level type, trait, or function with a listed prelude name in a file without `noPrelude = true;` is an ordinary ambiguity error (rename it or disable the prelude and import explicitly); inner lexical shadowing (parameters and local variables) is unchanged. Non-prelude `std` internals (such as `Entry`, `listNew`, or storage implementation module `std::core::storage`), opt-in collection and iteration modules (`std::bitset::BitSet` — carrying a zero-cost erased `BitModel` ghost bit model with `has`/`capBits`/`wordCount`/`wordAt`/`modelCount` spec accessors and zero-assumption struct invariants and contracts for `new`, `withCapacity`, `size`, `isEmpty`, `contains`, `insert`, `remove`, `clear`, `unionWith`, `intersectWith`, `differenceWith`, `isSubset`, `toList`, `Clone`, and `Eq`, `std::multimap::MultiMap`, `std::interner::Interner`, `std::iter`: `FiniteIterator`, `CountUp`, `countUp`, `Map`, `Filter`, `FilterMap`, `Take`, `Skip`, `Enumerate`, `Zip`, `Chain`), and opt-in concurrency/OS modules (`std::atomic`: `AtomicU32`, `AtomicInt`, `AtomicBool`, `Ordering`, `CmpXchg`, `fence`, `spinHint` (plus built-in `atomic_invariant` declarations with `[monotonic] step` relations, rely-stable `observe`/`loadAfter`, and atomic operations called directly on the handle for zero-assumption lock-free `Block<T>` ownership transfer); `std::sys::linux`: Linux x86-64 syscalls including `sysFutexWait`, `sysFutexWaitTimeout`, `sysFutexWakeOne`, `sysFutexWakeAll`, `sysSchedYield`, `sysReadlink`, `sysClockGettime`, `sysDup2`, `sysChdir`, `sysPipe2`, `sysPoll`, `sysWait4`, `sysKill`, `sysPrlimit64`, `sysExecve`, `sysExecveat`; `std::env`: `argCount`, `arg`, `args`, `programName`, `var`, `vars`, `currentDir`, `currentExe`; `std::time`: `Duration`, `Instant`; `std::os::linux`: `Memfd`, `SealedMemfd`, `raiseStackLimit`; `std::process`: `Command`, `Stdio`, `Child`, `ChildStdin`, `ChildStdout`, `ChildStderr`, `Output`, `ExitStatus`, `id`, `exit`, `waitPid`, `tryWaitPid`, `setFdNonblocking`, `pollPipeEvents`; `std::async::process`: `AsyncCommand`, `AsyncChild`, `AsyncChildStdin`, `AsyncChildStdout`, `AsyncChildStderr`, `AsyncProcFuture`; `std::sync::park`: `WaitBackend::LinuxFutex` and pure-LLVM `WaitBackend::PortableSpin`; `std::sync::locks`: `Mutex<T>`, linear `MutexToken`/`TryMutexToken`, `@sharesInner RwLock<T>`, linear `ReadToken`/`WriteToken`, `CondVar`, `@sharesInner OnceCell<T>`, and unboxed `LazyLock<T, F>` (backed by `OnceCell<T>` + private `MutexCore<Option<F>>` with `new`/`withBackend`/`isInitialized`/`withRef`/`get`/`intoInner`: runs `F` at most once outside locks, publishes `state = 2` via Release–Acquire before reading/cloning, rejects `!Sync` `T` across threads via `OnceCell`'s `@sharesInner` while allowing owned `!Sync` captures in `F` when moved across `Thread::spawn`, and rejects `@notSend` captures in `T` or `F`); `std::sync::ordered`: lock-ordered `OrderedMutex<T>` (backed by `MutexCore<T>`, supporting any `T` — no `Copy` bound — with `set`/`replace`/`withGuard`/`get`/`intoInner`), `@sharesInner OrderedRwLock<T>` (backed by `RwCore<T>`, supporting any `T` with `withReadGuard`/`withWriteGuard`/`writeSet`/`writeReplace`/`readGet`/`writeGet`/`intoInner` and rejecting `!Sync` `T` across threads), live-guard trap checks on `Drop`/`intoInner` and `stateAddr` checks on `unlock`/`readUnlock`/`writeUnlock` and guard accessors, linear `OrderedMutexGuard<T>`/`OrderedReadGuard<T>`/`OrderedWriteGuard<T>`, and zero-cost `ghost linear struct Held`; `std::sync::obligations`: wait-ordered `@sharesInner OblOneshot<T>` (backed by `RwCore<OnceValue<T>>` + `AtomicU32`, non-`Copy` `T`, terminating `send`, `recv`/`withRecv`) / `OblCondVar` with zero-cost linear `MustSend<T>`, `MustSignal`, and `OblDebt`; `std::sync::channel`: cross-thread `Oneshot<T>` with independent linear `OneshotTx<T>::send(self, value)` (backed by `atomic_invariant shared OneshotSlot<T>` + `Arc<AtomicU32>`) and bounded MPMC `MpmcChannel<T>` / `Channel<T>` (backed by a single refcounted `atomic_invariant shared MpmcRing<T>` with O(1) zero-alloc `share()`); `std::async`: `block` (`ParkerSlot`, pooled `Parker`, and parking `blockOn`), `waiter` (`WaitQueue`, `&self` `WaitList`), `combinators` (`yieldNow`, `join2`, `select2`, `Either`), `locks` (`Arc`-backed `AsyncMutex<T>`, `@sharesInner` `AsyncRwLock<T>`, `AsyncNotify`, `@sharesInner` `AsyncOnceCell<T>` for arbitrary non-`Copy` `T`), `channel` (`AsyncOneshot<T>` with linear `AsyncOneshotTx<T>`, bounded MPMC `AsyncChannel<T>` for arbitrary non-`Copy` `T`), `ordered` (`AsyncOrderedMutex<T>`, `AsyncOrderedRwLock<T>` with linear `pollStep`/`takeGuard`/`cancel`/`wait` for arbitrary non-`Copy` `T`), `obligations` (`AsyncOblOneshot<T>` with terminating `send` and no placeholder, `AsyncOblNotify`, `AsyncOblCondVar`), and `blocking` (`BlockingFuture<T>`, `spawnBlocking` backed by `Arc<Mutex<BlockingState<T>>>`)) are imported explicitly rather than by the prelude. Writing the same explicit imports in a `noPrelude = true;` file is equivalent to the default prelude.

**A trait spelled Eq.** The spelling of a declaration neither provides nor removes the Eq role that `=` calls. A package or standalone file that provides its own `Eq` sets `noPrelude = true;` (or `--no-prelude`) and marks its trait with `@lang("eq")`, importing any other needed `std` modules explicitly. Two providers of the same `@lang("...")` item meeting in one build are refused as a conflict.

**Canonical names and linking.** Declarations of the entry module keep their bare names, so a standalone program and the entry module of a package produce the same names as before. A declaration of any other module is named `package$module$file$Local` in the MIR (for example `modules$geo$shapes$Point`); the file segment is present even for a collapsed module. After every module is checked and lowered on its own against the interfaces of the modules it imports, the units are linked: the same compiler-library unit selected by several modules is kept once, deduplicated by unit identity (an identical `extern fn` from two modules is likewise kept once, and a conflicting one is a link error naming both modules), an unrelated declaration of the same name with a different definition — a user/library collision included — is a link error, and the complete linked program is validated before ghosts are erased and unreachable code is pruned. Canonical template instances are compared with the same complete function-binding environment, so caller-specific ghost bindings do not duplicate an otherwise identical instance. Contracts, loop and ghost metadata remain present for validation. `tersus assumptions` for a package lists the axioms and externs of the linked program and the assumptions of every module that is not the installed standard library (see Assumptions).

A worked package is in [examples/modules/](examples/modules/) (check it with `./tersus check examples/modules/app/main.tersus`): package `modules`, its entry module `app` (`app/main.tersus`, which runs), a two-file `geo` module, a `figures` module importing `geo` with a selective single-type import, a mutually recursive `parity` pair, and the single-file-collapse `units` module.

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
   - `rewrite` with `eval`, `evalAll`, `refl`, `checkRel`, or a checked `proof` rule,
   - a loop invariant or output contract that carries the needed fact. Add an input requirement only if the operation really requires it and the callers can meet it.

```tersus test:check-pass
fn f(l: &List<Int>) -> Int [{ affirm size(l) > 3; affirm forall j in 0..size(l): get(l, j) = 0; }] [{ }] {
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

So a fact a goal needs has to be within its reach. An `affirm` close to the goal is the simplest help, and along a long chain of steps an `affirm` every few steps carries the fact forward, each proved from the one before: The input must also leave room for all six increments: even the first would overflow at `9223372036854775807`.

```tersus test:check-pass
fn advanceSix(x: Int) -> Int
    [{ affirm x <= 9223372036854775807 - 6; }]
    [{ affirm return > x; }]
{
    a = x + 1;
    b = a + 1;
    c = b + 1;
    affirm c > x;        // a stepping stone, proved from the three steps above it
    d = c + 1;
    e = d + 1;
    g = e + 1;
    return g;            // g > c and c > x
};
a = advanceSix(10);
affirm a > 10;
```

The same holds after operations on a memory block: each gives a new permission tied to the last, so what a later `free` needs (`start(b) = 0`, `cap(b) = extent(origin(b))`, `count(b) = n`) may have to be affirmed part way, close to the allocation (the `arena` of `examples/addresses.tersus`).

More facts do not always help: every `affirm` adds a fact to each term it mentions, so many affirms about one term can make it a hub the walk no longer expands. Affirm what the next goal needs, about the terms it uses.

The bound is per check, and a step's other questions (the value or sign of a term, what a list was made of and what was read of it) are bounded the same way: a fact they need that lies beyond the nearby facts is not known, so a step can lose what a later check needs, and an `affirm` near the use states it again. Validating a program still does work that grows with the facts of a function: indexing them once per block, copying them for a `forall` check and merging the states where paths meet. Validation time is therefore not linear in the length of the code.

## Values

Common examples of runtime values include:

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
- `Array<T, N>`, a sequence of `N` elements of type `T`, held inline, with the size part of the type: `Array<Int, 3>`, `Array<Bool, 8>` or `Array<Array<Int, 3>, 2>` (see Arrays). Two arrays are of one type only if they have the same size, and an array is never a `List`,
- `Byte`, a whole number from 0 to 255 that is a type of its own (see Bytes), and
- `fn(Int, Int) -> Int` for a function value.

A function writes the type of each parameter and of its return value. A local variable takes the type of its first assignment, and assigning a different type to it later is an error. Every `return` of the program itself (outside any function) must have the type of the first, as `if c { return 1; } else { return false; };` has none.

### Function values

A `fn` value is a thin code pointer. A call through it checks the input
contract and assumes the output contract of its **type**, not the contracts of
whichever functions the pointer could hold. A plain `fn(Int) -> Int` asks
nothing of its argument and promises only the type of its result.

```tersus test:check-pass
fn step(n: Int) -> Int
    [{ affirm n >= 0; affirm n < 9223372036854775807; }]
    [{ affirm return = n + 1; }]
{
    return n + 1;
};
let next: fn(x: Int) -> Int
    [{ affirm x > 0; affirm x < 9223372036854775807; }]
    [{ affirm return > x; }] = step;
r = next(41);
affirm r > 41;
```

Both contracts exclude the largest `Int`: adding one to it would overflow. The conversion is checked independently of the context where it appears. The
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

```tersus test:check-pass
offset = 40;
let callback: Closure<fn(Byte) -> Int> =
    move fn(&self, x: Byte) -> Int [{ affirm offset = 40; }] => toInt(x) + offset;
return callback(2u8);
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

### Sequence operations

Borrow the input for reading and push into the output in place. Widening both bytes to `Int` before multiplying leaves room for the largest product, `255 * 255`.

```tersus test:check-pass
fn scale(values: &List<Byte>, factor: Byte) -> List<Int> {
    let out: List<Int> = [];
    for i in 0..size(values) {
        out.push(toInt(get(values, i)) * toInt(factor));
    };
    return out;
};
return scale([2u8, 3u8], 4u8);
```

`size(xs)` gives an `Int`. `first(xs)` and `last(xs)` need a nonempty sequence; `get(xs, i)` needs `0 <= i < size(xs)`. For a `List<T>`, `xs.push(x)` appends a `T` and `xs.set(i, x)` replaces one. The equivalent free calls are `push(&mut xs, x)` and `set(&mut xs, i, x)`. Both update the list in place and return `0`, not the list. `array(n, x)` builds an `Array<T, n>` for a constant size `n`. Arrays support the same reads and indexed updates but cannot grow. See [Bounded types](#bounded-types) for operations on a generic `Sequence`.

Arithmetic (`+`, `-`, `*`, `/`) and comparisons (`<`, `<=`, `>`, `>=`) work on `Int`; `=` and `!=` require `Eq`. Type mismatches are reported before anything runs:

```tersus test:check-fail
// error: argument 1 of size: expected List<?>, got Int
n = size(1);
```

```tersus test:check-fail
// error: returned value: expected Int, got List<Int>
fn wrong() -> Int { return [1]; };
```

A proof is a `Bool` expression and is checked the same way. The bodies of `axiom` and `proof` rules are not type checked (their parameters have no types), and a proof may name a proof variable exported by a called function's contract without the checker knowing its type.

## Structs

A struct is a named record whose fields are fixed at compile time. It is declared before it is used.

```tersus test:check-pass
struct Node { value: Int, prev: Int, next: Int };
impl Clone for Node { };
impl Copy for Node { };

n = Node { value: 1, prev: 0, next: 2 };   // every field, in any order
v = n.value;                               // read a field
m = Node { next: 3, ..n };                 // a new Node: next replaced, the rest copied from n
```

- A literal gives every field, or names the fields that change and ends with `..base` to take the remaining fields from the base. The base must be a value of the same struct. A missing, repeated or unknown field is a parse error, so is a `..base` that has nothing to copy, and so is a struct named `Int` or `Bool`.
- Structs are values. `Node { next: 3, ..n }` builds a new struct. Here `Node` implements `Copy`, so `n` remains available; an update can move a non-`Copy` base. Direct field mutation (`n.next = 3;`, nested paths such as `a.b.c = 9;`, tuple parts `t.0 = 7;`, `Box` fields `b.x = 5;`, and proven enum variant fields `(s as Shape::Circle).radius = 5;`) updates a field of a local variable or `&mut` parameter in place without cloning sibling fields (dropping only an overwritten owning field). Value semantics still hold: copying a struct into another variable (`i = o.inner; i.x = 5;`) mutates only `i`, not `o`. Direct field mutation enforces field privacy, struct invariants (including enclosing structs), `writes(...)` bounds on `&mut` parameters, borrow/move/linearity rules, ghost non-interference, and `with` region scoping; it is refused on `&T` parameters, `with` targets, and fields reached through a `Deref` impl. A struct is held where it is made, as its fields (natively, the words of its fields in the frame of the function, in another struct, or in a list), so a struct or an enum costs no allocation, and passing one by value moves it unless it is `Copy`.
- `=` and `!=` compare structs field by field when the struct says so with `impl Eq for T { };` (see Equality), and a struct can hold any type, including lists and other structs declared earlier. A struct cannot hold itself (it would have no size); it holds the recursion in a `Box` (see Box).
- Field reads and literals work in proofs too, so a contract can say `affirm return.next = target;`.
- The validator treats a literal as a constructor applied to its fields. Reading a field of a literal gives the field (`Node { next: 3, ..n }.value` is `n.value`), two structurally identical constructions agree field by field, and so an update's other fields are known without a `forall`. A value of a struct is that constructor applied to its own fields (`n === Node { value: n.value, prev: n.prev, next: n.next }`, which the validator knows of every local of a struct type), so field identity determines structural identity (`===`), even if a custom `Eq` ignores a field.

```tersus test:check-pass
struct Node { value: Int, prev: Int, next: Int };
fn relink(n: Node, target: Int) -> Node
    [{}]
    [{ affirm return.next = target; affirm return.value = n.value; }]
{
    return Node { next: target, ..n };
};
m = relink(Node { value: 1, prev: 0, next: 2 }, 5);
affirm m.next = 5;
affirm m.value = 1;
```

For a list of `Copy` nodes, first build `updated = relink(get(nodes, i), target);`, then call `nodes.set(i, updated);`. The `forall` in the postcondition of `relinkAt` says the other elements are unchanged. See [`relinkAt` in structs.tersus](examples/structs.tersus).

### Invariants

A struct can say what every value of it meets. The invariant is written after the fields, with the names of the fields, and is proved where a value is made and assumed for every value that is given:

For nonnegative offsets, the invariant also gives the bounds needed for checked subtraction. With only `lo <= hi`, the distance from the smallest to the largest `Int` would not fit in an `Int`.

```tersus test:check-pass
struct Span { lo: Int, hi: Int } invariant [{ affirm 0 <= lo; affirm lo <= hi; }];

fn width(r: &Span) -> Int [{}] [{ affirm return >= 0; }] {
    return r.hi - r.lo;
};
w = width(Span { lo: 2, hi: 5 });
affirm w >= 0;
```

Changing only `lo` can break the invariant even when the original value was valid:

```tersus test:proof-fail
// error: lo <= hi
struct Span { lo: Int, hi: Int } invariant [{ affirm 0 <= lo; affirm lo <= hi; }];
r = Span { lo: 2, hi: 5 };
bad = Span { lo: 6, ..r };
```

- **Where it is proved**: at every literal, `..base` update, constant and direct field update of the struct, with the names of the fields standing for the values it is made of (`Could not prove: lo <= hi`).
- **Where it is assumed**: for a parameter, the result of a call, an assignment, a field that is read (a `Span` inside another struct has its own invariant) and in a loop, so a contract or a loop invariant never repeats it. It is also known to the contracts of a function, and the output contract of `width` exports the nonnegative result to its callers.
- **A struct with types** has one invariant for every type (`struct Vec<T> { ... } invariant [{ affirm len >= 0; }]`), and it can use `size`, `get` and the functions of the program (see Functions In Contracts). It cannot use the sizes of the struct (`Packet<n>`) yet.


## Enums

An enum is a type with several variants, each with its own named fields (or none). A variant is written `Enum::Variant`.

```tersus test:check-pass
enum Shape {
    Circle { radius: Int },
    Rect { width: Int, height: Int },
    Empty,
};

s = Shape::Circle { radius: 4 };
e = Shape::Empty;
affirm s is Shape::Circle;       // `is` tests the variant, in an expression or a proof
```

A `match` takes a value apart. The arms must cover every variant; each arm binds the fields it names and may omit the rest. Here the expression returns a dimension, and the statement handles the variants in blocks:

```tersus test:check-pass
enum Shape {
    Circle { radius: Int },
    Rect { width: Int, height: Int },
    Empty,
};

fn dimension(s: &Shape) -> Int {
    return match s {
        Shape::Circle { radius: r } => r,
        Shape::Rect { width: w } => w,
        Shape::Empty => 0,
    };
};

s = Shape::Circle { radius: 4 };
d = dimension(s);
match s {
    Shape::Circle { radius: r } => { affirm r = 4; },
    Shape::Rect { width: w } => { return w; },
    Shape::Empty => { return 0; },
};
return d;
```

- Half-open integer range expressions (`a..b`, binding tighter than relational operators `=`, `!=`, `<`, `<=`, `>`, `>=` and looser than bitwise/shift/arithmetic operators so `a + 1..b * 2` and `r = 2..6` work without extra parentheses) construct a `Copy`/`Clone`/`Eq` `Range { start: Int, end: Int }` value via `@lang("range")` (`std::ops::Range`, re-exported in the prelude and in `std::iter`). Empty ranges (`end <= start`) report `len() = 0` and `isEmpty() = true`. With `import std::iter { FiniteIterator, IndexedIterator, IntoIterator, rangeIter }`, `(a..b).intoIterator()` and `rangeIter(a..b)` produce an exact `IndexedIterator` (`RangeIter`). Chained `a..b..c`, open-ended `..b` / `a..`, and expression-position `a..=b` are rejected at parse time (inclusive `..=` remains pattern-only).
- An expression `match` can initialize a new variable and compose with other expressions: `let area = match s { ... };`, `f(match s { ... })`, `(match s { ... }, n)` and `[match s { ... }]`. Each arm supplies a compatible result type; only the selected arm runs. A block arm used as an expression ends in a result expression without a semicolon.
- Patterns support wildcards (`_`, which binds nothing and never reads its slot), name binders (`x`), `@` bindings (`name @ Pat`, binding `name` to the matched slot while matching `Pat`; parses tighter than `|` so `x @ (A | B)` binds across both alternatives while `x @ A | B` parses as `(x @ A) | B`, chains right-associatively as `x @ y @ Pat`, rejects `_ @ Pat`, preserves bare-variant rejection on `Some @ _`, is transparent to Maranget coverage, allows any inner binders on `Copy` or shared `&T` slots, and requires all inner binders to be `Copy` on owned non-`Copy` or `&mut T` slots, emitting inner `Copy` projections strictly before binding/moving/reborrowing `name`), `Bool` literals (`true`, `false`), integer literals (`0`, `-1`, `0xff`, `255u8`, `-128i8`, `18446744073709551615u64`, etc.), half-open ranges (`a..b`, matching `a <= x && x < b` with `a < b`), and inclusive ranges (`a..=b`, matching `a <= x && x <= b` with `a <= b`; open `a..`/`..b`/`a..=`/`..=b` are rejected, and `..=` is pattern-only and rejected in `for`/`forall` loops) across all ten `<=64-bit` integer types (`Byte`/`U8`, `I8`, `I16`, `U16`, `I32`, `U32`, `Int`/`I64`, `ISize`, `U64`, `USize`; unsuffixed endpoints coerce to the scrutinee's integer type, suffixed endpoints must match the scrutinee and agree across range bounds, and negative unsigned or out-of-domain endpoints are rejected), UTF-8 string literals (`""`, `"GET"`, `"caf\u{e9}"`, `"\0\n\"\\"`) matching `Str<'a>` and `String` (plus `&`/`&mut`/`Deref` wrappers like `&String`, `Box<String>`, `Rc<String>`, non-consuming on owned `String`; string ranges `"a".."z"` / `"a"..="z"` are rejected), named `const` items (bare `CONST`, module-qualified `mod::CONST`, inherent/concrete-trait associated `Type::CONST`, and `Self::CONST` inside `impl` blocks) of scalar `Bool`, all ten `<=64-bit` integer types, or `Str<'static>` (matching both `Str<'a>` and `String`; a `const` pattern never introduces a local binding and lowers straight to the corresponding literal/range pattern, while unsupported `const` types such as structs, tuples, arrays, floats, `I128`/`U128`, or generic `T::CONST` are rejected; when a local variable and a `const` share a name, bare `C` in a pattern resolves to the `const` while expressions refer to the local, and `C @ ...` / `[..C]` / `let C = ...` bind a new local), `const` integer range endpoints (`LO..HI`, `LO..=HI`, mixed `0..=MAX`/`LO..10`, open `LO..`/`..HI`/`..=HI`, and negated `-CONST..=CONST`; string `const` ranges and empty/inverted ranges are rejected), ordered or-patterns (`p | q`, both top-level and nested inside tuples, sequences, constructors, `if let`, `while let`, `let ... else`, and irrefutable `let`; leading/trailing/empty `|` and `||` are rejected, and all alternatives must bind the exact same names with compatible types, borrow modes, and ghostness), grouping (`(p)`), unit (`()`), tuples (`(p,)`, `(p, q, ...)`), sequence patterns (`[]`, `[x]`, `[a, b]`, `[first, ..rest, last]` over `Array<T, N>`, `Slice<'a, T>`, and `List<T, a>` (recognized by `@model(slice)` and `@lang("list_literal")`, not by name), with at most one `..` / `..rest`, rejecting `.._` and `rest @ ..` with hints; named `..rest` binds a `Slice` over `Slice`/`List` and is refused on inline `Array<T, N>`; `SliceMut` matches via `.asSlice()`), and nested struct or variant constructors with field shorthand (`Point { x, y }`), explicit subpatterns (`Box { item: Option::Some { value } }`), implicit partial named fields, and an optional single trailing `..` (`Point { x, .. }`). `_` is matched contextually in patterns (leaving `atomic_invariant`/`local_invariant` and existing identifier rules unchanged). Bare enum variants (`A` or `A { x }`) are refused with a qualified spelling suggestion (`E::A`); bare struct names match the struct.
- Flat constructor matches elaborate to an `if` chain of `is` tests; structural, nested, scalar, string, or-, sequence patterns, and guarded match arms (`PAT if CONDITION => ...`, supported on `match` statement and expression arms only — never `if let`, `let`, `let ... else`, or `while let`) are checked for exhaustiveness and redundant arms/alternatives by lazy column-by-column typed matrix specialization (treating `Bool` as a 2-constructor family, all ten `<=64-bit` integer types via overflow-free disjoint closed-interval partitions over each type's exact `[domainMin, domainMax]` so full-domain coverage is exhaustive without `_`, `Str`/`String` as an infinite domain requiring a wildcard/binder arm with shortest uncovered ASCII witness synthesis `""`, `"a"`, ..., `|` without forming the Cartesian product, constant `Array<T, N>` as `N` independent columns with zero runtime length check, `Slice`/`List`/generic `Array` via length-partitioned specialization `0..=K_max` plus an open tail, and guarded arms as contributing zero coverage even when `if true`, reporting a concrete missing witness such as `[_, _]` or redundant arm/alternative, with deterministic complexity and decision-graph emission budgets) and lower through a checked decision DAG (`MatchPlan` / `MatchPlanExpr` / `LetElsePlan` / `WhileLetPlan`) using validator-modelled primitive comparisons (never user `Eq`, lowering `a..=b` via `lo <= x && x <= hi` without computing `hi + 1` and omitting tautological endpoint checks, and grouping string patterns by length via `$len = L` with zero byte loads for `""`, inline byte checks for `1 <= L <= 2`, and direct non-trait `Str::same`/`String::eqStr` calls over `.rodata` `StaticBytes` for `L > 2`, falling back to inline bytes up to 64 B under `--no-prelude`), zero-clone `&T` element borrows for non-`Copy` types, validator-proved length facts, read-only `$match` guard-view peeks (rejecting writes, `&mut` borrows, moves of non-`Copy` values, `return`, `await`, `extern`/`async` calls, mutating/consuming closures, and effectful builtins, and falling through on a false guard to the next **arm**, never a later alternative of the same arm's or-pattern), per-alternative `DecisionBind` commits into shared binder locals (carrying the guard's boolean proof fact into the arm body, unioning reference `from` origins, and preserving Drop/loan checks across predecessors), and a single shared arm body without re-evaluating `Deref::deref`.
- What an arm binds, and any variable first assigned in it, is local to the arm. A bound name hides a variable of the same name outside the match, which keeps its value. The value matched is read once.
- A struct can be matched as the only variant of its type: `match p { Point { x: a } => a }` or `match p { Point { x } => x }`.
- An enum cannot hold itself (it would have no size), but it can hold a `Box` of itself: `enum Tree { Leaf, Branch { left: Box<Tree>, value: Int, right: Box<Tree> } }`, and a function over a tree recurses on its parts (see Box).
- With derived `Eq` over `ExactEq` fields, `=` is structural and `x != y` is proved for values built by different variants or with different fields, or known to be different variants (`affirm a is S::A; affirm b is S::B;`). A value that `if v is S::A` found to be a variant is that variant built from its own fields, so two of one variant whose fields are equal are equal; and one that the tests have found to be none of the other variants of its enum is the one that is left, so the last arm of an `if` chain over the variants can cast to it without a test of its own.
- Fields of an enum value are read after a **cast** to the variant that has them: `(s as Shape::Circle).radius`. Several variants may have a field of the same name, so `s.radius` alone does not say which variant is meant, and it is a type error on an enum value (it works on a struct). The cast has the type `Shape::Circle`, which can be written as a parameter type (`fn r(c: Shape::Circle)`), and a value of that type can be passed where a `Shape` is wanted but not the other way round.
- A cast is checked by the validator and does nothing when the program runs. The validator demands the proof that the value is that variant, the way `get` demands an index in range: an `affirm s is Shape::Circle;` in a contract, an earlier `affirm`, an `if s is Shape::Circle`, or a value built as a `Shape::Circle`. A cast it cannot prove is a validation error (`Could not prove: value is Shape::Circle`). There is no runtime tag check to protect against a false assumption.
- A contract can demand a variant without a cast, `[{ affirm o is Opt::Some; }]`, and the caller has to show it. Updating a variant, `Shape::Rect { width: 10, ..s }`, copies the other fields from `s as Shape::Rect`, so it asks for the same proof.

See [enums.tersus](examples/enums.tersus) for a cast with a variant precondition.

## Box

`Box<T>` owns a `T` stored separately. A type cannot contain itself by value: it would have no finite size, including through another struct, enum, tuple, or array (`Option<Tree>`, `(Int, Option<Tree>)`, or mutually recursive `Option`s). It can instead hold a `Box<Tree>`, `Option<Box<Tree>>`, or a `List<Tree>`. This search consumes its tree. `Box::unbox` moves out the node so the recursive calls can take ownership of its children:

```tersus test:check-pass
enum Tree {
    Leaf,
    Branch { left: Box<Tree>, value: Int, right: Box<Tree> },
};

fn contains(t: Box<Tree>, target: Int) -> Bool shrinks t {
    return match Box::unbox(t) {
        Tree::Leaf => false,
        Tree::Branch { left: l, value: v, right: r } =>
            v = target || contains(l, target) || contains(r, target),
    };
};

root = Tree::Branch { left: Box::new(Tree::Leaf), value: 2, right: Box::new(Tree::Leaf) };
return contains(Box::new(root), 2);
```

- **`Box::new(x)`** holds `x` in a Box; `Box::unbox(b)` gives back what a Box holds. They are written as calls and cannot be used as values (`h = Box::new` is an error).
- **A Box has the value of what it holds.** It changes where the value lives, not what it is: `Box::new(p) = Box::new(q)` compares `p` and `q` (with the Eq of what they hold, see Equality), the validator reasons about a Box as about its contents, and `Box::unbox(Box::new(x))` is `x`. `Box<Tree>` and `Tree` are different types, and neither is used for the other.
- **A Box is looked into through `Deref` (`type Target = T;`) where a struct or an enum is looked at.** `Box<T>` implements `Deref` in `std::core::types` via `Addr::getRef(self.addr, 0, self.blk)`, returning `&T from self`. A field of a boxed struct is read as `b.x`, the base of an update can be a Box (`P { x: 9, ..b }`), `b is Tree::Branch`, `b as Tree::Branch` and `match b { ... }` read through `&T` (to move non-`Copy` fields out of a Box, unbox it with `Box::unbox(b)`), and `shrinks b` is the shrinking of a value that loses a field at a time. A function over the contents of a Box is called on `Box::unbox(b)`, as in `Box::unbox(b).total()`. Any user type implementing `Deref` is looked into the same way (see Deref).
- **What a Box can hold.** A sized value such as a struct, enum, `Int`, `Bool`, list, fixed-size array or another box. `Box::unbox(Box::new(3))` is `3`.
- For a fixed-length allocation whose length is known only at runtime, use `BoxSlice<T>`. It supports `size`, `get` and in-place `set`. See [box_array.tersus](examples/box_array.tersus).
- **Where a Box lives.** Natively a struct or an enum is not on the heap: it is held where it is made, as the words of its fields (an enum a word that says the variant and then the fields of that variant), in the frame of a function, in a field, or in a list, and moved or copied according to its type. A `Box` is what puts one on the heap, and the pointer to it is one word (`Box<T, A>` in `lib/std/core/types.tersus` with storage helpers in `lib/std/core/storage.tersus`, see Lists In Native Code), so a type that holds itself holds it in a `Box` (or at an `Addr`). A `List<T, A>` holds three words inline: the address, the number of elements, and the capacity (with `BoxSlice<T>` wrapping heap-allocated runtime-sized arrays).

## Tuples

A tuple is several values as one: `(A, B)` is a type, `(a, b)` a value, and `t.0`, `t.1` its parts. `(x, y) = e;` takes a tuple apart, each part to a name, and each part is moved on its own, so a tuple of values that are not Clone can be taken apart. A function returns several values as a tuple. A tuple may have any number of parts (`0`, `1`, `2`, ...). Parentheses alone only group (`(A)` is `A` and `(a)` is `a`), so a tuple of one part is written with a trailing comma, as its type `(A,)`, its value `(a,)` and its taking apart `(x,) = e;` (`(x) = e;` is refused). `()` is the tuple of no parts, as a type and as a value, and a trailing comma after the last of several parts is allowed (`(a, b,)`).

```tersus test:check-pass
fn divide(a: Int, b: Int) -> (Int, Int)
    [{ affirm b > 0; }]
    [{ affirm return.0 = a / b; affirm return.1 = a % b; }]
{
    return (a / b, a % b);
};

(q, r) = divide(17, 5);
affirm q = 3;
affirm r = 2;
return (q, r);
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

```tersus test:check-pass
(p, b) = Addr::alloc(2);            // two empty slots, and the permission to them
b = Addr::write(p, 0, 10, b);       // the permission after the write
b = Addr::write(p, 1, 20, b);
affirm whole(b);                    // carry the allocation facts forward to free
x = Addr::get(p, 1, b);             // 20: a view of the slot, which stays filled
(y, b) = Addr::take(p, 0, b);       // 10, taken out: the slot is empty after
b = Addr::dropValue(p, 1, b);       // the value of the slot dropped where it is
Addr::free(p, b);
return x + y;                       // both reads are known: 20 + 10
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
- **A permission is ghost.** It can be a local, a parameter (`ghost b: Block<T>`, or `ghost b: &Block<T>` to lend it to a function that only reads), a field (`ghost blk: Block<T>`) or a part of a tuple, and it is taken out of all of them after validation: a struct's layout is its other fields, a function that returns one returns `0`, and nothing of it runs. `Block<T>` is intrinsically ghost. User-defined ghost types are described above.
- **A library type holds the two together**, the equation as its invariant, so that a program that uses it never writes it (`struct Buffer<T> { addr: Addr<T>, ghost blk: Block<T> } invariant [{ affirm base(blk) = addr; affirm whole(blk); }]`). [addresses.tersus](examples/addresses.tersus) has such a buffer, a `Vec<T>` on an address (any element type, no filler value, `pop` gives the element back), a buffer split between two calls of a function that fills a block it is given, and a linked list in one block.
- **A long run of operations on one block** may need what `free` needs affirmed part way (see How Validation Works, What a check sees).
- **A function given a block by value says what it keeps** of it in its contract (its base, size, origin and start, and which slots it changed), as a loop that changes one says in its invariant. What the validator knows of the block it was given can be named with `define` (`define o = origin(b);`). A function that only reads a block is lent it (`&Block<T>`) and keeps every fact without saying so.
- **Natively** an address is a 64-bit number, a slot is a value as an element of an array is (8 bytes a word), `alloc`, `resize` and `free` call the runtime's allocator, and `dropValue` and `dropRange` free what the values own.

## Linear types

`linear struct T { ... };` and `linear enum T { ... };` declare a type whose values are used exactly once, as a permission is: a handle that has to be closed, a request that has to be answered. A value of it is used by giving it on (to a call that takes it by value, into a struct or a tuple, or by returning it) or by a function of its own impl that takes it apart (reads a field of it, or matches it).

```tersus test:check-pass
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

In [drops.tersus](examples/drops.tersus), `Vec<T>` stores an address, a length, a capacity and a ghost permission. Its invariant says exactly the prefix `0..len` is filled. That proves `Addr::dropRange` can empty the prefix and `Addr::free` can then release the whole block. The `named` function shows when this happens for a vector nested inside another struct.

Here is the same pattern for a single occupied slot:

```tersus test:check-pass
struct Slot { addr: Addr<Int>, ghost blk: Block<Int> }
    invariant [{
        affirm base(blk) = addr; affirm whole(blk); affirm cap(blk) = 1;
        affirm count(blk) = 1; affirm filled(blk, 0) = true;
    }];
impl Drop for Slot {
    fn drop(self: Self) -> Int {
        b = Addr::dropValue(self.addr, 0, self.blk);
        return Addr::free(self.addr, b);
    };
};
(p, b) = Addr::alloc(1);
s = Slot { addr: p, blk: Addr::write(p, 0, 42, b) };
return Addr::get(s.addr, 0, s.blk);    // s is dropped on exit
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

`filled(u)` and `at(u)` say what the validator knows of one. `array(n, Uninit::empty())` and `BoxSlice::filled(n, Uninit::empty())` are arrays/slices of them. An `Uninit` of a value that owns nothing (an `Int`, a struct of them) is copied as its bits; one of a value that owns something (a list) is linear, since nothing frees what it holds but taking it out, and so it is in no array. An `Uninit` is not compared. Natively an `Uninit<T>` is a `T`, and an empty one its words cleared.

`replace(a, i, x)` moves `x` into element `i` of a list or an array and moves out the previous element as the second part of `(updated, previous)` without requiring `Clone`.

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
- **`local_invariant` and `local(...)`**: single-threaded (`!Sync`), inline, non-atomic state-transition invariants with optional generic type parameters, `pub ghost` immutable context fields, and optional `[monotonic] step`. The declaration below uses the permission and tag types from [`std::cell`](lib/std/cell/cell.tersus):

```tersus test:check-pass
import std::cell { CellTag, CellPerm };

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
| `extern fn` | the contract of a function of C, which has no body: `extern fn labs(x: Int) -> Int [{ affirm x > -9223372036854775808; }] [{ affirm return >= 0; }];` |
| `axiom` | a rule of proof (see Axioms And Proof Rules) |

An `extern fn` passes machine values such as `Int`, `Byte`, `Bool` and addresses to foreign code. Ghost permissions are erased. The caller must prove the input contract and may rely on the output contract without seeing a body. This check-only example illustrates the trust boundary, not a binding to libc: it requires external functions with the declared signatures, including an allocator that succeeds and returns fresh, aligned storage. `Block::assumeRaw` trusts that the returned address really owns two empty slots. A successful check does not link the functions or establish those facts.

```tersus test:check-pass
extern fn allocBytes(bytes: Int) -> Addr<Int> [{ affirm bytes > 0; }] [{ }];
extern fn releaseBytes(p: Addr<Int>, ghost b: Block<Int>) -> Int [{ affirm base(b) = p; affirm whole(b); affirm count(b) = 0; }] [{ }];

p = allocBytes(16);
b = Block::assumeRaw(p, 2);
b = Addr::write(p, 0, 7, b);
(x, b) = Addr::take(p, 0, b);
done = releaseBytes(p, b);
return x;
```

`tersus assumptions <file>` prints the assumptions the user's own code states, each with the line and column of its statement, or `No assumptions`. For the program above:

```text
line 1:1: extern fn allocBytes
line 2:1: extern fn releaseBytes
line 5:1: Block::assumeRaw
```

It lists every `extern fn` of the program, then every `axiom` (as `axiom name`, qualified as `pkg::module::file::name` outside the entry module), `assume e;` statement, `Block::assumeRaw` and `Block::assumeShared` of the other modules of the entry's package, of any other package it imports and of the entry module, in lowering order within a module (dead code included, and an assumption inside any expression, such as `return (p, Block::assumeRaw(p, n));`). The assumptions of the installed standard library are not listed: a module is trusted only when it is loaded from the installed `std` root (the compiler's own, or `--std-root`), not because its package is named `std`, so a package mapped with `--package-root std=dir` is listed like any other. That list, the installed standard library and the builtins are everything the program's proofs rest on. A line and column is the position of the statement in its own file. Memory the program did not allocate (from C, or the system) is reached with `Block::assumeRaw`, and a structure spread over many blocks (a linked list of nodes allocated one by one) needs one too, until the language has ghost collections of permissions.

## Traits And Impls

An `impl` gives a struct or enum functions of its own, and a `trait` names functions that several types provide, with the contracts every one of them must meet.

```tersus test:check-pass
struct Counter { value: Int };

impl Counter {
    fn new(value: Int) -> Self [{}] [{ affirm return.value = value; }] {
        return Self { value: value };
    };
    fn increment(self) -> Self
        [{ affirm self.value < 9223372036854775807; }]
        [{ affirm return.value = self.value + 1; }]
    {
        return Self { value: self.value + 1 };
    };
};

trait Measure {
    fn size(&self) -> Int [{}] [{ affirm return >= 0; }];
};

impl Measure for Counter {
    fn size(&self) -> Int [{}] [{ affirm return = 1; }] { return 1; };
};

c = Counter::new(4).increment();
affirm c.value = 5;
n = c.size() + Measure::size(&c);  // both calls borrow c
affirm n = 2;
```

- **The functions of an impl are named in full**, `<Counter>::increment` for an impl of the type and `<Counter as Measure>::size` for an impl of a trait, and a call is an ordinary call of that function, checked and validated against its contracts like the call of any function. The short forms are resolved by the checker (below). Write an impl at file scope. A local trait can also be implemented for an existing type such as `Int`. A function sees the functions defined before it, so an impl comes before the code that calls its functions; the functions of an impl can call each other in the order they are written, and themselves. A function cannot be named like a variant (`Shape::Circle`), and defining the same full name twice is `Function already defined`.
- **`Type::function(...)` and `x.function(...)` need the name to be unambiguous.** If exactly one impl of the type defines `function`, that is the one called. If several do (the type's own impl and one of a trait, or two traits), the call is an error that lists the paths, and the program names the one it means. These call fragments assume both `Name` and `Counter` define `label`:

  ```text
  c.label()                       // error: Counter::label is ambiguous
  Name::label(c)                  // the function of the trait Name, for the type of c
  <Counter as Name>::label(c)     // the function of the impl of Name for Counter, written in full
  <Counter>::label(c)             // the function of the impl of Counter itself
  ```

  The full form is also how a trait function with no `Self` parameter is called when it is ambiguous (`<Counter as Name>::make()`). Two functions of a type can have one name only when they come from different impls, and an ambiguity is only reported by a call that uses the short form.
- **`Self`** is the type the impl is for, in the signatures and the bodies of its functions: `Self`, `Self::Variant` (a variant of an enum), and `Self { ... }` as a literal. In a trait it is the type that implements the trait. A receiver may be `self: Self`, `self: &Self` or `self: &mut Self`, in a trait declaration and in its impls alike; method syntax borrows the receiver as needed, while a qualified update call takes an explicit `&mut` place.
- **`x.function(a, b)` is `Type::function(x, a, b)`** where `Type` is the type of `x` (a value cast to a variant, `(s as Shape::Circle).area()`, is a value of its enum). The checker decides it from the type of `x`, and fails if there is no such function, or if `x` has no type with functions for that method. `x.f(a)` always calls a function of the type: it is not a call of a field that holds a function.
- **`Trait::function(x, ...)`** calls the function of the type of the argument that the trait's signature gives the type `Self` (the first, if several do), and the type must implement the trait. A trait function with no `Self` parameter (`fn start() -> Self`) cannot be called through the trait, since nothing says which type is meant: write `Counter::start()`.
- **An impl supplies the required trait functions and may override defaults**, with the types the trait declares and `Self` replaced by the type. A missing function, an extra one and a different type are type errors, and so is providing overlapping impls for the same trait arguments. A trait and a type cannot have the same name.
- **Sub traits, `where` clauses, and default trait implementations.**
  - **Sub traits**: a trait may inherit from one or more supertraits (`trait Sub: SuperA + SuperB { ... };`), including parameterized and associated-type supertraits (`trait Sub<T>: Super<T, Item = Int>`). Implementing `Sub` for a type requires the type to already implement every supertrait, and a generic bound `T: Sub` automatically implies every transitive supertrait bound and associated-type equality.
  - **`where` clauses**: functions, traits, impls, inherent impl methods, and trait/default methods may carry a trailing `where` clause with trait bounds and associated-type equalities over rigid heads (`T`, `Self`, `T::Assoc`, `<T as Tr>::Assoc`), including across module boundaries.
  - **Default trait methods**: a trait may provide a body for any sync, `ghost fn`, or `async fn` method (`fn doubled(self: &Self) -> Int { return self.base() * 2; };` or `async fn doubled(self: &Self) -> Int { return await self.base() * 2; };`). Each default method body is validated once against the trait's bounds and any method-level `where` predicates (`Trait::$default::m`). Impls may inherit the default by omitting the method or override it with their own implementation (subject to the trait's signature, ghost/async parity, termination, and contract rules). Sync, `ghost fn`, and `async fn` default methods all work across module boundaries, including defaults that call private helpers in the trait's defining module.
  - **Async trait methods & contracts**: every `async fn m(...) -> R` declared on a trait desugars to a hidden compiler-managed associated type `type $m$Future: Future<Output = R>` (defaulting to `Trait::$default::m$Future<Self, ...>` when the trait provides an `async fn` default body, automatically bound to `<S as Tr>::m$Future<...>` for explicit impls, and exported across module interfaces), so generic `async fn`s, `async fn` trait defaults, and sync generic callers (`blockOn(x.m(...))` or `<F: Future<Output = R>>` helpers) lower polymorphically in `F0` to generic `<fn>$Future<...>` / `<fn>$State<...>` / `<fn>$Spec<...>` declarations and `BoundedDef`s instantiated via `MirCopies` with zero `tersus-mir 4` wire-format changes. Concrete post-monomorphization `$State` and `$Spec` checks in `pass check-spawns` reject instantiated generic futures that hold `linear` values across `.await`, form cyclic mutual async recursion, or capture a `linear` or interior-mutable value inside a contract-referenced `$Spec` field. Input (`[{ ... }]`) preconditions are enforced at call sites and preserved into `poll` (including across `.await`) via contract-referenced `<fn>$Spec<...>` ghost snapshots across concrete `async fn`s, generic `async fn`s, inherent generic `async fn`s, polymorphic `async fn` trait defaults, bounded/generic `async fn` trait impls, and generic callers (`TraitStub`); unmentioned parameters (including linear or interior-mutable `T`) are omitted from `$Spec`. Output (`[{ ... }]`) postconditions on concrete `async fn`s, generic `async fn`s, inherent generic `async fn`s, `async fn` trait defaults (including `Self::Item` projections), and bounded/generic `async fn` trait impls propagate via polymorphic `SpecPred<Out>`, `Future::Spec`, `ghost fn Future::spec`, `ghost fn SpecPred::holds`, and `blockOn` trait check wrappers (including awaited polymorphic callees, generic `<T: Tr>` callers via `TraitStub` through `blockOn` and nested `.await`, and cross-module callers, via general guard-directed `ValidatorFn::Symbol` e-matching in `lib/validation/saturation.tersus`; `return is Variant` via `ForallTemplate` / `stepRequireVariant` remains out of scope while `Option<T>` equality/identity `===`/`=` works). Standard-library leaf, timer, IO, and combinator futures (`Ready<T>` via `ReadySpec<T>`, `YieldNow` via `YieldNowSpec`, `Sleep` via `SleepSpec`, `ReadChunkFuture<R>` via `ReadChunkSpec<R>`, `ReadAllFuture<R>` via `ReadAllSpec<R>`, `ReadExactFuture<R>` via `ReadExactSpec<R>`, `WriteAllFuture<W>` via `WriteAllSpec<W>`, `FlushFuture<W>` via `FlushSpec<W>`, `CopyFuture<R, W>` via `CopySpec<R, W>`, `Join2<FA, FB>` via `Join2Spec<SA, SB>`, `Select2<FA, FB>` via `Select2Spec<SA, SB>`, and `Timeout<F>` via `TimeoutSpec<S>`) implement `Future::Spec` and bidirectional `SpecPred` so postconditions compose through both `blockOn` and `await` inside `async fn` — `await` inside `async fn` propagates `Future::spec(return)` postconditions from non-`$Future` constructors (`ready`, `yieldNow`, `sleep`, `sleepUntil`, `join2`, `select2`, `timeout`, `readChunkAsync`, `readAllAsync`, `readExactAsync`, `writeAllAsync`, `writeStrAsync`, `flushAsync`, `copyAsync`, and custom concrete/generic constructors) across both same-module and cross-module calls, including nested combinator compositions and `Result`-returning VGI bounds; because `ready(value)` snapshots `value` into ghost `ReadySpec<T>`, `T` must be non-linear and free of interior mutability.
- **The contracts of the trait bind every impl.** An impl may ask for less than the trait does (a weaker input contract) and promise more (a stronger output contract), but not the other way round. The checker adds to the program, for each function of the impl, a function that has the trait's contracts and calls the impl's function, and the validator checks it like any other. In pseudocode:

  ```text
  fn "Measure for Counter::size"(self: &Counter) -> Int [{ }] [{ affirm return >= 0; }] { return Counter::size(self); };
  ```

The call has to meet the impl's input contract, which the trait's input contract is assumed to give, and the impl's output contract has to give the trait's. The failure names the impl and the clause (`impl Step for Counter: advance does not meet what Step declares: could not prove by > 5`). Only the impl's contracts count, not what its body happens to establish: an impl whose body returns `4` meets `affirm return >= 0;` only if its own output contract says so. These functions show in `mir` and are compiled. A copy of a function with bounds calls them for its calls through a bound (Bounded types), and a proof in a copy names them, so a refusal there names one: `Could not prove: M for C::m(x) >= 0 (in f[C])`.
- **A call is to the impl's function**, so the caller knows the impl's contracts, which may be stronger than the trait's (`examples/traits.tersus`), except in a function with bounds, where a call through a bound knows only the trait's contracts (Bounded types). A function that may not end (`~`) can implement a trait, and the functions that call it have to be `~` as for any function.
- **A trait's contracts are type checked where the trait is written**, with `Self` as a type that has no fields, so they can mention the other parameters and `return` but not read a field of a `Self` value (`affirm self.value > 0;` in a trait is a type error). A contract calls the functions of the trait on `Self` (`size(self)`) and the functions of the program, and the check of an impl resolves them to the impl's. A contract may also be written over the trait's own type parameters (`affirm a > 0;` for a parameter of the trait's type): it is checked for each impl with the types that impl gives the trait.
- **`Clone`** is the trait that `clone(x)` and `x.clone()` call: `trait Clone { fn clone(self: &Self) -> Self [{ }] [{ affirm return === self; }]; }` in [ownership.tersus](lib/std/core/ownership.tersus), re-exported by the prelude. A struct or enum says it is Clone with `impl Clone for T { };`, which the parser writes out as the impl that clones the fields (of the same variant, for an enum), or with an impl that has a body, whose `clone` has to give the value of the value it clones. The written-out `Clone` and `Eq` impls call the builtin `size`, `get`, `clone` and `push` directly, so a module's own functions with those names do not change them. **`Copy`** is a trait with no functions: a struct or enum says it has it with `impl Copy for T { };`, and the checker checks the fields (see Moves, Clone And Copy). A function with a type parameter can bound it by either: `fn twice<T: Clone>(x: T) -> List<T>`.
- **`Eq`** is the trait `=` and `!=` call (see Equality).
- **Generic associated types (GATs, non-borrowing `NoRef`)**: trait associated types may declare type, size, and allocator-region parameters (`type Wrap<T>;`, `type Buf<n>;`, `type Slab<a: Alloc>;`, `type Matrix<T, n>;`, `type Mapped<T> = List<T>;`) with optional output bounds (`type Wrap<T>: Clone;`) and defaults (inline bounds on GAT parameters themselves are rejected for now). Impls must match the declared GAT parameter arity and kinds (type vs size vs region) and may rename parameters (including across module interfaces when a trait parameter name collides with an owner parameter); borrowed (`&T`/`&mut T`, including nested references) GAT definitions are rejected (`NoRef`), recursive GAT cycles / depth > 64 are rejected during normalization, and associated types (like type parameters) cannot bind to, take as GAT type arguments, or normalize to linear or permission-holding types (`holdsGhost`). Projections accept type, size, and region arguments (`C::Wrap<T>`, `B::Buf<n>`, `F::Slab<a>`, `Fixed::Buf<4>`, `IntFactory::Slab<System>`, `Container<Int>::Wrap<Bool>`, `<Boxed as Container>::Wrap<Int>`) across functions, bounds, and modules.
- **`Deref` and `DerefMut`** (`trait Deref { type Target; fn deref(self: &Self) -> &Self::Target from self; }; trait DerefMut: Deref { fn derefMut(self: &mut Self) -> &mut Self::Target from self; };`) say that a value of the type holds a target value and is looked into where a struct or an enum is looked at, through `&Self::Target from self` (or `&mut Self::Target from self` for `&mut *w`; see the next section). Both traits are in `lib/std/core/ownership.tersus` and re-exported by `lib/std/prelude/prelude.tersus`; use `--no-prelude` or `noPrelude = true;` to supply your own providers. `Deref` remains single-target per type (a type implements `Deref` at most once).
- **Disjoint blanket impls (`impl<T: ...> Trait<...> for T`)**: a trait may have a blanket implementation whose target `Self` is a type parameter declared on `impl<...>` (with inline bounds, a trailing `where` clause, or no bounds — e.g. `impl<K: Eq> Equivalent<K> for K`, `impl<T> ToOwned<T> for T where T: Clone`, `impl<T> Borrow<T> for T`). Blanket impls support trait type arguments, associated types and constants, default trait methods, formal contracts (`requires`/`ensures`), and cross-module export/import through `AstInterface`. Coherence enforces strict disjointness in both declaration orders and across module boundaries: a blanket impl and a concrete or other blanket impl coexist when their `(SelfTy, In_1, ..., In_k)` headers do not unify (for example, `impl<K: Eq> Equivalent<K> for K` and `impl<'a> Equivalent<String> for Str<'a>` are disjoint because instantiating `K = Str<'a>` gives `Equivalent<Str<'a>>`, which does not unify with `Equivalent<String>`), while any pair whose headers unify (such as `impl<T> Tr<T> for T` with `impl Tr<Int> for Int`, `impl<T: Eq> Marker for T` with `impl Marker for Int`, or two blanket impls for the same trait with unifying headers) is rejected (`conflicting implementations of trait ...`). Built-in structural/language traits (`Copy`, `Clone`, `Drop`, `Eq`, `ExactEq`, `Deref`, `DerefMut`, `Future`, and `Fn`/`FnMut`/`FnOnce`) do not accept blanket impls. Trait resolution tries concrete and constructor-headed impls first and falls back to blanket impls with cycle protection, and generic inherent impl methods with inline or trailing `where` bounds accept lifetime-parameterized view arguments such as `Str<'a>` and `Slice<'a, T>` (including inside lifetime-polymorphic callers `fn f<'a>(...)`).
- **Parameterized traits & conversions (`From<T>`, `Into<T>`, `AsRef<T>`, `AsMut<T>`)**: a type may implement a parameterized trait multiple times for distinct trait type arguments (e.g., `impl From<Int> for Id` and `impl From<Bool> for Id`), disambiguated either by argument types (`Id::from(7)`), expected type (`let x: Id = 7.into();`, `f(p.asRef())`, `g(p.asMut())`), or an explicit qualified path (`<Id as From<Int>>::from(7)`). Generic functions may bound one type parameter on multiple instantiations of a parameterized trait (`T: From<Int> + From<Bool>`, `M: Conv<Int> + Conv<Bool>`) and address each impl's methods, associated types (`<M as Conv<Int>>::Out`, `<M as Conv<Bool>>::Out`), and associated constants (`<T as Tag<Int>>::ID`) via qualified paths. Overlapping impls whose `(SelfTy, In_1, ..., In_k)` headers unify are rejected (`conflicting implementations of trait ...`), while occurs-check-disjoint impls (such as `impl<T> Select<List<T>> for W<T>` and `impl<T> Select<T> for W<T>`) coexist. Under the orphan rule, an impl of a foreign trait for a concrete foreign `SelfTy` is allowed when a local type appears in the trait's input type arguments before any uncovered type parameter (e.g. `impl From<Local> for Int`). The four conversion traits live in `lib/std/core/convert.tersus` and are imported with the prelude. Implementing `From<T> for U` automatically enables `x.into()` wherever a `U` is expected; an explicit `Into<U>` impl takes priority when written, and the reflexive blanket `impl<T> From<T> for T` (`return === value`) lets every type satisfy `From<Self>`. `Int` implements `From` for `Byte`, `I8`, `I16`, `I32`, `U16`, and `U32`; `String` implements `From<List<Byte>>`, `From<Int>`, `AsRef<List<Byte>>`, and `AsMut<List<Byte>>`.
- **Heterogeneous key lookup & borrowing traits (`Equivalent<K>`, `ToOwned<K>`, `Borrow<Q>`)**: `std::eq` declares `trait Equivalent<K> { fn equivalent(self: &Self, key: &K) -> Bool; }` with disjoint blanket impl `impl<K: Eq> Equivalent<K> for K`, and `std::core::convert` declares `trait ToOwned<K> { fn toOwned(self: &Self) -> K; }` (`impl<K: Clone> ToOwned<K> for K`) and `trait Borrow<Q> { fn borrow(self: &Self) -> &Q from self; }` (`impl<T> Borrow<T> for T`); all three are re-exported by `std::prelude`. Standard view/wrapper impls provide `impl<'a> Equivalent<String> for Str<'a>`, `impl<'a> ToOwned<String> for Str<'a>`, `impl<'a> Equivalent<String> for CowStr<'a>`, `impl<'a> ToOwned<String> for CowStr<'a>`, `impl<'a, T: Eq> Equivalent<List<T>> for Slice<'a, T>` (zero-clone elementwise comparison without requiring `T: Clone`), `impl<'a, T: Clone> ToOwned<List<T>> for Slice<'a, T>`, `impl<T, a: Alloc> Borrow<T> for Box<T, a>`, `impl<E> Borrow<List<E>> for BoxSlice<E>`, `impl<T> Borrow<T> for Rc<T>`, `impl<T> Borrow<T> for Arc<T>`, `impl<T> Borrow<T> for Ref<T>`, and `impl<T> Borrow<T> for RefMut<T>`. `String`, `Str<'a>`, and `CowStr<'a>` share `hashBytes` so `s.hash() = s.asStr().hash()` for all byte sequences. `HashMap<K, V>`, `HashSet<K>`, and `std::interner::Interner<K>` accept heterogeneous borrowed queries (`Q: Hash + Equivalent<K>`) across all probe, lookup, and removal methods (remaining source-compatible with `&K` callers through the blanket impl) and provide zero-allocation-on-hit insertion helpers (`HashMap::insertIfAbsentBorrowed`, `HashSet::insertBorrowed`, `Interner::internBorrowed`) bounded by `Q: Hash + Equivalent<K> + ToOwned<K>`.
- `trait`, `impl` and `Self` are reserved (`Self` cannot be the name of a type or a trait); `implement` and `traits` are still ordinary names. Trait and impl blocks end with `;` like every declaration.

### Deref

A type that holds another can say so with `Deref` (`type Target;`) and optionally `DerefMut: Deref`, returning a reference borrowed from `self` so non-`Copy` / non-`Clone` inner values are looked into in place without copying:

```tersus test:check-pass
struct Point { x: Int, y: Int };
struct Wrapper { point: Point };

impl Deref for Wrapper {
    type Target = Point;
    fn deref(&self) -> &Point from self
        [{}] [{ affirm *return === self.point; }]
    {
        return &self.point;
    };
};

w = Wrapper { point: Point { x: 4, y: 5 } };
affirm w.x = 4;
return w.x + w.y;
```

- **Where the look-through applies.** A field read (`w.x`), `&*w` (or `&mut *w` via `DerefMut`), `*w`, a test of the variant (`w is E::A`), a cast (`w as E::A`), a `match` on the value, the base of an update (`Point { x: 9, ..w }`) and `shrinks w` all step through `Deref::deref`, in code and in proofs. Inherent visible fields of the wrapper type resolve first (field-before-deref precedence), and only a field it does not expose is looked up through `Deref`. A type can be looked through in steps (one wrapper to another to a `Point`).
- **What it does not do.** The functions of what is held are not the functions of the holder: a method is called on the value inside (`(*w.deref()).total()`, and `w.total()` is an error). A value of the type is not a value of what it holds anywhere else: it is not given where a `T` is wanted, and `=` on it is the Eq of the holder, not of what it holds.
- **`deref` is an ordinary function.** It is lent its value (`&Self`), returns `&T from self`, can be called in code and in proofs, and what a caller knows of the referent is its contract (`*return === ...`). Because `deref` borrows `&T`, reading fields or matching through `Deref` borrows in place without moving; to move non-`Copy` fields out of a `Box<T>`, use `Box::unbox(b)`.
- **`Box<T>` implements `Deref` directly in `std::core::types`.** `impl<T, a: Alloc> Deref for Box<T, a>` (`type Target = T;`) returns `Addr::getRef(self.addr, 0, self.blk)` (ensuring `*return = at(self.blk, 0)`), with no special-case auto-deref bypasses in the elaborator. Inside `std::core`, `Box`'s private `addr`/`blk` fields resolve first; outside `std::core`, field privacy causes `b.addr`/`b.blk` to resolve through `Deref` onto the inner `T`.

### A trait with types

A trait can have positional type parameters (which each impl supplies) or associated types (`type Elem;`), and a generic struct can implement it:

```tersus test:check-pass
trait Seq<E> {
    fn len(&self) -> Int [{}] [{ affirm return >= 0; }];
    fn at(&self, i: Int) -> &E from self [{ affirm i >= 0; affirm i < Seq::len(self); }];
};

struct Two<T> { a: T, b: T };
impl<T> Seq<T> for Two<T> {
    fn len(&self) -> Int [{}] [{ affirm return = 2; }] { return 2; };
    fn at(&self, i: Int) -> &T from self [{ affirm i >= 0; affirm i < 2; }] {
        if i = 0 { return &self.a; };
        return &self.b;
    };
};

pair = Two { a: 3, b: 7 };
return *pair.at(1);
```

- **Positional trait parameters are written between `<>`** (`trait Seq<E>`), a type for each, and an impl gives the types the trait has (`impl<T> Seq<T> for Two<T>`; `impl Seq for Two<T>` and a wrong number are parse errors). An impl for a struct with parameters names them after `impl`, as in `impl<T> Two<T>`, and each of its functions is for any `T`.
- **Associated types are declared with `type Name;` inside the trait and defined with `type Name = Ty;` inside each impl.** The prelude's `@lang("sequence") trait Sequence { type Elem; size; ghost fn atSpec; getRef; getMut; set; isEmpty; firstRef; lastRef; getClone; }` and `@lang("growable") trait Growable: Sequence { push; }` use an associated `type Elem` rather than a positional type parameter, so `List<T, a>`, `Array<T, n>`, `BoxSlice<T>`, and `String` implement `Sequence` (and `List<T, a>` and `String` implement `Growable`) for any `T` without requiring `T: Clone`. Bounds constrain the element type with `S: Sequence<Elem = Int>` or `S: Sequence` + `S::Elem`.
- **A trait contract can call another method on `Self`.** The input contract of `Seq::at` uses `Seq::len(self)`. When checking `Two<T>`, the validator knows from the impl's output contract that this length is `2`. That proves the impl can require `i < 2`. The result of `at` borrows a field, so `T` need not implement `Clone`.
- **Trait signatures can say `writes(...)` and `from`** just like function signatures. An implementation can narrow the write targets or reference sources, but cannot add to them; parameter names can differ because the checker matches them by position. `old(...)` in a trait postcondition reads the entry value of an update parameter. For example, `fn update(self: &mut Self) -> Int writes(self) [{ }] [{ affirm size(*self) = old(size(*self)); }];` says that an update preserves the size reported by the trait.
- **A struct invariant can justify a trait promise.** For a variable-length collection, `affirm len >= 0;` in its invariant lets `size` return `self.len` while meeting `Sequence`'s nonnegative result contract. See the [Vec implementation](examples/vec.tersus).
- **Use the operations the bound provides.** `v.size()` and `Sequence::size(&v)` both call the sequence implementation. For updates, use `v.set(i, x)` or `Sequence::set(&mut v, i, x)`, and `v.push(x)` or `Growable::push(&mut v, x)` for growable sequences.
- **`getRef`, `ghost fn atSpec`, and default `Sequence` methods (`isEmpty`, `firstRef`, `lastRef`, `getClone`)** in the prelude's `Sequence` (see Returning a reference): `fn getRef(self: &Self, i: Int) -> &Self::Elem from self` gives a read reference to the element in place, with postcondition `*return === Sequence::atSpec(self, i)` against the erased specification helper `ghost fn atSpec(self: &Self, i: Int) -> Self::Elem`, so callers reading an element never require `Clone` and the source stays frozen while the reference is live. `Sequence` provides four default trait methods inherited by every impl (`List<T, a>`, `Array<T, n>`, `BoxSlice<T>`, `String`, and user types):
  - `fn isEmpty(self: &Self) -> Bool` (`return = (size(self) = 0)`),
  - `fn firstRef(self: &Self) -> Option<&Self::Elem> from self` (`Option::None` iff `size(self) = 0`, otherwise `Option::Some` pointing to `Sequence::atSpec(self, 0)`),
  - `fn lastRef(self: &Self) -> Option<&Self::Elem> from self` (`Option::None` iff `size(self) = 0`, otherwise `Option::Some` pointing to `Sequence::atSpec(self, size(self) - 1)`),
  - `fn getClone(self: &Self, i: Int) -> Self::Elem where Self::Elem: Clone` (`return === Sequence::atSpec(self, i)` — method-level `where Self::Elem: Clone` lets non-`Clone` element types still implement `Sequence`). The prelude free helper `fn getClone<S: Sequence>(s: &S, i: Int) -> S::Elem where S::Elem: Clone` delegates to `s.getClone(i)`.
- **Default trait methods in `std::io` and `std::string`**: `std::io::Read` provides default methods `readAll(self: &mut Self, limit: Int)` and `readExact(self: &mut Self, dst: &mut List<Byte>, n: Int)` (preserving their `Result::Ok` length postconditions and `writes(...)` clauses); `std::io::Write` provides default methods `writeAll<'a>(self: &mut Self, src: Slice<'a, Byte>)`, `writeSlice<'a>(self: &mut Self, s: Slice<'a, Byte>)`, `writeStrView<'a>(self: &mut Self, s: Str<'a>)`, and `writeStr(self: &mut Self, s: &String)` (with `Cursor` and `BufWriter<W>` overriding `writeSlice`/`writeStrView` for direct/buffered fast paths, and free helpers `io::readAll`, `io::readExact`, `io::writeAll`, `io::writeSlice`, `io::writeStrView`, `io::writeStr` delegating to the trait methods); and `std::string::Format` provides default method `toFormattedString(self: &Self) -> String`.
- **A function over any type that implements a trait** has a bound on its type (see Bounded types below). Not yet: a trait with sizes.

A wrong call reads like this:

```text
Type error: Counter::nothing is not defined before this call (there is no such function, or its impl comes later)
Type error: Counter does not implement Measure
Type error: Counter::label is ambiguous, several impls define it. Call the one that is meant by its path: <Counter as Name>::label(...) or <Counter as Code>::label(...)
Type error: impl Step for Counter lacks the function start
Type error: impl Step for Counter: start is fn() -> Int, but Step declares fn() -> Counter
```

See `examples/traits.tersus`, and `examples/rejected/` for `trait_input_stronger`, `trait_output_weaker`, `trait_missing_function` and `trait_ambiguous_call`.

### Equality

`=` and `!=` use the `Eq` trait. The prelude exports [`Eq` and `ExactEq`](lib/std/eq/eq.tersus), marked `@lang("eq")` and `@lang("exact_eq")`. Use those traits rather than redeclaring them:

```tersus test:check-pass
struct Point { x: Int, y: Int };
impl Eq for Point { };

enum Shape { Circle { radius: Int }, Empty };
impl Eq for Shape { };

p = Point { x: 1, y: 2 };
q = Point { x: 1, y: 3 };
affirm p != q;
affirm Shape::Circle { radius: 2 } != Shape::Empty;
return p != q;
```

- **`a = b` is `Eq::eq(a, b)`, and `a != b` is `!Eq::eq(a, b)`**, for every type but `Int`, `Byte`, `Bool`, the fixed-width integers and addresses, which implement `Eq` and `ExactEq` by the language and are compared as the words they are. Both sides are lent to `eq`, so they are still there after the comparison.
- **`impl Eq for T { };` is the impl that compares the fields**, each with its own `Eq` (in order, for a struct; of the same variant, for an enum), and automatically derives `ExactEq` when every field satisfies `ExactEq`. A field whose type has no `Eq` is an error that names it (`Q is compared with =, which needs it to implement Eq, and Q does not: write impl Eq for Q { }; to compare its fields`), and so is a field that is a permission. A struct with types, `impl<T> Eq for Pair<T> { };`, implements `Eq` for `T: Eq` and `ExactEq` for `T: ExactEq`. A type that holds itself in a `Box` or in a list of itself is compared by the impl calling itself on the parts, which `shrinks self` proves to end.
- **A list, an array of a size, a Box, and tuples implement `Eq` when their elements implement `Eq`, and `ExactEq` when their elements implement `ExactEq`**, by the impls in `lib/std/eq/eq.tersus`; `Option`, `Result`, `String`, `Str<'a>`, `BoxSlice`, and other structs/enums with empty `impl Eq` auto-derive `ExactEq` when their fields satisfy `ExactEq`. `F32`, `F64`, `CowStr<'a>`, `HashMap<K, V>`, `HashSet<K>`, and `BitSet` implement non-structural `Eq` (and not `ExactEq`), comparing IEEE-754 non-NaN value equality, underlying UTF-8 bytes, entries, element sets, and bit masks respectively (`RawF32` and `RawF64` do not implement `Eq` because `NaN != NaN` breaks reflexivity). `std::eq::Eq` requires every implementation to prove reflexivity (`self === other => return === true` and `return === false => self !== other`), symmetry (`ghost fn eqSym`), and transitivity (`ghost fn eqTrans`). `std::ops::Hash` is declared `trait Hash: Eq` with a checked consistency proof method `ghost fn hashEq(self: &Self, other: &Self) -> Int [{ affirm self = other; }] [{ affirm Hash::hash(self) = Hash::hash(other); }]`, so every `Hash` implementation (including `Str<'a>`, `CowStr<'a>`, tuples, and custom coarse-`Eq` keys) proves `a = b => Hash::hash(a) = Hash::hash(b)` at compile time.
- **An `impl Eq` with a body may implement semantic or coarse equality**: `Eq` itself does not require `eq` to agree with structural value identity, so a custom impl can ignore cached metadata or compare reduced values (such as rational numbers). To certify that a manual or bounded `impl Eq` agrees with value identity (`return === (self === other)`), write `impl ExactEq for T { };` in the same module as `impl Eq` (non-diverging `Eq` impls only): the compiler emits a mandatory ghost identity checker and rejects any impl that can return `true` for differing values (`Could not prove`).
- **What the validator knows**: for types implementing `ExactEq` (including primitive words and auto-derived `impl Eq` over `ExactEq` fields), `if a = b` establishes `a === b` in the true branch and `a !== b` in the false branch. For types implementing only coarse `Eq` (not `ExactEq`), `if a = b` establishes `Eq::eq(a, b)` and imports that `impl Eq::eq`'s postconditions (including guarded `forall` postconditions at runtime `if a = b` branches; proof-spelled `a = b` imports scalar postconditions), without implying structural identity of fields.
- **A type parameter is compared only with a bound**: `fn same<T: Eq>(a: &T, b: &T) -> Bool { return a = b; }` (or `T: ExactEq` when callers/proofs also need value identity). Without a bound, `=` on a `T` is `T is compared with =, which needs it to implement Eq: bound it, as in <T: Eq>`.
- **In a proof or `define`, `===` and `!==` are the validator's value identity**, total over every non-function, non-`Uninit`, non-permission type whether or not it implements `Eq`; they are allowed only in proofs (`affirm`, `assume`, contracts, invariants, `forall`) and `define` expressions (rejected in runtime expressions). Proof and `define` `=` / `!=` denote `Eq::eq` / `!Eq::eq`, matching runtime expressions: primitive words and `ExactEq` types lower directly to value identity, non-`ExactEq` `Eq` types call `Eq::eq` / `!Eq::eq`, and non-`Eq` types are rejected (migrate structural identity assertions on non-`Eq` or unbounded generic types from `=` / `!=` to `===` / `!==`). Because `pred` declarations expand before type checking, `=` inside a `pred` resolves per call-site type (`===` should be used in `pred`s meant to assert structural identity on arbitrary types). Unary `!` is also accepted on boolean proof terms (desugared to `= false`, with prefix precedence so `!a = b` parses as `(!a) = b` and `!(a = b)` negates the comparison), and bare boolean calls such as `affirm Eq::eq(a, b);` are accepted in proofs. `std::eq` declares weakened `Eq` and `@lang("exact_eq") trait ExactEq: Eq` (both re-exported from `std::prelude`).

### Bounded types

A type parameter can name the traits its type has to implement, and the function is written once for all of them:

```tersus test:check-pass
fn countPositive<S: Sequence<Elem = Int>>(s: &S) -> Int {
    count = 0;
    for i in 0..s.size() [{ affirm 0 <= count; affirm count <= i; }] {
        if *s.getRef(i) > 0 { count = count + 1; };
    };
    return count;
};

xs = [3, -1];
xs.push(4);
return (countPositive(xs), countPositive(#[5, 0, 5]));
```

The count can grow by at most one per element, so the prefix length bounds the checked addition. Reading by reference needs no clone. To return an owned element, require `Clone`; to append, require `Growable`, which already includes `Sequence`:

```tersus test:check-pass
fn head<S: Sequence>(s: &S) -> S::Elem
    [{ affirm size(s) > 0; }]
    [{ affirm return === Sequence::atSpec(s, 0); }]
    where S::Elem: Clone
{
    return s.getClone(0);
};
fn add<S: Growable<Elem = Int>>(s: &mut S, x: Int) -> Int writes(s)
    [{}] [{ affirm size(*s) = old(size(*s)) + 1; }]
{
    return s.push(x);
};
xs = [3];
add(&mut xs, 4);
affirm size(xs) = 2;
return head(xs);
```

- **A bound can be a function shape**, with an explicit receiver mode on `Fn`: `F: Fn(&self, x: Int) -> Int` (shared / reusable), `F: Fn(&mut self) -> Bool` (exclusive / updating), `F: Fn(self, x: Int) -> Int` (consuming / one-shot), or `F: Fn(x: Int) -> Int` (non-capturing thin function). Long forms `self: &Self`, `self: &mut Self`, and `self: Self` are accepted identically (`FnMut` and `FnOnce` are retired). The shape takes named or unnamed parameters (lent `&T` and `&mut T` parameters included), a result type after `->`, and optional contracts that name the parameters and `return`: `F: Fn(&self, x: Int) -> Int [{ affirm x != 0; }] [{ affirm return >= 0; }]`. Each distinct shape is a trait the compiler makes for it, with one function `call` whose receiver is `&Self` for `Fn(&self, ...)` / thin `Fn(...)`, `&mut Self` for `Fn(&mut self, ...)`, and `Self` for `Fn(self, ...)`, carrying the shape's contracts. Inside the body, `f(args)` (or `(&mut f)(args)` on an owned `Fn(&mut self, ...)` value) calls that trait's `call` through the bound (and `f.call(args)` is the same call written in full). When one parameter has several shape bounds, `f(args)` calls the one whose `call` takes that many arguments, and two that both take them are refused (`the call of F is ambiguous: its callable bounds ... and ... both take its arguments`). Trait and `impl` methods also accept `&self`, `&mut self`, and `self` as shorthand for `self: &Self`, `self: &mut Self`, and `self: Self`. Giving a type that implements only `Fn(&mut self, ...)` where `Fn(&self, ...)` is wanted is refused at the argument (`apply needs F to implement Fn(&self, ...), and Counter does not`).
- **A bound is written after the parameter**, `S: Sequence<Elem = Int>`, with the types it gives the trait (which may be other parameters of the function, `S: Sequence<Elem = E>, E`, including a sibling type parameter, as in `F: Fn(&self, T) -> T`) and `+` between traits. The bound is on a type, not a size.
- **`Sequence` does not require `Clone` on the element type.** Lists, arrays and `BoxSlice` support `getRef`; the extra bound applies to `getClone`. Lists implement `Growable`, arrays do not: `add(&mut a, 3)` fails for `a = #[1, 1]`. See [the trait definitions](lib/std/ops/ops.tersus) and the [custom `Vec`](examples/vec.tersus). You can implement a local trait for a list, box or array, for example `impl<T> MySeq<T> for List<T>`. Use the operations of the receiver type inside that impl.
- **The arguments decide the types, and the call is checked against the bounds.** `countPositive([true])` is refused because the element type is `Bool`, not `Int`.
- **The body is checked once, where the function is defined, against its bounds alone.** Inside it a type parameter is a type of its own: a value of it can be moved, borrowed and given to a function written for any type, and it has the functions of the traits its bounds name and nothing else, whatever types the function is called with. So `fn m<T: Show>(x: &T) -> Int { return x.measure(); }` is `m calls measure on a T, and no bound of it has a function measure` even when every type it is called with has a `measure`, `Size::measure(x)` there is `m calls Size::measure on a T, and its bounds do not say T: Size`, and `x = y` on two `T`s needs `T: Eq`. Cloning a value of a type parameter needs a bound that makes it Clone, `T: Clone` (or `T: Copy`, since a Copy type is Clone): `fn twice<T: Show>(x: T) -> List<T> { return [clone(x), x]; }` is `twice clones a T, and its bounds do not say T: Clone`, and so is the clone of a `List<T>`. The same holds in every function: one with no bounds clones no value of a type parameter (see Type parameters), and neither does one nested in a function with bounds, which cannot have bounds of its own and is not given those of the function it is in. In a package with no prelude there is no `Clone` trait to bound a type parameter by, so a function with bounds there cannot clone a value of one unless the package gets the clone library. Concrete types in the body are checked as they are anywhere else (`Hash::hash(5)`, the functions of `String`).
- **A call of another function with bounds in such a body is checked against the callee's bounds**, with the bounds of the caller's type parameters standing in for impls: for `fn m<T: Size>(x: &T) -> Int`, `fn calls<U: Show>(y: &U) -> Int { return m(y); }` is `m needs T to implement Size, and the bounds of calls do not say U: Size`, and a bound `U: Size` meets it. An impl with bounds is followed the same way (a `Pair<T>` with `T: Show` meets `Show` through `impl<T: Show> Show for Pair<T>`), and a size the caller's bound names (`U: Feed<Array<Int, m>>`) can be the size of the callee's (`T: Feed<Array<Int, n>>`).
- **A function with bounds is validated once, where it is written, with its type parameters**, whether anything calls it or not (one of the compiler's libraries where the program uses it). Inside it a value of a type parameter is known only by what the traits of its bounds promise: `x.m()` (or `M::m(x)`) promises what `M::m` promises, not what an impl promises more (`Could not prove: return >= 0 (in f)` for a body that needs more), and `M::m` of a value in one function with bounds and in another it calls is one function, so a contract stated through `M::m(x)` holds across them. Each function of a trait is written by the compiler as a function with bounds that has the trait's contract, `M for $Self::m`, which is what a call through a bound is to the validator. It is then made for each list of types it is called with: `countPositive` above has copies for `List<Int>` and `Array<Int, 3>` (the names of the functions that the program is made of), which are not validated again, and a caller that knows the type knows the impl's contract of the same call, so it can use a copy's contract stated through `M::m(x)`. A contract such as `affirm size(s) > 0;` is asked of each call. Other functions with bounds, and the contracts of any function, can call it. A copy is not checked again, except for whether it ends: a call through a bound promises to end, a copy whose impl's function may not (`~`, a closure written `~` among them) is `~` itself, as is a copy that calls one, so a function that has to end cannot call it (`that go[Spin] ends: it may diverge, and f may not`), and any copy-only recursive cycle is checked after the copy step (`checkCopyTermination`): every non-wrapper function in a non-`~` copy-only cycle (and in any copy-only cycle touching a `ghost` function) must carry a `shrinks` clause, otherwise the cycle is refused (`recursive cycle involving … has no shrinks clause`). The body that checked against its bounds is lowered once, with its type parameters, and checked for moves once (a value of a type parameter is moved, unless a bound makes the parameter `Copy`), and each copy is made from it by putting the types in (MIR.md, "The copy step"). A call through a bound is, in each copy, what the type the copy is for gives: `x.show()` (or `Show::show(x)`) is the function of that type's impl of `Show`, a copy of it when that impl has bounds; `x = y` is a comparison of words for an `Int`, a `Byte`, a `Bool`, a fixed-width integer or an address, and the type's `Eq` otherwise; a clone is the type's `Clone` impl, as for a value of that type anywhere (a word, an address, a function and a tuple are copied as they are); and `s.getRef(i)` calls the concrete `Sequence` implementation. The generic body can use the trait guarantee `*return === Sequence::atSpec(self, i)`, but not a stronger frame condition that only a particular `set` or `push` implementation provides. A type parameter may have the name of the trait's own parameter (`fn total<E: Sequence<Elem = Int>>(s: &E)`). Two rules depend on the types a call gives, so the call is refused when they do not hold: a type argument is not a function type and does not hold a permission, as for a function written for any type (`the type T of f would be fn(Int) -> Int, and a type parameter is not a function`), and a copy whose array would be too big for a frame is refused (`f cannot be made as f[Array<Int, 3>] for this call: …`). A method that two bounds of one parameter both have is refused where it is written (`show is ambiguous for T, whose bounds give several: write Show::show(...) or Disp::show(...)`). A call is refused when its types cannot be worked out, do not meet the bounds or give a bound the wrong size, and a body that does not check against its bounds, or uses a value after moving it, is refused where it is defined, whether anything calls it or not. A function with bounds that nothing calls has no copy.
- **Sizes written inside a bound are matched too**: `T: Feed<Array<Int, n>>` requires the implementation's array size to equal the size matched for `n`. These sizes are part of the concrete function and companion instance names; other sizes remain ordinary size parameters.
- **A function with bounds that calls itself** gives the types it was made for (`count(s, k - 1)`); one that gives other types (`f([s])`, a bigger one each time) is an error, since there would be a copy of it for each depth.
- **Not yet**: the types of the call have to be written by it, so a function with a type parameter of its own cannot call one with bounds with a type made of it (for `fn grow<S: Growable<Elem = E>, E>(s: S, x: E) -> S`, `fn h<T>(l: List<T>, x: T) -> List<T> { return grow(l, x); }` is `the type S of grow would be List<T>, which is made of a type parameter of the function that calls`); and a function with bounds is not a value.
- **An impl's types can be bounded too**, `impl<K: Hash, V> HashMap<K, V> { ... }`, with the same spelling as a function's. The functions of such an impl are checked once against the impl's bounds and made for each list of types they are called with, as a function with bounds is, so inside them a call of a trait's function on a value of a bounded type is the function of its bound, and in each copy the impl of that type (`Hash::hash(k)` for a `K: Hash`). The bound is checked at each call (`m.insert(...)` is `<HashMap>::insert needs K to implement Hash, and Plain does not`). An impl of a trait can have bounds too, `impl<T: Same> Same for Pair<T> { ... }`: `Pair<T>` implements the trait for the types that meet them (`Pair<Cell>` does when `Cell` implements `Same`, and a call through the trait or a bound of a function with `Pair<Plain>` is `needs T to implement Same, and Plain does not`), the functions and the checks of them against the trait are checked against the impl's bounds once, and each check is validated once, with the impl's types as type parameters, whether or not anything makes a copy of it (`impl Same for Pair: same does not meet what Same declares`). Such a function may call itself for a smaller type, as the impl for `Pair<Pair<Cell>>` calls the one for `Pair<Cell>`. A trait with no functions (a marker such as `Copy`) has no impl with bounds. An impl can also be written for `Int`, `Byte` and `Bool` (`impl Hash for Int { ... }`), as it can for a list, a Box and an array: these are the types with functions that no struct declares.
- **A method can have bounds of its own**, with or without bounds on the impl. Here `T: Show` applies to the whole impl and `U: Size` is declared separately on each method:

  ```tersus test:check-pass
  trait Show { fn show(&self) -> Int; };
  trait Size { fn measure(&self) -> Int; };
  impl Show for Int { fn show(&self) -> Int { return *self; }; };
  impl Size for Bool {
      fn measure(&self) -> Int { if *self { return 1; }; return 0; };
  };

  struct Pair<T> { a: T, b: T };
  impl<T: Show> Pair<T> {
      fn with<U: Size>(&self, u: &U) -> (Int, Int) { return (self.a.show(), u.measure()); };
      fn make<U: Size>(a: T, b: T, u: &U) -> Self {
          if u.measure() = 0 { return Self { a: b, b: a }; };
          return Self { a: a, b: b };
      };
  };
  p = Pair::make(1, 2, true);
  x = p.with(true);
  y = Pair::with(p, true);
  return (x, y);
  ```

  Its bounds are the impl's followed by its own, so its body is checked once against both (`self.a` has `Show`, `u` has `Size`, nothing else), and it is called as any function of the impl is, `p.with(c)` or `Pair::with(p, c)`, with each call checked against both (`<Pair>::with needs U to implement Size, and Plain does not`) and a copy made for each list of types, as for any function with bounds. It may take `self` lent, lent for updating or by value, or no `self`, may hold nested functions, and crosses modules and packages by its signature and bounds. Its own type parameters are named apart from the impl's, since the bounds of both would fall on one parameter (`<W>::f names T twice among its own type and size parameters and its impl's: give one of them another name`, and a function with bounds anywhere names each parameter once), and one that takes `self` lent for updating is called with `&mut` and the place, `Counter::bump(&mut c, x)`, as any function lent a value for updating is (or `c.bump(x)` with method syntax). A trait method (required or default) may declare its own method-level `where` predicates over `Self`, the trait's type parameters, associated-type projections (`Self::Elem: Show`, `Self::Out = Int`), or its own method type parameters (`fn runWith<U>(&self, u: &U) -> Int where U: Show`). Callers—both concrete and generic through a trait bound—must satisfy those method-level predicates at the call site; a conditional default method is inherited by any impl and callable whenever its predicates hold for the concrete or bounded receiver. An impl of a trait may repeat or weaken the trait method's bounds or `where` predicates (with method type parameters matched positionally), but cannot add predicates not declared by the trait or stricter than the trait declares (`... adds bounds or where predicates not declared by the trait` / `... adds stricter bound ... than trait declares`). A function nested in another or written in a block has no bounds of its own (`a function with bounds on its types can only be defined at the top of the program or in an impl of a type, not in a block or a function`). Not yet: a function of an impl with bounds of its own is not checked against the variants of the type, so one named like a variant (`fn Circle<T: Show>(...)` in `impl Shape`) is not refused as a function without bounds is (`Shape::Circle is a variant, and cannot also be a function`).

### Function objects

A struct or enum can be called like a function by implementing a function shape for it, which is how a stateful callable with named fields is written:

```tersus test:check-pass
struct Adder { offset: Byte };
impl Fn(&self, x: Byte) -> Int for Adder {
    fn call(&self, x: Byte) -> Int { return toInt(x) + toInt(self.offset); };
};
fn apply<F: Fn(&self, x: Byte) -> Int>(f: &F, x: Byte) -> Int { return f(x); };
a = Adder { offset: 10u8 };
return apply(&a, 5u8);    // 15
```

The impl is written for the shape, with `call` taking the receiver the kind says (`&Self`, `&mut Self` or `Self`) followed by the shape's parameters, and it is checked against the shape's contracts as any impl is checked against its trait. A named function can meet a function-shape bound: its wrapper's `call` calls the function directly. A thin `fn` value can also meet a bound: its wrapper holds the pointer and `call` uses only the pointer type's contract. In both cases the ordinary trait check proves the wrapper meets the bound's contract.

### Closures

A closure is an anonymous function written where a value is wanted, which captures the variables of the enclosing function that its body uses:

```tersus test:run-eq
// stdout: (15, (true, false))
fn apply<F: Fn(&self, x: Byte) -> Int>(f: &F, x: Byte) -> Int { return f(x); };
fn twice<F: Fn(&mut self) -> Bool>(f: &mut F) -> (Bool, Bool) {
    a = f();
    b = f();
    return (a, b);
};
offset = 10u8;
plus = fn(&self, x: Byte) -> Int => toInt(x) + toInt(offset);
on = false;
toggle = fn(&mut self) -> Bool { on = !on; return on; };
return (apply(&plus, 5u8), twice(&mut toggle));    // (15, (true, false))
```

- **Syntax.** `fn(params) [contracts] { body }`, or `fn(params) [contracts] => expr` for `{ return expr; }`. `move fn(...)` captures every variable by value. A closure has no name and no `shrinks` clause, and may be written `~` after its contracts (`fn() -> Int ~ => spin(0)`) when it may not end, as a function may: one that calls a function that may not end has to be. A nested `fn name(...)` declaration captures nothing, as before.
- **Captures.** Each variable the body uses is captured by how it is used: read only and `Copy`, it is copied in at creation (so a later update of the variable is not seen by the closure); read only and not `Copy`, it is borrowed (`&T`); assigned, borrowed for updating or given to a `&mut` parameter, it is borrowed for updating (`&mut T`); moved (given to a by-value parameter, returned, put in a value), it is taken by value. A function defined at the top of the program is not a variable here: the body calls it by name, as any function's body does, so the call is checked against its contract. With `move`, every capture is by value: `Copy` values are copied and others moved, and an update then changes the closure's own copy. Borrowed captures are reference fields of the closure's struct, so the usual loan rules apply while the closure is live: a variable it borrows for updating cannot be used by the enclosing function, and one it borrows for reading cannot be updated or moved.
- **Receiver modes.** A standalone capturing closure must declare its receiver mode (`fn(&self, ...)`, `fn(&mut self, ...)`, or `fn(self, ...)`); a non-capturing closure omits `self`, and an inline closure passed directly to a bounded parameter may omit `self` to take the bound's mode. A closure body is checked against its declared receiver mode: reading captures requires at least `&self`, updating requires `&mut self`, and moving a non-`Copy` capture or capturing a linear value requires `self`. Adaptation follows `&self` → `&mut self` and (when non-linear and not returning `from self`) `&self` / `&mut self` → `self`; non-capturing `Fn(...)` accepts only non-capturing closures and named functions.
- **Types left out.** A parameter's type, and the result type, may be left out where the closure fills a parameter bounded by a function shape: they are taken from the shape, with the call's type parameters first worked out from its other arguments. Where nothing gives them they are written, and a missing one is refused: `write the type of x: nothing here says what this closure takes`.
- **Contracts.** A clause of the closure's input contract that mentions only captured variables, not its parameters, is proved where the closure is made and assumed in its body (it is the closure struct's invariant, so for an `&mut self` closure it must hold again after each call). Clauses about parameters are checked against the bound's contract where the closure is given, as for a function object.
- **Calling directly.** A closure held in a local is called as `f(args)` for `&self` / `self` / non-capturing closures, and explicitly as `(&mut f)(args)` for `&mut self` closures. The closure's struct is `Clone` when every capture is `Clone` and none is borrowed for updating, and `Copy` when every capture is `Copy`, so the same closure can be given to two calls.

### Higher-order functions

The library has higher-order functions over lists and arrays, as free functions in the way `size` and `get` are free functions (in `lib/std/core/clone.tersus`, which every program has unless it opts out of the prelude). Each takes its closure through an `Fn` bound and borrows each element by `&T` so read-only traversals do not clone elements (inside a closure or named callback, dereference explicitly with `*x` or `(*x).field`; `filter` clones only the elements that pass):

```tersus test:check-pass
xs = [3, 1, 2, 9];
positive = map(xs, fn(x) => *x > 0);
big = filter(xs, fn(x) => *x > 1);
sorted = sortBy(xs, fn(a, b) => *a < *b);
affirm size(positive) = size(xs);
affirm size(big) <= size(xs);
affirm size(sorted) = size(xs);
return find(xs, fn(x) => *x = 2);
```

Signature fragments from [the list helpers](lib/std/core/clone.tersus), with bodies omitted. Only `filter` and `sortBy` need `T: Clone` here:

```text
fn map<T, U, F: Fn(&self, &T) -> U>(xs: &List<T>, f: &F) -> List<U> [{ }] [{ affirm size(return) = size(xs); }];
fn filter<T: Clone, F: Fn(&self, &T) -> Bool>(xs: &List<T>, f: &F) -> List<T> [{ }] [{ affirm size(return) <= size(xs); }];
fn fold<T, A, F: Fn(&self, A, &T) -> A>(xs: &List<T>, init: A, f: &F) -> A;
fn any<T, F: Fn(&self, &T) -> Bool>(xs: &List<T>, f: &F) -> Bool;
fn all<T, F: Fn(&self, &T) -> Bool>(xs: &List<T>, f: &F) -> Bool;
fn find<T, F: Fn(&self, &T) -> Bool>(xs: &List<T>, f: &F) -> Int [{ }] [{ affirm return >= 0 - 1; affirm return < size(xs); }];
fn sortBy<T: Clone, F: Fn(&self, &T, &T) -> Bool>(xs: &List<T>, less: &F) -> List<T> [{ }] [{ affirm size(return) = size(xs); }];
```

The contracts describe results without calling the closure. `map` and `sortBy` preserve the size, and `filter` cannot increase it. `sortBy` uses a stable bottom-up merge sort with a `less` closure taking `&T, &T`. At runtime `find` and `findArray` return the first matching index or `-1`. Their contracts promise only `return >= -1` and `return < size(xs)`. A caller cannot prove firstness from those bounds. The array forms are named for the array, since a function name is defined once, and borrow elements by `&T` in the same way: `mapArray` and `sortArrayBy` give an `Array<U, n>` and an `Array<T, n>` of the same size, `filterArray` gives a `List<T>`, and `foldArray`, `anyArray`, `allArray` and `findArray` are the array forms of the rest, with the same contracts. See [higher_order.tersus](examples/higher_order.tersus).

`HashMap` and `HashSet` have the same three as free functions in their libraries, in bucket order as `entries()` and `elements()` are: `hashMapForEach(map, f)` and `hashSetForEach(set, f)` take an `Fn(&mut self, &K, &V) -> Int` (for a set, `Fn(&mut self, &K) -> Int`) through `&mut`, call it on every entry or key and give the count; a read-only closure is given as one too. `hashMapFold(map, init, f)` and `hashSetFold(set, init, f)` take an `Fn(&self, A, &K, &V) -> A` (for a set, `Fn(&self, A, &K) -> A`) and give the fold of it from the initial value. `hashMapRetainIf(map, f)` and `hashSetRetainIf(set, f)` take an `Fn(&self, &K, &V) -> Bool` (for a set, `Fn(&self, &K) -> Bool`), take the map or set by value and give a new one of what passes; they promise no count, as `entries()` promises nothing of what a scan finds. Updating closures bound to a variable (`f = fn(&mut self, k: &K, v: &V) -> Int { ... }; hashMapForEach(&m, &mut f);`) work through the validator as well as read-only closures.

### Variadic functions

A function can take any number of trailing arguments, each of its own type, through a pack of types: The trait guarantees nonnegative contributions, but their sum can still overflow. This version returns `Option::None` if the next addition would not fit.

```tersus test:check-pass
trait Measure { fn measure(&self) -> Int [{}] [{ affirm return >= 0; }]; };
impl Measure for Int {
    fn measure(&self) -> Int [{}] [{ affirm return >= 0; }] {
        if *self < 0 { return 0; };
        return *self;
    };
};
impl Measure for Bool {
    fn measure(&self) -> Int [{}] [{ affirm return >= 0; }] {
        if *self { return 1; };
        return 0;
    };
};

fn total<..T: Measure>(args: &..T) -> Option<Int> {
    sum = 0;
    for a in args {
        m = a.measure();
        if sum > 9223372036854775807 - m { return Option::None; };
        sum = sum + m;
    };
    return Option::Some { value: sum };
};

return total(3, true, -4);    // Some(4): negative contributions count as zero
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

  A loop over the pack needs no `shrinks`: its index runs from `lo` to `hi`, which the validator knows, and it can have an invariant of the program's, which holds where each iteration starts, before its element (`for i, a in args [{ affirm t >= 0; }] { if a.measure() > t { t = a.measure(); }; }`), as a `for` loop can; the invariant cannot name the element, which is bound only inside each iteration (name the index with `for i, a in args` and read it as `get(args, i)`), and its reads of the pack are checked in range wherever it is checked. Its body cannot assign its index or its element, and loops nest.
- **Each element has a type of its own**, which has the pack's bounds and nothing else: `get(args, 0)` and `get(args, 0)` have one type, the element of a loop and `get(args, i)` on its index have one type, and any other two have two (`x = get(args, 0); x = get(args, 1);` is `expected the type of get(args, 0), got the type of get(args, 1)`). The element of a loop over the pack, and what its body reads of the pack at an index that is not a number, have a type of their own in each iteration, so a variable outside the loop cannot keep one (`xs = []; for a in args { xs.push(clone(a)); };` is `xs would keep an element of args after the loop over it, ...`).
- **Ownership.** An element of a lent pack is read, and a variable given one is a view of it, as `x = p.xs` is for a lent `p`; it cannot be moved. An element of a pack taken by value at a number can be moved, once (`eat(get(args, 0)) + eat(get(args, 0))` is a use of `get(args, 0)` after it was moved); one at another index can be read and not moved. `for a in args` over a pack taken by value takes the elements, so each can be moved and no element is used after the loop (`size(args)` still is: it is a number); `for a in &args` reads them and keeps it.
- **Contracts** use `size(args)` and `get(args, e)`, and a `forall` over the indices of the pack, which each copy makes one fact for each argument. This contract fragment requires a nonempty pack and a nonnegative measure for every element:

  ```text
  fn leading<..T: Measure>(args: &..T) -> Int
      [{ affirm size(args) >= 1; affirm forall i in 0..size(args): Measure::measure(get(args, i)) >= 0; }]
      [{ affirm return >= 0; }] { ... };
  ```

  A `get` needs its index in range, `0 <= e < size(args)`, as a `get` of a list does, in code and in a validation statement alike: the body is refused where an index may be out of range for some number of arguments its contract allows, and accepted under a branch or contract that rules it out (`Could not prove: index < size(list) (in f)` for `get(args, i + 1)` in `for i in 0..size(args)`). A read in a loop's invariant is checked wherever the invariant is (on entry and after each iteration), and a read in a contract is checked too, a `forall`'s for every index it ranges over: an input contract's under the input contract before it, an output contract's under the input contract and the output contract before it (`Could not prove: 0 < size(args) (in the contracts of f)` for `[{ }] [{ affirm get(args, 0) = get(args, 0); }]`). Validation statements, `define`s and contracts read the pack as code does, at the index of a loop over it too (`for i, a in args { affirm Measure::measure(get(args, i)) = Measure::measure(a); }`), and an element can be given to a generic struct or function like any value (`h = Hold { u: clone(get(args, 0)) };`). A `forall` that reads the pack at its index needs bounds every copy fixes, and one whose bounds name anything else is refused where it is written (`a forall over the elements of args is written forall i in lo..hi with bounds fixed in each copy ...`).
- **A function of an impl can take a pack** as any function of an impl can have bounds: `impl S { fn add<..T: Measure>(self: &Self, args: &..T) -> Int { ... }; }`, called as `s.add(2, true)` or `S::add(s, 2, true)`.
- **Each call is made into a copy for its arguments' types**, `total[Int, Bool, Int]` above, as a function with bounds is: in it the pack is one parameter for each argument, `size(args)` is a number, `get(args, k)` is the parameter at `k`, each loop over the pack is its body once for each argument, and an `if` whose test the copy knows keeps only the branch it takes (so `if size(args) > 0 { ... get(args, 0) ... }` is fine with no arguments). The body itself is checked once, against its bounds alone, and validated once, with the pack a list of its arguments of `size(args)` elements, whatever the calls give: its contracts have to say what it needs of the number of arguments (`[{ affirm size(args) >= 1; }]` for a body that reads `get(args, 0)` with no test of `size(args)`), and a copy is not validated again. Nothing makes a tuple, so a call with no arguments, one, or more than sixteen is the same.
- **Forwarding.** The pack, or a part of it, `slice(args, a, b)` (arguments `a` to `b - 1`), given as the last argument of a call to a variadic function fills the callee's pack, after the callee's fixed parameters and any plain arguments that come first in its pack (`g(x, args)`, `total(5, args)`). Each copy spreads it into the callee's arguments, so `f[Int, Bool]` forwarding `slice(args, 1, 2)` calls the same `g[Bool]` that `g(true)` does. The bounds of a slice are fixed in each copy, as an index of `get` is, and `0 <= a <= b <= size(args)` is a proof obligation of the body, for every number of arguments its contract allows: `Could not prove: lo <= hi (in r)` for `slice(args, 1, size(args))` with no argument ruled out, and `Could not prove: hi <= size(xs) (in f)` for `slice(args, 0, 3)` with no arguments and no guard. The caller's bounds have to say what the callee's pack needs of each element, which is checked where the forward is written (`f forwards args to h, which needs each element of its pack U to implement Measure, and the bounds of ..T in f do not say it: add Measure to them`), and the callee's contracts are proved where the forward is written, for every number of arguments the caller's contract allows. A lent pack is forwarded only to a lent pack; a pack taken by value can be lent to a lent pack and kept, or given to a pack taken by value, which moves it (`args was forwarded at line 3:12 to a pack taken by value and cannot be used after it`), apart from elements outside bounds written as numbers, which the call does not give: the head can be moved before, given in the same call (`g(get(args, 0), slice(args, 1, size(args)))`) or borrowed while the rest is forwarded. A forward in a `define` is refused as in a contract. Recursion of a function through a shrinking slice of its own pack needs no `shrinks` (it is measured by `size(args)`), while functions that call each other through packs each need one (`shrinks 2 * size(args)` and `shrinks 2 * size(rest) + 1` for a function that forwards its tail to a helper that calls it back):

  The recursive `sum` in [variadic.tersus](examples/variadic.tersus) forwards the tail. Here is a search that uses the same decreasing slice, stopping at the first match:

```tersus test:check-pass
trait Measure { fn measure(&self) -> Int; };
impl Measure for Int { fn measure(&self) -> Int { return *self; }; };
fn hasZero<..T: Measure>(args: &..T) -> Bool {
    if size(args) = 0 { return false; };
    if get(args, 0).measure() = 0 { return true; };
    return hasZero(slice(args, 1, size(args)));
};
return hasZero(2, 0, 3);
```

  A forward that grows the pack is refused as a function with bounds made for a bigger type at each call is (`f calls itself with the types Int, ...`), and one that gives the whole pack to its own function does not end (`f(args)` in `f`). The pack is forwarded only as the last argument, once, and only to a pack: `slice` anywhere else, a loop over a slice (`for i in a..b` and `get(args, i)` does that), and the pack given to a function with no pack are refused.

## Expressions

Literals, variables, calls, parenthesized expressions, operators, `if`/`else` and exhaustive `match` can all produce values. A value block contains statements followed by its result expression **without** a semicolon.

```tersus test:check-pass
x = 5;
xs = [1, 2, 3];
n = size(xs);
ends = first(xs) + last(xs);
return if n = 3 { ends + x } else { (10 - 5) - 5 };
```

Operator precedence table, tightest first (each row associates left):

```text
*   /   %   *%   *|
+   -   +%  -%   +|  -|
<<  >>
&
^
|
=   !=  <   >    <=  >=  is
&&
||
```

For example, `return = n + 1` in a contract means `return = (n + 1)`, and `a + 1 < b * 2` means `(a + 1) < (b * 2)`. Prefix operators bind more tightly: `!a && b` means `(!a) && b`. Write `!(a = b)` to negate the comparison. On integers `!` complements the bits. See [Fixed-width integers](#fixed-width-integers) for bitwise, shift, wrapping and saturating operations.

Ordinary integer arithmetic is checked. Each intermediate result in executable code must fit its type, even if a later operation would bring the final result back into range. In a proof, arithmetic is mathematical: writing `affirm x + 1 > x;` doesn't show that the program can compute `x + 1` at the largest `Int`.

### Connectives

`!` negates a `Bool`. Both operands of `&&` and `||` must be `Bool` too. The right operand runs only when the left is true for `&&` or false for `||`. For example, `n != 0 && 10 / n > 1` skips the division when `n` is zero. The validator uses the left test when it checks the right one:

```tersus test:check-pass
xs = [4, 5, 0];
i = 0;
while i < size(xs) && get(xs, i) != 0
    [{ affirm i >= 0; affirm i <= size(xs); }]
    shrinks size(xs) - i
{
    i = i + 1;
};
return i;
```

The invariant supplies the lower bound on `i`. The left test supplies the upper bound for `get`. With the same lower bound, `i >= size(xs) || get(xs, i) = 0` guards the read just as well.

Both tests of `&&` hold on entry to the true branch. A true `||` can have different explanations. At a join, rely only on facts common to both paths: `a > 0 || b > 0` doesn't establish which number is positive. A loop invariant must hold whichever path led back to the header.

In contracts, invariants and program proofs, `affirm a > 0 && b > 0;` states two obligations, just like `affirm a > 0; affirm b > 0;`. Use `!` to negate a Boolean proof term, as in `affirm !(x = 5);`. A proof cannot use `||`. Use [implication](#forall) (`guard => claim`) to state a conditional guarantee, or split the cases with `if` in the body.

## Builtins

### Sequence operations

A `List<T>` holds elements of one type. For example, `[true, false]` is a `List<Bool>`. Use `let flags: List<Bool> = [];` when an empty list needs a type.

| Call | Method | Effect or result |
| --- | --- | --- |
| `size(xs)` | `xs.size()` | Number of elements, always nonnegative |
| `get(xs, i)` | `xs.get(i)` | Element at zero-based index `i` |
| `first(xs)` | `xs.first()` | Element at index `0` |
| `last(xs)` | `xs.last()` | Element at index `size(xs) - 1` |
| `push(&mut xs, x)` | `xs.push(x)` | Append `x` |
| `set(&mut xs, i, x)` | `xs.set(i, x)` | Replace element `i` with `x` |
| `pop(&mut xs)` | `xs.pop()` | Drop the last element |

The last three calls **mutate the destination and return `0`**, not a new sequence or the removed element. Use them as statements. A method borrows its receiver automatically. In a free call write `&mut` for an owned destination, including a field or indexed place. An incoming `&mut` parameter can be forwarded directly. `push` and `set` take the new element by value. The validator checks enclosing struct invariants and requires reference-free elements for these updates. A mutating call cannot appear in a proof or a `shrinks` clause.

```tersus test:check-pass
xs = [1, 2];
push(&mut xs, 3);
xs.set(0, 9);
xs.pop();
affirm size(xs) = 2;
affirm get(xs, 0) = 9;
affirm last(xs) = 2;
```

Use a named, writable destination for a mutating method. Arrays and `BoxSlice<T>` also support indexed reads and replacement, but not `push` or `pop`: their lengths are fixed. `#[1, 2, 3]` is an `Array<Int, 3>`. `array(n, x)` builds an array of `n` copies of a `Copy` value; `n` must be a nonnegative constant. See [Arrays](#arrays) and [list and array methods](examples/list_methods.tersus).

### Bounds and element facts

`first`, `last` and `pop` require a nonempty list. The validator relates `first` and `last` to the corresponding `get`, so facts about elements, including `forall` facts, apply to these reads. `get` and `set` require both `i >= 0` and `i < size(xs)`. A literal, guard, contract or loop invariant can supply the bounds. An `affirm` must itself be proved.

```tersus test:check-pass
fn at(xs: &List<Int>, i: Int) -> Int
    [{ affirm i >= 0; affirm i < size(xs); }]
    [{ affirm return = get(xs, i); }]
{
    return get(xs, i);
};
a = [5, 6, 7];
x = at(a, 2);
affirm x = 7;
```

An index equal to the length is already past the end:

```tersus test:proof-fail
// error: index < size(list)
a = [5, 6, 7];
return get(a, 3);
```

A write changes which version of the sequence a name denotes. Use `define` to remember a value for a proof, or `clone` if the program actually needs two independent lists.

```tersus test:check-pass
xs = [10, 20, 30];
define before = xs;
define n = size(xs);
xs.push(40);
affirm size(xs) = n + 1;
affirm get(xs, n) = 40;
set(&mut xs, 1, 99);
affirm size(xs) = n + 1;
affirm get(xs, 1) = 99;
affirm get(xs, 0) = get(before, 0);
affirm get(xs, 2) = get(before, 2);
affirm get(xs, n) = 40;
```

`push` preserves each old index and writes at the old length. `set` preserves the length and every index other than the one written. `pop` preserves the remaining prefix. These facts about untouched elements are called *frame facts*. The validator uses them at particular reads and when proving a `forall` over a range. See [frame_facts.tersus](examples/frame_facts.tersus).

A function can update an owned list and then explicitly return it. In that case `return` in its contract **is** a list. See `append` and `replace` in [element_facts.tersus](examples/element_facts.tersus). For an update through `&mut`, describe the destination before and after the call with [`old`](#updating-through-a-reference).

### Numbers

- `toByte(x)` requires `0 <= x <= 255`. `toInt(b)` converts a `Byte` back to an `Int`.
- `+`, `-`, `*` and `/` require a representable result. In particular, signed minimum divided by `-1` would overflow. `/` and `%` require a nonzero divisor.
- Division rounds down. Mathematically, `x = (x / y) * y + x % y`. A nonzero remainder has the sign of `y`: `-7 % 3` is `2` and `7 % -3` is `-2`.
- Integer relations `=`, `!=`, `<`, `>`, `<=` and `>=` return `Bool`.

## Statements

### Assignment

Assignment updates the nearest existing binding in the current or an enclosing block. If there isn't one, it creates a local in the current scope.

```tersus test:check-pass
x = 5;
xs = [3, 6, 9];
n = size(xs);
```

### Local declarations

`let name = expression;` introduces a local, even when `name` also names a struct. Use `let Name { }` or `let Name { .. }` to match a struct constructor. The initializer sees the previous binding. The new name is visible after the declaration, only in its scope. A local can be reassigned without `mut`. An annotation in `let name: Type = expression;` checks the initializer against `Type`.

Here the explicit list type fixes the element type of `[]`. The two branches produce an owned `String`: one clones an element, the other converts a `Str` literal.

```tersus test:check-pass
let names: List<String> = [];
let x = 3;
{
    let x: Bool = true;
    x = false;
};
affirm x = 3;
let name = if size(names) > 0 { clone(first(names)) } else { String::fromStr("none") };
```

`let pattern = expression;` accepts irrefutable patterns: `_`, tuples, structs such as `Point { x, y }`, and nested products. Read-only pattern bindings are views. They don't consume or dissolve the subject. Destructuring assignments such as `(a, b) = t;` and `T { ... } = s;` keep their consuming `Dissolve` semantics.

A refutable pattern needs `let pattern = expression else { ... };` (see [let_else.tersus](examples/let_else.tersus)).

- The initializer and `else` see the outer names. Initializer effects apply on both paths. Writes through references in `else` don't reach the success path.
- Every path through `else` must structurally leave the function. A `return` can be nested in blocks, `with`, branches or an exhaustive `match` if all paths return. A loop, `~`, `assume false`, a possibly nonterminating call or a nested `fn` doesn't count.
- On mismatch, temporary test borrows end and owned initializer or `Deref` temporaries drop before `else`. An existing named or borrowed source isn't dropped. On success the bindings enter the surrounding scope. A backing temporary lives until its dependent bindings end, in reverse order of creation.

### Return

`return` evaluates its expression and ends the current function or top-level program, even from inside a block, branch or loop. Statements after an unconditional return don't run; don't rely on a proof placed there. A top-level program can finish without a value. A function must return on every path that reaches its end.

```tersus test:check-pass
xs = [3, 6, 9];
return size(xs);
```

### Blocks

A block introduces a nested scope. Here the assignment updates the outer `x`, so the program returns `1`:

```tersus test:check-pass
x = [3, 6, 9];
{
    x = [1];
};
return size(x);
```

Writing `let x = [1];` inside the block instead would leave the outer list unchanged.

### If / Else

`if` runs one of two blocks depending on a boolean condition. `else` is optional, and `else if` chains.

```tersus test:check-pass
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
- A loop body follows the same scoping rules (see [While](#while)).

#### Expression results

An `if` expression requires `else`, and each branch ends with a compatible result expression without a semicolon. Earlier statements in a branch keep their ordinary meaning and local scope. The selected branch alone runs. The result may initialize a variable, be returned, passed to a call, or appear in a tuple, list, record or larger expression. Validation uses the same branch facts and sound joins as statement `if`, so guarded bounds and casts remain checked inside the branch rather than being evaluated before its guard.

```tersus test:check-pass
fn firstOr(items: &List<Int>, fallback: Int) -> Int {
    return if size(items) > 0 { first(items) } else { fallback };
};
let n = if true { let base = 3; base + 1 } else { 0 };
```

#### Single-variant conditions

An exhaustive `match` with one constructor and no field bindings still evaluates and type-checks its subject, but does not read a tag or call an implicit `Deref` provider. The checker can resolve the provider's `Target` type without evaluating the call. An unrelated subject type is rejected even though the arm needs no payload.

`if let pattern = subject { ... } else { ... }` tests one pattern without a full match. The subject runs once. Bindings exist only in the success branch and hide outer bindings there. The failure branch sees the outer names. A statement may omit `else`; an expression needs it.

Like `match`, `if let` accepts wildcards, tuples, nested constructors, field shorthand and trailing `..`. A pattern can't repeat a field or binding name, put a field after `..`, repeat `..` or bind a private field it can't access. If an implicit `Deref` is needed, the tag and all bindings use one result. Payload access is checked against the selected variant. Read-only bindings don't consume the subject.

```tersus test:check-pass
enum Shape { Circle { radius: Int }, Square { side: Int } };
fn radiusOrZero(shape: &Shape) -> Int {
    if let Shape::Circle { radius } = shape {
        return radius;
    } else {
        return 0;
    };
};
return radiusOrZero(Shape::Circle { radius: 4 });
```

When a by-value parameter names a particular variant (for example, `shape: Shape::Circle`), the validator checks the argument's current tag at the call. The callee can use that fact about the incoming value, but a write through a mutable alias does not carry the fact to the replacement value. Returning a value does not prove its tag to the caller. Before reading its variant payload or passing it to a narrowed parameter, prove the tag with a postcondition or a tag test.

#### Validating branches

The validator checks each branch assuming the condition holds (or, for `else`, that it does not), so a guard can make a builtin's contract provable:

```tersus test:check-pass
fn firstOr(lst: &List<Int>, fallback: Int) -> Int {
    r = fallback;
    if size(lst) > 0 {
        r = first(lst);
    };
    return r;
};
```

In the true branch of `size(lst) > 0`, `first(lst)` is safe. In the other branch the validator knows `size(lst) <= 0`. Similarly, a failed `<` gives `>=`. The condition has a known boolean value on each path.

After a join, the validator can rely only on facts that hold on **every** incoming path. It gives each changed outer variable a fresh value representing the results of the branches. Here both branches establish `y > 0`, but the `else` branch is a counterexample to `n < 6`:

```tersus test:proof-fail
// error: n < 6
fn f(n: Int) -> Int {
    y = 0;
    if n < 6 { y = 1; } else { y = 2; };
    affirm y > 0;
    affirm n < 6;
    return y;
};
```

The join keeps facts about old values as facts about those versions, not about their replacements. It also looks for common facts after renaming branch results, constant bounds and bounds on the distance from another value. It takes the weaker bound on each side. Here `x` is between `1` and `2`, and `z` is between `y + 1` and `y + 2`. The guard makes both additions safe even for an arbitrary `Int` input.

```tersus test:check-pass
fn f(c: Int, y: Int) -> Int {
    if y > 9223372036854775805 { return 0; };
    x = 0;
    if c > 0 { x = 1; } else { x = 2; };
    affirm x > 0;
    z = y;
    if c > 0 { z = y + 1; } else { z = y + 2; };
    affirm z > y;
    if c > 5 { return 1; };
    return x;
};
```

The validator doesn't choose facts by looking ahead at later uses. Suppose one branch assigns `x = 1; z = 2;` and the other `x = 3; z = 4;`. The separate bounds `1 <= x <= 3` and `2 <= z <= 4` don't imply `x < z`. Don't count on recovering that correlation, a `forall` instance or a case split from the join. Repeating the same condition later need not recover it either. If one path sets a divisor to `1` and the other leaves it at `0`, divide inside the first branch while its value is known.

A fact stated in both branches helps only if the join retains its form. Returns and loop backedges can check obligations on the individual paths that reach them. You don't need to restate the invariant in each branch if the validator can prove it at the backedge. See `guess` in [linear.tersus](examples/linear.tersus): each branch moves one end of the search interval.

#### Early return

A `return` inside an `if` body ends the function there, so a guard clause can handle a case and leave the rest of the function to the others:

```tersus test:check-pass
fn firstOr(lst: &List<Int>, fallback: Int) -> Int {
    if size(lst) <= 0 { return fallback; };
    return first(lst);
};
```

The path that returned `fallback` doesn't reach `first(lst)`. Reversing the guard would leave only the empty-list case for the read.

Each `return` must establish the output contract, including any prerequisites of its proof rules. Callers get the promises made in that contract, not every fact the function proved internally. A path that falls off the end of a function is rejected. A `return` in a loop works the same way (see [Returning from a loop](#returning-from-a-loop)).

### While

`while` repeats a block for as long as its condition is true.

```tersus test:check-pass
i = 0;
n = 0;
while i < 3 [{ affirm i >= 0; affirm i <= 3; affirm n = 2 * i; }] shrinks 3 - i {
    i = i + 1;
    n = n + 2;
};
return n;
```

The condition must be a `Bool`. The body has the same scope rules as an `if` branch and the statement ends with `;`. Here `n = 2 * i` connects the accumulator to the counter, so the validator can bound `n + 2` as well as `i + 1`. `shrinks 3 - i` proves progress; it doesn't enforce a runtime iteration limit. See [Termination](#termination).

- `return` ends the function or program.
- `break;` leaves the innermost loop and continues after it.
- `continue;` skips the rest of the body and tests the `while` condition again.

`break` and `continue` must target a loop in the same function or closure. Neither can jump out of a value block, a `while` guard or an open `local(...)` invariant block. A loop nested inside a value block can still use both in its own body.

#### `while let`

Grammar sketch (the invariant is optional):

```text
while let pattern = expression [invariant] (shrinks measure | ~) { body };
```

`while let` accepts the same structural patterns as `if let`: `_`, bindings, tuples, nested constructors, field shorthand and trailing `..`. See [while_let.tersus](examples/while_let.tersus) for a loop that pulls a packet and matches a nested frame.

The loop checks the invariant and measure in the outer scope **before** evaluating the subject. It evaluates the subject once on entry and once on each trip back to the header, including the final mismatch. Only a match enters the body. The pattern names exist only there, not in the subject, invariant, measure or code after the loop. Even an irrefutable pattern needs `shrinks` or `~`.

Owned temporaries for each attempt drop on mismatch before exit, or after the body bindings in reverse order on a backedge. Existing named or borrowed sources aren't dropped. In an `async fn`, resuming a suspended initializer after `Pending` doesn't repeat effects before `await`. The final mismatch still runs cleanup.

Across `await`, the coroutine's `$State` holds live owned `Drop` locals and temporaries, using `Option<T>` for conditional initialization or moves. This applies in straight-line code, branches, `let ... else`, `while`, `for` and `while let`. Values drop once on overwrite, scope exit, early return or cancellation, in reverse order (active inner future first on cancellation). Live local borrows, linear values including `Block<T>`, and partially moved aggregates with multiple `Drop` parts are rejected across `await`.

#### Loop invariants

The validator doesn't unroll the loop. Write an invariant between the condition and the termination clause, using the same `[{ ... }]` syntax as a function contract. The explicit block is optional. Even without it the validator tries to [infer invariants](#inferred-invariants), but every proof obligation still has to hold.

1. The invariant must hold before the first evaluation of the condition.
2. At the loop header, variables that the body or the condition can change are treated as unknown. The validator assumes the invariant there; facts about unchanged variables are carried over.
3. The validator follows the effects of evaluating the condition into the body. Every path back to the header, including `continue`, must re-establish the invariant and, for `shrinks`, decrease the measure. Invariant `rewrite` statements run when checking it, not when assuming it, just as in function contracts.
4. The guard-false exit uses the facts after evaluating the condition. A
   `break` is a separate exit: it uses the facts at the `break` and need not
   establish the invariant or shrink the variant. After the loop, only facts
   that follow on every reachable exit are available. For example, `while i < 3`
   gives `i >= 3` on normal exit, but not if the body can `break` with `i < 3`.

The invariant describes the state at the header. A `shrinks` clause proves progress. The validator handles integer comparisons directly (see [Arithmetic](#arithmetic)), so a counting loop needs no helper rules:

```tersus test:check-pass
i = 0;
while i < 3 [{ affirm i <= 3; }] shrinks 3 - i {
    i = i + 1;
};
affirm i >= 3;
```

`i = 0` gives the invariant on entry, `i < 3` gives `i + 1 <= 3` at the end of the body, and the negated condition gives `i >= 3` afterwards.

For a list built one element at a time, state the property of the **finished prefix**. On entry `0..i` is empty. A `push` preserves the earlier elements and establishes the property at `i`. Advancing `i` extends the prefix by one.

```tersus test:check-pass
fn copyInts(a: &List<Int>) -> List<Int>
    [{}]
    [{ affirm size(return) = size(a);
       affirm forall j in 0..size(a): get(return, j) = get(a, j); }]
{
    let out: List<Int> = [];
    i = 0;
    while i < size(a) [{
        affirm i >= 0; affirm i <= size(a); affirm size(out) = i;
        affirm forall j in 0..i: get(out, j) = get(a, j);
    }] shrinks size(a) - i {
        out.push(get(a, i));
        i = i + 1;
    };
    return out;
};
return copyInts([3, 5]);
```

The same proof works for a transformation once the arithmetic is safe. Doubling every `Int` is **not** always possible: doubling `9223372036854775807` overflows. [build_list.tersus](examples/build_list.tersus) shows how `doubled` uses bounds on the input elements to justify each addition. [parallel_sum.tersus](examples/parallel_sum.tersus) also relates the lengths of two inputs. In [update_list.tersus](examples/update_list.tersus), `bumpAll` starts with a clone and uses `set`; a second `forall` says the unvisited suffix still matches the input.

`while` is a reserved word; `whiley` is still an ordinary name.

#### Inferred invariants

The validator proposes facts from the state on entry, then tests which ones survive an iteration. Candidates include:

- **Constant bounds and differences.** A counter initially equal to zero starts with both a lower and an upper bound of zero. The same applies to known list lengths, including lengths established by earlier `push` calls. Two terms with known initial values also have a known difference.
- **Offsets and sums.** In `slice` in [packet_parser.tersus](examples/packet_parser.tersus), `i` starts at `lo` and `out` starts empty. One push per step preserves `i = size(out) + lo`. Transferring one unit from `i` to `s` can preserve `s + i = n` or `s + i = n + 5` (see `countOut` in [linear.tersus](examples/linear.tersus)).
- **Comparisons.** The validator tries `=`, `<=` and `>=` against unchanged variables the loop reads, values related by an earlier copy and a list's entry length. For example, `i <= n` holds initially when `i` is zero and `n` is a length. Updating a clone with `set` preserves `size(out) = size(a)`.

Inference is bounded. The validator searches nearby facts at the largest check budget (see [README](README.md)), not the entire function. A value with too many facts may be kept without exploring those facts. It considers a bounded set of candidate invariants, removes candidates that the body fails to preserve and retries. State the invariant explicitly if inference misses a fact you need. A retained fact must hold on entry and on every backedge, just like an explicit invariant. It need not hold at a `break`.

List **elements** are not candidates. State the element fact and the bound that makes its index valid. A `get` in an invariant is a proof term, not a runtime bounds check. Whether the validator carries a fact across a `push`, traces a later read back through it or splits a goal at the write, the old index must be in the old list. For example, `encode` in [packet_parser.tersus](examples/packet_parser.tersus) keeps `size(out) = i + 2` and `get(out, 1) = size(payload)` while appending the payload.

```tersus test:check-pass
out = [];
i = 0;
while i < 3 [{ affirm i <= 3; }] shrinks 3 - i {
    out.push(i);
    i = i + 1;
};
affirm size(out) = 3;       // size(out) = i was inferred: both start at 0 and grow by one
```

Here `size(out) = i` was inferred. If a relation needs a more distant fact, a variable outside the search, or a different form (for example, growth by another list's length each time), write it explicitly. A proposed invariant that fails preservation isn't a new requirement on your program.

#### Returning from a loop

A bounded search can return as soon as it finds a match:

```tersus test:check-pass
fn firstOver(n: Int) -> Int [{}] [{ affirm return >= 0; affirm return <= 3; }] {
    i = 0;
    while i < 3 [{ affirm i >= 0; affirm i <= 3; }] shrinks 3 - i {
        if i + i > n { return i; };
        i = i + 1;
    };
    return i;
};
return firstOver(2);
```

The body knows `0 <= i < 3`, so `i + i` fits and the early return satisfies the contract. On normal exit `i = 3`, which also satisfies it. See [loop_return.tersus](examples/loop_return.tersus).

The invariant must hold on entry. Falling through the body or executing `continue` must restore it and decrease the measure. A `return` checks the function's contract instead and contributes no path to the code after the loop. That code joins the guard-false exit and any reachable `break` exits. If it can fall off the end of a function without returning, the function is rejected.

### For

`for i in lo..hi { ... };` visits indices from `lo` up to, but not including, `hi`. The range supplies the bounds needed by `get`:

```tersus test:check-pass
fn firstOver(a: &List<Int>, limit: Int) -> Int {
    for i in 0..size(a) {
        if get(a, i) > limit { return i; };
    };
    return -1;
};
return firstOver([1, 7, 3], 5);
```

The validator treats this as a `while` with saved bounds, a counter, an invariant and a decreasing measure. Pseudocode for the expansion (the saved names are private to the compiler):

```text
lower = evaluate lo once
upper = evaluate hi once
i = lower
while i < upper, invariant lower <= i <= upper, shrinks upper - i:
    run the body in its own scope
    advance i by one on fallthrough or continue
```

- Both bounds must be integers. The entry invariant requires `lo <= hi`. An empty range with `lo = hi` is valid; a reversed range would run zero times but fails validation. For `0..n` establish `n >= 0` first. A sequence length already has this property.
- Inside the loop `lo <= i < hi`. The index stays in scope afterwards. On normal exit `i = hi`; `break` leaves it at the current index. `continue` advances it before the next test. `return` leaves the function. The same control transfers apply to loops over elements and variadic packs.
- Add your own invariant between the range and the body, as in `for i in 0..n [{ affirm size(out) = i; }] { ... };`. The validator also tries inferred invariants. Bounds on `i` justify the read, **not** an arbitrary sum of the elements. Even two valid `Int` elements can overflow an `Int` accumulator.
- The body cannot assign the counter or take `&mut i`, even inside an expression, branch or nested loop. `let i` can shadow it: the initializer sees the old `i`, but assignments and borrows of the new local don't affect the generated step outside the body. `for` is reserved; `form` isn't.

See [for_loops.tersus](examples/for_loops.tersus) for `firstOver`, nested ranges and a list built with one push per iteration.

#### Through the elements of a list

`for x in xs` visits elements. `for i, x in xs` also exposes the index:

```tersus test:check-pass
xs = [4, 5, 6];
for x in xs {
    if x = 5 { continue; };
    affirm x != 5;
};
for i, x in xs {
    affirm x = get(xs, i);
};
affirm i = size(xs);
```

The source is evaluated once. Think of a range `0..size(xs)` with `x` bound to the element at the current index. Without a named index the counter is hidden. With one, the usual range rules apply. An invariant goes between the source and body and can mention `i`, not `x`.

`x` is local to the iteration. Reassigning a `Copy` element binding changes the local, not the list. A non-`Copy` element is a view, not an owned value to move out. The loop doesn't secretly clone the source: don't reassign, move or mutate the list while iterating over it. Use `for x in clone(xs)` for an explicit snapshot, or loop over indices to update elements in place. Nested lists, nested loops and early returns work as in a range loop.

### Finite iterators

Import `FiniteIterator` and `countUp` from `std::iter` to pull one item at a time. `countUp(n)` requires `n >= 0`. Its `CountUp` cursor yields `0` through `n - 1` and has read-only `pos()` and `end()` accessors. For any `I: FiniteIterator`, `it.next()` updates the cursor and returns `Option<I::Item>`. The caller owns a yielded item and can keep it across subsequent calls. The trait requires neither indexed access nor `Clone`. Ordinary `for` loops don't require this import.

```tersus test:check-pass
import std::iter { FiniteIterator, countUp };
return countUp(5).skip(1).take(2).collectList();
```

`FiniteIterator::remainingBound(it)` is a nonnegative ghost upper bound, not a runtime length. It strictly decreases on `Some` and is zero after `None`, so an exhausted iterator can only return `None`. A positive bound doesn't guarantee another item: a filter might reject every remaining input. Progress describes calls that return. A terminating caller still can't use a `~` implementation.

[The generic consumer](examples/finite_iterator.tersus) uses `while true shrinks FiniteIterator::remainingBound(it)` and matches `it.next()` directly. The `None` arm returns. The `Some` arm can use the decrease guaranteed by `next()` to prove progress, whichever arm is written first.

The trait supplies default methods:

- Lazy adapters: `map`, `filter`, `filterMap`, `take`, `skip`, `enumerate`, `zip`, `chain`.
- Consumers: `fold`, `forEach`, `find`, `any`, `all`, `nth`, `last`, `count`, `collectList`. The short-circuiting methods `find`, `any`, `all` and `nth` take `&mut self` with `writes(self)` and progress postconditions. You can keep using the cursor after they stop.

Method syntax distinguishes these operations from eager `std::prelude` functions such as `map` and `fold`. Callable bounds use `Fn(&mut self, ...)` and accept both noncapturing lambdas and capturing closures. A terminating caller still needs a terminating closure.

`xs.intoIter()` takes ownership of a list. With `std::iter` imported, the cursor is `ListIntoIter<T, a>` for any allocator `a: Alloc`. Import the type from `std::slice` to name it. Construction and each forward step take constant time. The cursor exposes `pos()`, `len()`, `remaining()` and a zero-copy `asSlice()` view.

Its `Block` invariant marks `[0, pos)` moved out, `[pos, len)` live and `[len, cap)` uninitialized. On exhaustion or early exit, `Drop` drops each unconsumed element and frees the buffer once. No element shifting or `T: Clone` is required. Elements must be reference-free (`NoRef`), as for the in-place list updates.

### Termination

A `while` loop or a recursive function must prove progress or declare that it may not terminate. A `for` loop has a built-in progress argument.

**`shrinks e`** names what gets smaller, here called the variant. Which kind of shrinking it means depends on the type of `e`, which the type checker resolves before validation:

- An `Int` counts down to a bound. At a loop header the invariant and successful test must establish `e >= 0`. Every path back, including `continue`, must make `e` strictly smaller. A `break` or `return` doesn't go back. For a function, the input contract must imply a nonnegative measure. At each recursive call, compare the callee's measure on its arguments with the caller's measure **on entry**, even if the caller has since reassigned its parameters.
- A struct or enum value must be a part of the one before it: a field, a field of a field, or an element of a list it holds, which a `match` binding, `(t as Tree::Branch).left` or `get((t as Rose::Node).kids, i)` is. Such values are finite, so this ends, and there is no bound to prove.
- Any other type is an error: `shrinks needs an Int, an enum or a struct`.

`i` can be counted up or down: `shrinks n - i` needs `i <= n` to be known where the iteration starts, and the condition `i < n` supplies it. The validator compares a difference such as `n - i` by its two sides, so `n - i >= 0` is `n >= i`, `n - (i + 1) < n - i` holds because `i + 1 > i`, and when both sides move (`k - i` with `i = i + 1; k = k - 1`, which shrinks by 2) or the variant is a sum (`shrinks i + j`) linear arithmetic decides it.

```tersus test:check-pass
fn countDown(n: Int) -> Int [{ affirm n >= 0; }] [{ affirm return = n; }] {
    i = n;
    steps = 0;
    while i > 0 [{
        affirm i >= 0; affirm steps >= 0; affirm steps + i = n;
    }] shrinks i {
        i = i - 1;
        steps = steps + 1;
    };
    return steps;
};
return countDown(5);
```

`i > 0` makes `i - 1` safe. Together with `steps + i = n` it also gives `steps < n`, so `steps + 1` fits. Termination alone wouldn't establish that second fact.

See [termination.tersus](examples/termination.tersus) for two other measures. `sumTo` proves a bound on the recursive result as well as a decrease in `n`: the sum need not fit for every nonnegative `Int`. `leaves` matches `Box::unbox(t)` and recurses on the boxed children of `Tree::Branch`. That proof is about **structure**, not a bound on the number of leaves.

**`~`** makes no termination guarantee. It doesn't relax the invariant, contracts, bounds or arithmetic checks (partial correctness). A function that can reach a `~` loop or call a `~` function must itself declare `~`. Top-level program statements may contain such code.

```tersus test:check-pass
fn settle(n: Int) -> Int ~ {
    while n != 1 ~ {
        if n > 1 { n = n - 1; } else { n = n + 1; };
    };
    return n;
};

fn settleTwice(n: Int) -> Int ~ {
    return settle(settle(n));
};
```

Place the termination clause after the loop invariant or function contracts, before the body. A `while` needs a clause, as does a self-recursive function. A `for` supplies its own. Unreachable calls don't count: a path requiring both `n > 0` and `n < 0` cannot call a diverging function at runtime. `shrinks` is a reserved keyword.

For [mutual recursion](examples/mutual_recursion.tersus), each call within the cycle must decrease the callee's measure relative to the caller's. All members must use the same kind of measure (integer or structural), or all declare `~`. The check includes calls through other names. A local function may call its enclosing function only if both declare `~`. A proof in a contract can't call its own function or a member of its recursive cycle.

See [examples/rejected/](examples/rejected/) for missing measures (`loop_without_termination`, `recursion_without_variant`), an unbounded or nondecreasing measure (`loop_variant_unbounded`, `loop_variant_not_shrinking`, `recursion_variant_not_shrinking`), a nonstructural recursive step (`recursion_shrinks_not_a_part`) and missing `~` declarations (`diverging_call`, `diverging_loop`).

#### Where this is going

A general termination proof block could compare the states before and after a step, for example with a lexicographic pair or a list that loses an element. That's a design idea, not syntax you can use today. `shrinks` checks the measures above. `~` doesn't assert that the code runs forever.

### Functions

A `fn` declaration names a function, its comma-separated typed parameters and its return type. The body is a statement block. This function is defined for every `Int`:

```tersus test:check-pass
fn larger(a: Int, b: Int) -> Int {
    if a > b { return a; };
    return b;
};
return larger(4, 5);
```

By contrast, a function that unconditionally adds one can't return an `Int` for every `Int` input. At `9223372036854775807` there is no representable successor:

```tersus test:proof-fail
// error: an obligation could not be proved by the Tersus validator (in add1,
fn add1(i: Int) -> Int {
    return i + 1;
};
```

Exclude just that one input and the same body validates:

```tersus test:check-pass
fn add1(i: Int) -> Int [{ affirm i < 9223372036854775807; }] {
    return i + 1;
};
```

A caller proves the callee's input contract and gets its output contract, even for nested calls. Merely promising that a result is positive wouldn't let a caller prove it exceeds five. Here `positive` also promises to return its argument unchanged:

```tersus test:check-pass
fn positive(n: Int) -> Int
    [{ affirm n > 0; }]
    [{ affirm return > 0; affirm return = n; }]
{
    return n;
};
fn bump(n: Int) -> Int [{ affirm n >= 5; }] [{ affirm return > 5; }] {
    if n = 9223372036854775807 { return n; };
    return positive(n + 1);
};
return bump(5);
```

`bump` keeps the maximum unchanged rather than computing an unrepresentable result. For an increment with an explicit input range and nested calls, see [helper_functions.tersus](examples/helper_functions.tersus).

Top-level functions can call one another in either declaration order, including [cycles](examples/mutual_recursion.tersus). A name can be defined only once in its scope. A nested function is local to the enclosing body and local declarations are ordered, not hoisted like top-level functions. A parameter or local variable can hide a function name. An undefined name is an error.

A recursive call must establish the input contract and may use the output contract. The body must prove that output contract on every return, including the base case. Each recursive step must also decrease the measure unless the function declares `~` (see [Termination](#termination)). Here `i < n` proves that `i + 1` fits, and `n - i` is a mathematical measure, not a runtime subtraction:

```tersus test:check-pass
fn upTo(i: Int, n: Int) -> Int [{ affirm i <= n; }] [{ affirm return = n; }] shrinks n - i {
    if i < n { return upTo(i + 1, n); } else { return n; };
};
return upTo(2, 5);
```

A function must return a value on every path that finishes. A `~` function can satisfy a postcondition without ever returning: the guarantee applies only if it returns. See [recursion.tersus](examples/recursion.tersus).

### Argument Passing

A call evaluates its arguments and binds them to parameters in a fresh function scope. An ordinary by-value parameter takes ownership. A `Copy` argument is copied; passing a list, a `Box` or another non-`Copy` owner moves it. Reassigning the parameter doesn't reassign a variable in the caller. Updating through `&mut` **does** change the caller's place.

```tersus test:check-pass
fn reset(xs: List<Int>) -> Int [{}] [{ affirm return = 0; }] {
    xs = [];
    return size(xs);
};
xs = [1, 2, 3];
n = reset(clone(xs));
affirm size(xs) = 3;
return size(xs) - n;
```

`reset` receives an independent list. Without `clone`, the call would move `xs` and the later read would be invalid. The output contract tells the caller that `n` is zero, so it can prove the subtraction fits. The function body has no caller scope to search for assignments. Calls must supply the arguments the signature requires.

#### Lent parameters

`&T` lends a value for reading. At a call, the parameter type lets the checker borrow an owned argument implicitly. Neither call here takes the list:

```tersus test:check-pass
fn firstOr(a: &List<Int>, fallback: Int) -> Int {
    if size(a) = 0 { return fallback; };
    return first(a);
};
fn longer(a: &List<Int>) -> List<Int> {
    out = clone(a);
    out.push(100);
    return out;
};
xs = [1, 2, 3];
x = firstOr(xs, 0);
ys = longer(xs);
affirm size(xs) = 3;
return (x, xs, ys);
```

- **Read or forward.** A lent parameter supports ordinary reads such as `size(a)` and can go to another read parameter. The function can't reassign `a`, mutate the list or take it as an owned list. To keep or change a separate value, clone it into an owned local as `longer` does. See [borrowing.tersus](examples/borrowing.tersus).
- **Signature and cost.** `fn(&List<Int>) -> Int` and `fn(List<Int>) -> Int` are different types. Native code can read the caller's storage in place, including a large inline array. Facts about the argument are available when checking the input contract; the body relies on its declared contract, not the caller's particular values.
- **Don't move what the call borrows.** A borrow lasts through the call. Moving `s` and borrowing `&s.xs` in the same call conflict, as do borrowing `&s` and moving `s.xs`. This applies to implicit loans too. Move a disjoint part, clone the value that must be kept, or finish the read into a separate local first.
- **Don't overlap a write with a loan.** A call cannot borrow `&mut s.xs` and also borrow `s.xs` or all of `s` for reading. A `Copy` field taken by value may be copied before the call; that differs from lending a whole variable. To avoid overlap, save the old value before taking `&mut`. Distinct fields and elements at known different indices are disjoint.

#### References

A *place* is a variable, a field, an indexed element or a place reached through another reference. `&place` makes a shared reference (`&T`); `&mut place` makes an exclusive update reference (`&mut T`). Read the target with `*r`. A reference can be a local, a parameter, a field of a struct or enum variant, a list element, a boxed value or a result with a `from` bound. An array may hold a struct containing a reference but cannot have `&T` or `&mut T` as its element type. The borrow follows the reference wherever it's held.

```tersus test:check-pass
xs = [1, 2, 3];
r = &xs;              // reads xs where it is
a = size(*r);         // the last use of r
xs.push(4);           // the read borrow has ended
affirm size(xs) = 4;
```

- **A borrow lasts through the last use**, including uses through copies, reborrows and holders. Shared borrows may coexist. Until they end, the place can't be moved, replaced or lent for updating. An exclusive borrow also prevents direct reads and other borrows of the place. Two fields or two elements at known different indices are separate places. An unknown index can overlap any element.
- **A reborrow uses the existing permission.** With `q = &mut x; p = &mut *q;`, update through `p`, not `q`, until the last use of `p`. A write counts as a use: after `p = q;` moves an update reference, `*q = 1;` is invalid. `&mut *w.r` reborrows the target of the reference in `w.r`, not the field. The same rules cover references read from holders or returned by calls.
- **Calls and constructors keep their inputs borrowed while in use.** You can't move `s` into a struct and also put `&s.xs` in it. Forward an incoming update parameter as `g(r)` or `g(&mut *r)`; either reborrows it. To lend it for reading, pass it to a read parameter directly or as `&*r`. The reborrow normally ends when the call returns. A result that borrows from it, including a holder, can keep the loan alive.
- **References can't be installed in caller storage.** This includes writes through `self`, an update parameter or a reference held by a parameter, even after moving the holder locally. Writing a number through `*w.r` is different from storing a new reference in `w`. Build and return a holder instead.
- **Indirect calls can extend loans.** When the checker can't rule out reference storage at the call's types, it conservatively accounts for every loan an argument lends or holds. This can affect generic functions, calls through trait bounds and function values. A reachable local holder may keep those loans until its last use. A call that might rearrange references in a caller-owned holder can be refused even without a new input loan. The checker considers update references both passed directly and held inside arguments. Unknown types may contain references; a plain function pointer holds none, whereas a capturing closure has fields for its captures. Generic bodies and their concrete call sites needn't have the same information about possible loans.
- **A read reference is Copy**, including a reference to a List, Box or other owning value. Copying the reference word keeps its pointee targets and extends their borrow through the last use of the copies; it does not copy or move the pointee. An update reference is not Copy.
- **Reading through a reference is a view** of the place (as a field read is): it is not a move, and taking the value for itself (returning `*r`, giving it where a value is taken) is an error for a value that is not Copy: write `clone(*r)`, or replace it through an update reference.
- **Dot calls borrow their receiver as the signature declares.** For `self: &Self`, `x.size()` lends `x` for reading. For `self: &mut Self`, `x.bump(n)` borrows `x` for updating, as in `Counter::bump(&mut x, n)`. The receiver must be a writable place (a variable, a field, an element such as `get(xs, i)`, or a place through an update reference such as `(*r).bump(n)`). A temporary or a place reached through `&T` cannot be borrowed for updating. The borrow starts before the other arguments are evaluated, so `x.bump(x.value + 1)` is rejected; compute the argument before the call. Free and qualified calls still require `&mut` for owned places, and the other arguments of a dot call follow the same rule.

#### Updating through a reference

`&mut T` lends a place for updating. Use `increment(&mut count)` for an owned variable, or method syntax such as `counter.bump(n)` for a mutable receiver. Inside the function, write through the reference rather than rebinding the parameter. `(*p).x = 5;` and `p.x = 5;` both update the field. Direct field and tuple writes obey the same `writes(...)` and `old(...)` rules as explicit dereferences.

```tersus test:check-pass
fn increment(n: &mut Int) -> Int writes(n)
    [{ affirm *n < 100; }]
    [{ affirm *n = old(*n) + 1; affirm return = *n; }]
{
    *n = *n + 1;
    return *n;
};
count = 4;
result = increment(&mut count);
affirm count = 5;
affirm result = count;
```

- **`writes(...)`** after the return type limits which places of the update parameters the function may change (`writes(n)`, `writes(p.x)`). Without it, the function may change each update parameter as a whole. A write outside the declared set is rejected.
- **No reference can be stored through it.** Writing a value that holds a reference through an update parameter is refused. Construct the holder and return it with the appropriate `from` bound instead.
- **`old(...)`** in the output contract refers to the entry state of an update parameter. For example, `old(*n)` is the previous number, and `old(size(*xs))` is the previous length. The latter needs no runtime copy of the list.
- **An update creates a new version.** After `*r = v;` or a call that can write the place, earlier facts refer to its old version. Unaffected fields retain their facts. Reborrows refer to the same place: after `q = &mut x; p = &mut *q; *p = 5;`, a subsequent read through `q` sees `5`, as does `x` once the borrow ends.
- **Aliasing limits precision.** When writing through a reference read from a struct, list or Box, the validator may lose facts about all possible targets. Conversely, changing a possible target can invalidate facts about a holder's references. Use an output contract for precise post-call facts. Native code passes an update parameter by address, so writes go directly to the caller's place; there is no separate writeback step.

#### Returning a reference

A function may give back a reference to a place of one of its parameters: the result is written `-> &T from xs`, and the caller's reference is to the caller's place, frozen while it is live like any borrow.

```tersus test:check-pass
fn headOf(xs: &List<Int>) -> &Int from xs [{ affirm size(xs) > 0; }] [{ affirm *return = get(xs, 0); }] {
    return &get(xs, 0);
};

ys = [10, 20, 30];
r = headOf(ys);
return *r;   // 10; ys cannot be assigned or moved while r is live
```

- **`from` names possible sources.** Use `from xs` for one parameter or `from (a, b)` when the function chooses between them. With just one reference parameter you can omit `from`; with several it's required. A local variable can't be the source. Every possible source stays borrowed while the result is live.
- **`*return` in a contract** describes the target of the returned reference. Here the promise connects that target to the first element of the caller's list.
- A reference result can be read, lent again or returned by a function with a compatible `from`. With `-> &mut T from xs`, the caller can also write through the result. A trait method uses the trait's declared `from`. Indirect calls with reference results aren't validated because `fn` types don't carry `from`. The top-level program can't return a reference.
- Native code returns the address of the place. For a Box, `&b` borrows the handle and `&*b` borrows the payload. Native code supports sized non-array payload borrows, including a Box field or list element reached without an intermediate Box traversal. It doesn't provide a borrowed whole-array view through a Box. Cloning the unboxed sized array still materializes the array. Use `BoxSlice<T>` from `std::slice` (also in the prelude) for a runtime-sized heap buffer.

#### Holding references in a struct

A field of a struct may be a read reference, so a value can hold the ends of what it looks at:

```tersus test:check-pass
struct Window { first: &Int, last: &Int };

fn ends(xs: &List<Int>) -> Window from xs [{ affirm size(xs) > 0; }] [{ }] {
    return Window { first: &get(xs, 0), last: &get(xs, size(xs) - 1) };
};

ys = [10, 20, 30];
w = ends(ys);
f = w.first;   // the reference the field holds
return *f;     // 10; ys is frozen while w, or a reference read out of it, is live
```

- **The holder keeps the borrow live.** You can't assign or move the targets while the holder, a borrow of it or a reference read from it still needs them. Borrowing a separate owned field borrows only that field. Reading an update reference out of a holder reserves it until its last use. After `p = w.r;`, don't read out `w.r` again or assign through `*w.r` while `p` is still in use. This also applies to list elements and boxes.
- **Returning a holder follows `from`.** Its ordinary reference fields must come from the named parameters. If the result contains permission slots that can hold references, it also keeps loans from other inputs that can lend or hold references.
- **Nesting doesn't end the borrow.** Holders can be passed, nested in structs or enum variants, boxed, or used as list or array elements. This doesn't override the reference-free element requirement for in-place sequence updates. A holder may contain an update reference such as `r: &mut Int` and permit a write through `*w.r`.
- **Shared access stays read-only.** A shared path to an update reference lets you read its target or reborrow it for reading. You can't write through it, reborrow it for updating, move it or pass it by value. This applies through `&Self`, a `for` element, a `match` payload or a Box reached through a shared borrow. If even one incoming path or iteration may have supplied a shared view, the restriction follows the holder and its parts after the join. To update the target, pass the holder by value or lend it with `&mut`. A closure also needs permission to update its capture.
- **Memory permissions carry loans.** `Addr::write` adds the stored value's loans to `Block<T>`. `Addr::take` transfers them to the result and conservatively keeps them on the remaining permission. Splitting, joining or resizing the permission preserves its loans. Freeing the block doesn't end a returned value's own loans. `Addr::get` carries the slot's loans but refuses a slot whose type might contain an update reference; use `Addr::take` instead. An `extern fn` can't accept a `Block` whose slots may hold references or return a value that may hold a reference.

Native validation supports holders with one stable mutable scalar reference leaf,
fixed variants, owned nesting and concrete finite List/Box member paths. A
by-value holder does not gain permission to mutate its own storage
or use `old` as though it were an update parameter. Calls give changed pointees
fresh logical values; precise postvalues come from verified output contracts.
Owner and dependent-holder invariants are checked on pointee writes. Unknown
aggregate/index mutation paths, unsupported multi-leaf layouts and unsized
references are refused.

## Moves, Clone And Copy

Taking a value by ownership copies it if its type is `Copy` and moves it otherwise. This applies to by-value calls, assignments, returns and putting values in a struct, list or `Box`. `Int`, other fixed-width integers, `Byte`, `Bool`, function pointers and shared references are `Copy`. Lists, boxes and mutable references aren't.

A move leaves the old binding without a value. Even a read such as `size(xs)` is then invalid:

```tersus test:check-fail
// error: xs was moved
xs = [1, 2, 3];
ys = xs;
n = size(xs);
```

To keep the original, clone **before** the move:

```tersus test:check-pass
xs = [1, 2, 3];
ys = clone(xs);
ys.set(0, 9);
affirm first(xs) = 1;
affirm first(ys) = 9;
```

A use must be valid on every path that reaches it. Moving a value on one branch or in an earlier loop iteration can invalidate a later read. Assigning a fresh value restores the binding. `xs.push(1)` merely borrows `xs` for updating; it doesn't move the list. Moving a field out of an owned struct can leave other fields usable, but not the struct as a whole.

**Explicit cloning.** `clone(x)`, `x.clone()` and `Clone::clone(x)` request a clone. The [trait](lib/std/core/ownership.tersus) requires `affirm return === self;` (proof identity, not just user-defined equality). The standard trait is imported unless the program declares its own. Primitive words, addresses, plain functions and shared references can be copied directly. Copying a shared reference still points at the same place. It doesn't clone the pointee or duplicate an exclusive permission.

[List, array and Box implementations](lib/std/core/clone.tersus) require `Clone` elements. For a struct or enum, `impl Clone for T { };` generates field-by-field cloning for the active constructor. Every field must implement `Clone`. A custom body must prove the trait contract. Linear values cannot be cloned; a type with `Drop` cannot be `Copy` (see [Drops](#drops)).

**Implicit copying.** `impl Copy for T { };` requires `Clone` and `Copy` fields. An array of `Copy` elements is itself `Copy`. A generic `Pair<T>` with the corresponding implementations can be `Copy` for `Int` but not for `List<Int>`.

```tersus test:check-pass
struct Point { x: Int, y: Int };
impl Clone for Point { };
impl Copy for Point { };
p = Point { x: 1, y: 2 };
q = p;
return (p.x, q.y);
```
**Views and owned elements.** Reading a field, `get(rows, i)`, `first`, `last`, a `Box` payload, a `match` subject or a `for` source needn't take ownership. `row = get(rows, i);` can name a non-`Copy` view for later reads. You can't move the element out of a list that still holds it, or a field out of a lent owner. Use `clone(get(rows, i))` or `clone(p.name)` to get an owned value.

- A direct clone of a place lends it to `Clone` without first cloning its owner or making an extra clone of the selected part. Each custom `Clone` on that path runs once, including in a derived implementation. Index expressions run left to right before borrowing the element. If an index expression changes the collection, selection uses the updated collection. A variant field still needs proof of its tag. A user-defined function called `get` is a call, not an indexed place: its result is evaluated before cloning.
- A terminal Box field can be lent as a handle. For a non-array payload with a lent `Clone` implementation, `clone(Box::unbox(place))` borrows the pointee of a stable Box place through `&*place`. It doesn't first clone or consume the Box. Recursive derived and library Box clones visit each child once. A `Box<Array<T, N>>` holds the whole array in one slot. A `BoxSlice<T>` uses list storage instead. Other Box traversals and named intermediate views follow the ordinary materialization rules. Incidental native copies aren't additional logical clones; two explicit calls still request two clones. For a shared reference, `clone(r)` copies the reference and `clone(*r)` clones its target.
- **Struct updates.** `P { n: 5, ..clone(p) }` clones only the omitted fields. Those fields must implement `Clone`, not necessarily `P`. Without `clone`, the omitted fields are taken from the base by value.
- **`array(n, x)`** requires `x`'s type to be `Copy` (making `n` bitwise copies of `x`). **`Array::filled(n, x)`** (inline `Array<T, n>`) and **`BoxSlice::filled(n, x)`** (heap `BoxSlice<T>`) are standard-library constructors for any `T: Clone`, calling `x.clone()` `n` times and moving `x` in.
- **Type parameters.** Cloning a generic `T` requires `T: Clone` or `T: Copy`. A function such as `fn twice<T: Clone>(x: T) -> List<T>` uses the actual type's implementation when specialized. A call with a non-`Clone` type is rejected. `array(n, x)` needs `T: Copy`, whereas `Array::filled` and `BoxSlice::filled` need `T: Clone`. In [storage.tersus](lib/std/core/storage.tersus), operations that clone elements (`listGet`, `listFirst`, `listLast`, `listSliceCopy`, `listExtend`) declare the bound explicitly. These are distinct from reading a view.
- **Views require undisturbed owners.** While a non-`Copy` view is live, the owner can be read or lent for reading, but not reassigned, moved, lent for updating or mutated through a reference. This includes views through fields, casts, `Box::unbox`, `for` sources and `match` subjects. A non-`Copy` local can't mix owned values and views, or views of unrelated owners. Give each view a separate name or clone it.

For example, pushing to the source of a loop would change it while the loop still needs it:

```tersus test:check-fail
// error: xs is lent for updating here while the list of the for loop still looks at xs
xs = [1, 2, 3];
for x in xs {
    xs.push(x);
};
```

To append exactly the original elements, iterate over a snapshot:

```tersus test:check-pass
xs = [1, 2, 3];
for x in clone(xs) {
    xs.push(x);
};
return xs;
```

The move check runs after type checking and lowering, before proof validation. A move diagnostic identifies the function and source locations of the move and invalid use. The same pipeline checks and validates `lib/std/core/storage.tersus`.

## Validation Statements

For a runtime check, use [`std::testing`](TESTING.md). `expect(x > 0);`
checks the current value when the program runs. It gives the validator no
proof of `x > 0`, so it cannot replace an `affirm` or a branch guard.

Validation statements are checked before execution and erased before code generation. See [Writing Tersus](WRITING_TERSUS.md) for worked examples and [Debugging proofs](PROOF_HELPER.md) for inspecting a refusal.

### `affirm`

`affirm` requires a proof to be entailed by the current proof context, and once proved it is added to the context as a fact. That matters when the proof links terms that the heuristics only know are related by arithmetic: after `affirm i = size(l) - 1;`, `get(l, i)` and `get(l, size(l) - 1)` are the same term. The proof may be present directly or match through known equalities, including equalities between the parts of a term: if `s = k` and `size(k) = l` are known then `size(s) + 1` is known to equal `l + 1`, with no `rewrite` needed to say so.

```tersus test:check-pass
x = 5;
affirm x = 5;
```

Proofs use expression-like syntax. Variables refer to symbolic values tracked by the validator. Concrete values can appear directly.

```tersus test:check-pass
xs = [3, 6];
affirm size(xs) > 0;
x = first(xs);
y = x + 1;
affirm y = x + 1;
```

When an `affirm` (or a contract check) cannot be proved, the error shows the failed proof in this same syntax:

```
Validation failed: Could not prove: size(xs) > 0 (in main)
```

#### Scoped proof blocks (`affirm ... by { ... };`)

A function-body `affirm` may carry a scoped proof block `by { ... }` (standalone or pointwise quantified):

```tersus
affirm P by {
    define step = ...;
    affirm Q;
};

affirm forall i in lo..hi: P(i) by {
    if i < split {
        affirm P(i);
    } else {
        affirm P(i);
    };
};

affirm forall i in lo..hi where G(i): P(i) by {
    ...
};
```

- Inside `by { ... }`, only local `define x = expr;` (pure proof expressions), `affirm Q;` (including bounded nested `affirm ... by { ... };`), bare checked lemma calls `lemma(arg1, arg2, ...);` targeting independently checked pure terminating non-consuming `ghost fn` lemmas (both `-> ()` and pure scalar-returning `ghost fn`, including concrete generic instantiations inferred at the call site), and exhaustive `if cond { ... } else { ... };` (including `else if ... else` chains) are allowed. Runtime `fn`, `extern fn`, closures, trait/dynamic dispatch, mutating/effectful `~` functions, `ghost` bindings, `let`, mutation, `&mut`, permission/nested-linear consumption, `assume`/`axiom`, loops, early exits (`return`/`break`/`continue`), explicit call-site `<T>` syntax, and `if` without `else` are rejected.
- Every `get`/`at` read, divisor, enum projection (`as`), and pure ghost call precondition inside `define`, `affirm`, bare lemma calls, and `if cond` is checked under the facts available at that point before any branch outcome or callee postcondition is assumed. Proof-only call edges inside `by { ... }` are included in recursion cycle detection and `shrinks` termination/decrease checks (both direct and mutual recursion require a valid decreasing measure). For `forall ... by`, outer range bounds are checked before introducing the arbitrary index `i` and checking guards in order.
- Sibling `then`/`else` branches rewind validator state between branches so branch-local definitions, lemma postconditions, and facts never leak across branches. Every reachable leaf branch must establish the target (`P` or `P(i)`).
- On block exit, all inner locals, definitions, lemma postconditions, facts, templates, variants, and recipes are restored; only `P` (or the stated universal) escapes into the outer scope. Scoped proof blocks and their lemma calls are ghost-only, attach zero runtime loans to runtime owners, and emit zero runtime instructions.

### `forall`

`forall` states a fact about every index in a range, for use in `affirm`, contracts and loop invariants. The validator can both prove and use a `forall`. Evaluation ignores it like any validation statement.

```tersus test:check-pass
l = [0, 0, 0];
n = size(l);
affirm forall j in 0..size(l): get(l, j) = 0;
affirm forall j in 0..size(l) where get(l, j) >= 0: get(l, j) < n;
affirm forall j where j >= 0, j < n, j != 2: get(l, j) = 0;

fn identity(x: Int) -> Int [{}] [{ affirm x >= 0 => return >= 0; }] {
    return x;
};
```

- `forall j in lo..hi: P` is shorthand for `forall j where j >= lo, j < hi: P`, so the range is half open. `forall j in lo..hi where g1, g2: P` adds extra guards to the range, and `A => B` (or `A && B => C`, `A => B && C`, `A => B => C`) writes an implication (inside `forall`, its antecedent folds into the guards; outside `forall`, it is checked by assuming the antecedent in a scoped check and proving each consequent conjunct, and assumed as a zero-index template).
- Variant-guarded implications (`x is E::V => P((x as E::V).f)`) allow input contracts, output contracts, and struct invariants to state facts conditioned on an enum variant. While checking the consequent, `x is E::V` is assumed so `(x as E::V).f` is safe and non-matching paths satisfy the clause vacuously; at a call site (or struct read), the caller discharges the guard via `is`, `match`, or a known constructor (`E::V { ... }`) to obtain `P((x as E::V).f)`. When a direct check or loop `shrinks` bound does not hold from the goal's local slice alone, the validator also pulls in the guard facts of relevant zero-index implications (including variant-guarded postconditions over `&mut` parameters) within a bounded slice extension.
- `forall j where g1, g2, ...: P` holds `P` for every `j` for which all the guards hold. A guard is any relation.
- `pred name(p1, p2) [{ affirm ...; }];` declares a named proof-only contract predicate with distinct parameters, expanded before type checking wherever `affirm name(a1, a2);`, `assume name(a1, a2);`, `forall i in lo..hi [where ...]: name(...)`, `forall i in lo..hi where name(...): ...`, `name(...) => Q`, or `Q => name(...)` appears (in struct invariants, function contracts, loop invariants, or function bodies). Free names and imported declarations inside a `pred` resolve at its definition site (so caller shadowing never captures free names or inner `forall` binders), while actual arguments resolve at the use site. Only resolved, nonempty, assertion-only `pred` declarations are accepted: empty bodies, `define`, `rewrite`, `assume`, recursive or mutually-recursive expansion, wrong arity, unresolved names, value-expression uses (such as `!P(x)`), nested `forall` inside `forall` or `=>`, and implication clauses (`=>`) inside an implication premise or `forall` guard are rejected with a compile error and source location. In `P(args) => Q`, all expanded clauses of `P` are conjoined together as premises; in `Q => P(args)` and `forall i in lo..hi [where G(i)]: P(args)`, all expanded clauses are checked in declaration order under the same scope/binder (so an earlier bound or `is` check may guard a later read or `as` projection, while a later clause never justifies an earlier invalid read). `pred` emits zero runtime code and remains valid as an ordinary variable name.
- To prove a `forall` (in `affirm`, an output contract, or a loop invariant) the validator takes an index that meets the guards, and proves the body for it from everything it knows. So `affirm forall j in 0..3: j < 3;` holds, a narrower range of a known `forall` holds when its bound is known to be within the original one, and an empty range holds for any body. Nothing proved inside that check is kept, so after `affirm forall j in 3..3: 1 = 2;` the check `affirm 1 = 2;` is still rejected, and so is a fact the body needed, such as `x != 0` for `10 / x`. Once a body `affirm forall ...;` succeeds, the proved `forall` itself is kept for subsequent checks in that function. If the body does not follow directly, the validator saturates and splits cases, as described in the next item. The name of the index does not matter. A `forall` cannot be passed to a rewrite rule as an argument.
- A `forall` is used at the elements a proof reads. Where it is assumed (an input contract, a loop invariant, a call's output contract, a proved body `affirm forall`, an axiom, or a struct invariant on elements of `List<S>`), the path keeps it (deduplicated structurally), with the values of the names it mentions. When a check does not follow from what is known, the validator saturates: it filters kept templates by relevance to the `get` reads in the slice (up to 32 matching templates, plus zero-index implications), instantiates each at each `get(l, t)` in the facts whose list is the forall's list, and adds `P` at `t` when the guards hold there. The frames of `set` and `push`, and facts that two lists agree over a range, are used the same way. It repeats in rounds while new instances appear, but only at indexes that the facts or the goal name, or that an instance made from those. So an agreement such as `get(l, get(l, i).next).prev = i` is used at the node a link leads to once, and does not feed itself. An instance missing exactly one guard (a `set` leaves out its index, a `push` its new element) is split on: the check must hold in each case (equal and different, or below, equal and above), up to eight levels deep. That is how `examples/linked_list.tersus` shows that inserting a node keeps `prev` and `next` in agreement, with no help from the program. So with `forall j in 0..size(l): get(l, j) = 0` and `0 <= i < size(l)` known, `get(l, i) = 0` follows. When the body of a `forall` is an expression of the index rather than an element of another list (`get(out, j) = get(a, j) + get(b, j)`), that expression is the element of a list of its own, so `push` and the loop that builds a list carry it.
- `j` is bound in the guards and in `P`. Other names refer to variables as usual, and `forall` does not nest.
- `assume false;` makes every subsequent goal on that path vacuously true. It introduces trust, not evidence of unreachability. Use `affirm false;` if the validator should prove the path impossible.
- A refusal may name the context (`[output contract]`, `[invariant of <Struct>]`, `[calling <callee>]`) or a search cap (`[validator limit: ...]`). Use `./tersus proof explain <file>` to inspect the first refusal, then rerun `./tersus check <file>` after editing.

### `define`

`define` introduces a proof variable by validating an expression and recording equality between the new proof variable and that expression.

```tersus test:check-pass
xs = [1, 2];
define s = size(xs);
xs.push(3);
affirm size(xs) = s + 1;
```

Proof variables are especially useful in function contracts, where they can be exported from input or output validation sections. A contract `define` may not collide with `return`, a function parameter, another non-function binding already in contract scope, or an earlier contract `define` of the same function. Contract `define` clauses are checked in clause order (earlier `affirm` and `rewrite` clauses are in scope; later clauses are not): callers must prove every input `define` well-defined (such as nonzero divisors for `/` and `%`, bounds, and callee preconditions), and providers must prove every output `define` well-defined on every normal return, even when no later `affirm` references that name.

Inside a function body, a `define prev = expr;` snapshot of a ref-free, non-linear value type (no references, `Block<T>`, `CellPerm<T>`, `RawCell<T>`, `linear` types, or nested permission/reference payloads) may be borrowed read-only as `&prev` (or `&prev.field`) directly as an argument to a `ghost fn` call:

```tersus test:check-pass
ghost fn sameLength(before: &List<Int>, after: &List<Int>) -> Int
    [{ affirm size(before) = size(after); }]
{
    return 0;
};

xs = [1, 2];
define prev = xs;
xs.set(0, 99);
sameLength(&prev, &xs);
affirm get(prev, 0) = 1;
```

The snapshot `prev` retains its exact pre-mutation logical value and length across subsequent mutations (`set`, `push`), moves, or drops of the runtime owner `xs`, attaches zero loans to `xs`, and erases completely before ownership analysis and LLVM IR emission (emitting zero runtime instructions and zero implicit clones). Mutable borrows (`&mut prev`), assignments to `prev`, passing `prev` by value, capturing `prev` in a closure, passing `&prev` to any non-ghost function, storing `&prev` in a variable or struct, returning `&prev`, and borrowing any `define` snapshot whose type contains a reference, permission, or linear payload are all rejected at compile time.

### `rewrite`

`rewrite` applies a named proof-engine rewrite rule or a user-defined axiom/proof rule.

```tersus test:check-pass
x = 5;
y = x + 1;
rewrite eqToGtZero x;
rewrite refl x = 5;
rewrite eval y;
rewrite evalAll;
affirm y = 6;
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

The following example is deliberately unsound. The validator accepts `5 = 1` because the axiom says so. Use `./tersus assumptions examples/rules.tersus` to locate this trust point in the runnable example.

```tersus test:check-pass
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

```tersus test:check-pass
// A proof rule must establish its output for every allowed input.
proof positiveSuccessor(x) [{ affirm x >= 0; }] [{ affirm x + 1 > 0; }] {
    affirm x + 1 >= 1;
};

x = 5;
rewrite positiveSuccessor x;
affirm x + 1 > 0;
```

Rule names share one validation rule namespace. Defining the same name twice fails validation. Rule bodies contain validation statements only.

Rule declarations and applications obey three additional rules:

- **Binding parity and closedness.** Rule formal parameters must be distinct. A `define` inside a rule's input contract, body, or output contract may not shadow a formal parameter or an earlier `define` in scope. A `proof` rule's output contract is checked against its formal parameters and input-contract definitions only (retaining facts proved by the body, never body-local variable bindings), so body-local helper `define`s can establish facts about formal parameters without leaking body-only names into the output contract. Neither `proof` nor `axiom` input/output clauses may reference unbound ambient variables from the caller's environment. At a `rewrite` site, every rule argument is evaluated once (including definedness checks even for unused parameters) and bound into an isolated rule-local environment, so caller names cannot be captured by `forall` binders inside a rule's clauses.
- **Complete proof coverage.** Every declared `proof` rule must encode and pass validation; an unencodable `proof` rule fails validation rather than being skipped. Explicit `axiom` declarations remain trusted and attributed by `tersus assumptions`.
- **Acyclicity.** Rewrite dependencies across rule input contracts, bodies, and output contracts must be acyclic; direct self-rewrites and mutually recursive rule cycles are rejected before any rule is assumed.

## Function Contracts

Function definitions can include validation contract sections between the argument list and body:

```text
fn name(arg1: Type1, arg2: Type2) -> ReturnType [{ input validation }] [{ output validation }] shrinks e {
    body
};
```

Both contract sections are optional. If one contract section is present, it is treated as the input contract. To specify only an output contract, write an empty input contract first:

```tersus test:check-pass
fn identity(i: Int) -> Int [{}] [{ affirm return = i; }] {
    return i;
};

x = identity(4);
affirm x = 4;
```

A caller knows a function by its contracts alone. The validator does not read the body of a callee for facts, and it does not run a callee when the arguments are known, so `fn id(n: Int) -> Int { return n; }` promises nothing and `x = id(3); affirm x = 3;` is refused until `id` says `affirm return = n;`. The body is checked against the contracts once, where the function is defined, and can change without changing which callers are valid. (The builtins are the exception: their contracts are in the standard library, and a builtin on known values is evaluated.)

Input contracts are checked at call sites before the function body's exported proofs are instantiated. They are also assumed while validating the function body. Any `define` in an input contract is evaluated once on the entry argument values (before any `&mut` parameter updates and isolated from the caller's ambient proof definitions).

Output contracts are validated on every normal return after the body has been validated. Proofs involving argument names, `return`, and proof variables defined in the input or output contract can be exported to callers. Inside the function body, entry contract definitions begin in ordinary lexical scope and may be shadowed locally by a body `define` or a nested call's exported `define` for subsequent body statements, but output contract checks always read the immutable entry contract definitions rather than body-mutated exports. At direct call sites, output contracts likewise see the callee's saved entry definitions alongside post-call `&mut` values, `old(...)` snapshots, and `return`, and on normal return the callee's entry and output definitions are exported to the caller without replaying entry expressions in the post-call environment or disturbing unrelated caller exports.

This function promises two things the caller uses: the first element is the result, and the input length `s` is positive. Remove the promise about `return` and the caller can no longer prove `y = 3`.

```tersus test:check-pass
fn getFirstWithSize(lst: &List<Int>) -> Int
    [{ define s = size(lst); affirm s > 0; }]
    [{ affirm return = first(lst); affirm s > 0; }]
{
    return first(lst);
};

x = [3, 6, 9, 12];
y = getFirstWithSize(x);
affirm y = 3;
affirm s > 0;
```

A contract can contain a `forall` (see `forall` above). In an input contract it is proved at every call, and assumed in the body. In an output contract it is proved after the body, and instantiated for the caller with the actual arguments and the result:

```tersus test:check-pass
fn keep(l: List<Int>) -> List<Int> [{ affirm forall j in 0..size(l): get(l, j) = 0; }] [{ affirm forall j in 0..size(return): get(return, j) = 0; }] {
    return l;
};
```

See `examples/forall_facts.tersus`.

### Functions In Contracts

A contract can call a function of the program. The call is checked and used exactly as a call in the code is: its arguments have to meet the input contract of the function, and the value of the call has the facts the function promises about its result.

The input ranges below let both the multiplication in the body and the calls in the contract stay within `Int`. The caller must establish the bounds before it uses `double`.

```tersus test:check-pass
fn double(x: Int) -> Int
    [{ affirm x >= 0; affirm x <= 4611686018427387903; }]
    [{ affirm return = x * 2; }]
{
    return x * 2;
};

fn quadruple(a: Int) -> Int
    [{ affirm a >= 0; affirm a <= 2305843009213693951; affirm double(a) > 4; }]
    [{ affirm return = double(double(a)); }]
{
    return a * 4;
};

x = quadruple(3);
affirm x = 12;
```

- **What it knows about the call is the promise of the function**, never the body: `double(a)` is a term with the facts `double(a) = a * 2` that `double`'s output contract gives, as `x = double(a)` in the code would be. A function that promises nothing leaves `double(a)` unknown.
- **The arguments meet the input contract where the call is written.** `affirm pos(a) > 4;` with a `pos` that asks for `x > 0` needs `a > 0` first (`Could not prove: x > 0`), in an input contract, an output contract, an `affirm` or a loop invariant. A proof cannot call a function that may not terminate (`~`).
- **No update-capable calls in proofs or termination measures.** Proof-only expressions (`affirm`, `assume`, `define`, contracts, loop invariants, `forall` bodies) and `shrinks` measures do not execute at runtime and may not call update-capable functions — any function with `&mut` parameters, `writes(...)` targets, parameters holding mutable references (such as a struct containing `&'a mut T`), or mutable/one-shot closures (`Fn(&mut self, ...)` / `Fn(self, ...)`). Pure functions taking values or shared references (`&T`) remain allowed in proofs and measures; update-capable functions remain callable as ordinary executed calls.
- **The name is a function of the program**: `f(x)`, `Type::f(x)` and `Trait::f(x)` for an impl (the first when the function is not in an impl, the other two as in the code; `<Type as Trait>::f(x)` is written in full). A function with types or sizes (`fn count<T>(s: &V<T>)`) is called without them, as in the code. `x.f()` is not written in a contract.
- In a proof use read-only operations such as `size(v)` and `get(v, i)`. Call mutating operations such as `v.push(x)` in the body and state their effects using the new value and a snapshot.
- **What a promise can say of a result stays true for any caller**: the function's output contract is exported with the calls it makes, so a caller learns `count(return) = count(s) + 1` from a function that promises it.

### A linked list in an array

Lists of structs hold data structures without references: the links are indexes. A doubly linked list is a `List<Node>` whose nodes name their neighbours by index, and what the validator can establish about it is that it is well formed. If every link of every node is a valid index, following a link with `get` can never fail, and an operation that keeps that true can be called safely. If the two directions agree, the node after `i` has `i` before it, and the node before `i` has `i` after it.

```tersus test:check-pass
struct Node { value: Int, prev: Int, next: Int };

fn walk(nodes: &List<Node>, start: Int, steps: Int) -> Int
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

[linked_list.tersus](examples/linked_list.tersus) also inserts a node after another one (a `push` and two `set`s). Its `wellLinked` predicate groups six `forall` clauses. Four bound `next` and `prev` from below and above. The other two require the links to agree in both directions. This fragment belongs inside the predicate:

```text
affirm forall i in 0..size(nodes): get(nodes, get(nodes, i).next).prev = i;
affirm forall i in 0..size(nodes): get(nodes, get(nodes, i).prev).next = i;
```

The validator proves that the insertion preserves all six clauses. The proof is a case analysis: for an arbitrary `i`, its neighbour is compared with `p`, `q` and the new index `n` (about six nested splits), and in each case the facts about the updated elements decide the goal. `examples/rejected/linked_list_link_out_of_range.tersus` is an insertion whose new node links one past its own index, and `examples/rejected/linked_list_link_disagrees.tersus` is one that forgets to point the old next node back at the new node, which keeps every link in range but breaks the agreement.

A forall is instantiated at the indexes the program reads, and an instance that mentions a further `get(l, k)` could be instantiated again at `k` without end. The search therefore instantiates foralls only at indexes that appear in the facts and the goal, or in one instance of a forall (the instance an agreement forall makes at `i` contains `get(l, i).next`, which is used, but the instance made at that is not). A proof that needs a deeper chain of instances needs the middle step as an `affirm`.

## Arithmetic

The expression `i + 1` in a proof denotes a mathematical sum. The same expression in a function body must fit the runtime type. For an `Int`, the greatest legal input to this increment is one less than the largest signed 64-bit integer:

```tersus test:check-pass
fn add1(i: Int) -> Int
    [{ affirm i < 9223372036854775807; }]
    [{ affirm return = i + 1; }]
{
    return i + 1;
};

x = add1(41);
affirm x = 42;
```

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

```tersus test:check-pass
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

```tersus test:check-pass
s = 3;
affirm s > 0;           // no rewrite eqToGtZero needed
y = s + 1;
affirm y != s;
```

`*` and `/` bind tighter than `+` and `-`: `2 + 3 * 4` is `14`. `/` rounds down (`-7 / 2` is `-4`). Integer literals can be negative (`x = -4;`, `[-1, 2]`, `3 - -2`). Dividing needs a divisor the validator can show is non-zero, checked like the index of `get`; evaluating `1 / 0` is an error, and so is a result that does not fit in `Int` (see Integers).

```tersus test:check-pass
fn average(total: Int, count: Int) -> Int [{ affirm count > 0; }] [{ }] {
    return total / count;
};
```

See `examples/arithmetic.tersus`.

A goal `x != y` is proved when `x < y` or `x > y` is, and a fact `x != y` is used the other way: when `x <= y` is known too, `x < y` is, which an `i != n` loop condition needs to keep `i` below `n`. Contradictory facts, such as the guard of an unreachable branch, prove every comparison.

## Arrays

`Array<T, N>` holds `N` elements of one type. The size is a constant and part of the type. The elements sit inline, whether the array is a local, a field or an element of another collection. The array needs no separate allocation, though its elements may own storage (see Elements that own something).

```tersus test:check-pass
a = array(4, 0);          // #[0, 0, 0, 0]: four copies of 0, an Array<Int, 4>
b = #[5, 6, 7];           // an array written out (the elements are literals), an Array<Int, 3>
c = a;                    // copy the four Ints
c.set(1, 9);              // update c in place: #[0, 9, 0, 0]
affirm get(a, 1) = 0;
return get(c, 1) + size(b) + first(b);   // 17
```

- **The size is a constant.** `array(n, x)` requires a `Copy` element. Use a compile-time size such as `4`, a named `const`, arithmetic on numbers (`array(2 * 3, 0)`) or a size parameter. `n = 3; array(n, 0)` is an error. The arithmetic is the program's, so each step has to fit in an `Int` and a divisor cannot be 0 (`array(9223372036854775807 + 1 - 9223372036854775807, 0)` is refused for the overflow, not folded to 1). The size cannot be negative, and an array is limited to 8192 words in the compiler's frame-size accounting, including nested arrays. `array` cannot be used as a value (`h = array;`).
- **The type says the size, and so does the validator.** The validator knows `size(a) = N` for every local of the type `Array<T, N>` wherever it came from (a parameter, a result, a loop that sets it, a row of a grid), so a contract or a loop invariant never has to repeat it, and `get(a, 3)` on an `Array<Int, 4>` needs no extra bounds assertion.
- **The same indexing operations as a list, minus `push`.** `get` and `set` need an index in range; `first` and `last` need a nonempty array. `c.set(i, x)` (or `set(&mut c, i, x)`) changes `c` in place and leaves its other elements alone. It does not return an array. Use `getRef` to borrow an element and `getMut` to update it through a reference. `array(n, x)` establishes `forall j in 0..n: get(return, j) === x`. `=` and `!=` compare arrays of the same type element by element when the elements implement `Eq`. There is no `push`: the size never changes.
- **`Array::fromList(xs)`** consumes `xs` and moves its elements into the array in order. It does not clone them. The expected result type supplies the size, as in `let a: Array<Int, 3> = Array::fromList([1, 2, 3]);`. The validator must prove that the list has that many elements, including when the size is a parameter. Write `Array::fromList` as a call, not a function value.
- **Arrays nest.** `Array<Array<Int, 3>, 2>` is two rows of three, six words in one block. `get(m, 1)` is a row (a Copy value, as the elements are), and `m.set(1, row)` replaces one.
- **A value, not a reference.** An array of Copy elements is Copy, so passing it by value to a function gives the function a copy and it cannot change the caller's array; an array of anything else is moved (borrow `&a` to read it, or use `clone(a)` for an independent copy if the elements implement `Clone`). A function returns an array by value.

A function names the size in the types of its parameters and result. The loop bounds also prove that `i * i` fits in an `Int`:

```tersus test:check-pass
fn squares() -> Array<Int, 5> {
    out = array(5, 0);
    i = 0;
    while i < 5 [{ affirm i >= 0; affirm i <= 5; }] shrinks 5 - i {
        out.set(i, i * i);
        i = i + 1;
    };
    return out;
};

fn middle(a: &Array<Int, 5>) -> Int { return get(a, 2); };

x = squares();
return middle(&x);   // 4
```

See [examples/arrays.tersus](examples/arrays.tersus) for a grid and a dot product. Knowing the length proves the indexes are safe, not that arbitrary `Int` products or sums fit. That file explicitly uses wrapping arithmetic for the dot product. Native array layout depends on the element type: an `Array<Int, 5>` occupies five 8-byte words, whereas an `Array<Byte, 5>` holds five bytes. A returned array prints like a list, for example `[0, 9, 0, 0]`.

Fixed-size arrays always require a size (`Array<T, N>`); unsized `Array<T>` and `Array<T, ?>` are not part of the language. For a fixed-length heap-allocated buffer whose length is decided at runtime, use `BoxSlice<T>` (in `std::slice` and re-exported in the prelude):

```tersus test:run-eq
// stdout: (4, 0)
fn countZeros(a: &BoxSlice<Int>) -> Int {
    count = 0;
    i = 0;
    while i < a.len
        [{ affirm i >= 0; affirm i <= a.len; affirm count >= 0; affirm count <= i; }]
        shrinks a.len - i
    {
        if *a.atRef(i) = 0 { count = count + 1; };
        i = i + 1;
    };
    return count;
};

n = 3 + 2;
five = BoxSlice::filled(n, 0);
five.setAt(1, 2);
fixed = BoxSlice::fromArray(#[1, 2, 3, 4]);
return (countZeros(&five), countZeros(&fixed));   // (4, 0)
```

- **`BoxSlice::filled(n, x)`** makes `n` copies of `x` on the heap (`T: Clone`), with `n >= 0` decided at runtime (`return.len = n` and every element equals `x`).
- **`BoxSlice::empty()`** creates an empty `BoxSlice<T>` (`return.len = 0`) with no `Clone` bound or element value required.
- **`BoxSlice::fromArray(a)`** clones the elements into list storage (`T: Clone`); **`BoxSlice::fromList(xs)`** takes the list directly. The corresponding `From` impls have the same bounds. `s.intoList()` consumes the slice and returns its list; `s.asRef()` borrows `&List<T>`.
- **`BoxSlice<T>` implements `Sequence<Elem = T>` and, when `T` does, `Clone` and `Eq`**, and exposes a verified `pub len: Int` field (`len = size(data)` and `len >= 0`), so struct invariants and contracts can reason directly about `s.len` and the bounds for `s.atRef(i)` and `s.setAt(i, x)`.
- **Fixed-size `Box<Array<T, N>>`** remains an ordinary `Box` holding a fixed-size array whose size `N` is part of its type. See [examples/box_array.tersus](examples/box_array.tersus) for conversions and a loop that fills a slice with squares.

An array can be a field of a struct or enum, or an element of a list. In [examples/array_data.tersus](examples/array_data.tersus), `Image` has `pixels: Array<Int, 4>`, `Tile` has variants with different array sizes, and the board is a `List<Array<Int, 2>>`. The pixel array is `Copy`: `px = img.pixels; px.set(0, 9);` changes only `px`. A struct update with `..base` can then build a new image around the changed pixels. The array sits inline in the struct, variant or list storage.

### Size parameters

A function can be written for arrays of any size. `fn matches<n>(...)` declares one size `n` shared by both parameters. A function can also have several sizes, as in `fn grid<rows, columns>(...)`. Here `count <= i` proves that adding one to the count is safe whenever `i < n`:

```tersus test:check-pass
fn matches<n>(a: &Array<Int, n>, b: &Array<Int, n>) -> Int {
    count = 0;
    i = 0;
    while i < n
        [{ affirm i >= 0; affirm i <= n; affirm count >= 0; affirm count <= i; }]
        shrinks n - i
    {
        if get(a, i) = get(b, i) { count = count + 1; };
        i = i + 1;
    };
    return count;
};

return (matches(#[1, 2, 3], #[1, 5, 3]), matches(#[2], #[5]));   // (2, 0)
```

- **A call does not write the sizes.** The first call makes `n` 3, the second makes it 1. Every use of `n` must agree. A size that no argument decides is an error (`fn f<n>() -> Int` cannot be called). Call the generic function directly rather than assigning it to `h = matches`. Methods can also declare sizes, as in `impl S { fn f<n>(a: Array<Int, n>) -> Int { ... }; };`.
- **A size is an `Int` in the function.** The body and the contracts read it as a variable (`i < n`, `affirm n > 0`), and `array(n, x)` makes an array of it, with the size `n` in its type (the result type can say so: `-> Array<Int, n>`). It cannot be assigned, and a size in a type takes no arithmetic: `array(n + 1, 0)` is an error, since a size is a constant or a size parameter, which also keeps the number of copies finite.
- **The body is checked for a general `n`.** The validator knows that `n` is nonnegative and that `size(a) = n` for every `a: Array<Int, n>`. If the body needs more, such as `n > 0` for a call to `first`, the caller must prove the corresponding precondition. Callers use the function's contract, not its body.
- **Native code is made for each size.** An array is held inline, so a program that runs has a copy of the function for each list of sizes it is called with (`matches<3>` and `matches<1>` above), with the sizes replaced by the constants. A size that a function passes on to another it calls is one of its own sizes, which the copy of it has replaced.

The limit of an array held in a frame (8192 words) is checked for a size that is a constant when the program is checked, and for one that comes from a size parameter when native code is made for that size: `fn f<n>(a: Array<Int, n>) { b = array(n, a); ... }` called with `array(8192, 0)` builds an array of 8192 arrays of 8192 words, which native compilation for `tersus run` or `tersus build` refuses, naming the copy of the function (`f<8192>`). When native code is made, the limit also applies to every value a frame holds, so a tuple or struct of arrays that together take more than 8192 words (`(Array<Int, 8000>, Array<Int, 8000>)`) is refused even though each array fits.

The two parameters below share a size, so they cannot take arrays of different lengths:

```tersus test:check-fail
// error: argument 2 of pair: expected Array<Int, 2>, got Array<Int, 3>
fn pair<n>(a: &Array<Int, n>, b: &Array<Int, n>) -> Int { return n; };
return pair(#[1, 2], #[1, 2, 3]);
```

See [examples/array_sizes.tersus](examples/array_sizes.tersus) for a size in a result type, a grid with two independent dimensions and a size passed on to another function.

### Type parameters

A function can also be written for any type. In these examples a capitalized parameter names a type and a lowercase one names a size. Lifetimes (`'a`) and allocator regions (`a: Alloc`) have their own syntax.

```tersus test:check-pass
fn wrap<T>(x: T) -> List<T> {
    return [x];
};

fn pick<T>(first: Bool, a: T, b: T) -> T {
    if first { return a; };
    return b;
};

return (wrap(40), pick(false, [1], [2, 3]));   // ([40], [2, 3])
```

- **The arguments decide the types.** `wrap(40)` makes `T` an `Int`, the `T` of that `pick` a `List<Int>`; every use of `T` in the signature has to agree (`pick(true, 1, true)` is `argument 3 of pick: expected Int, got Bool`). A type that nothing decides, as `nil()` for `fn nil<T>() -> List<T>`, is an `Int`, as the element of `[]` is when nothing decides it. A call does not write the types, and a function with type parameters is called, not named (`h = wrap` is an error).
- **The function knows nothing of `T`.** It is validated once, with `T` a type of its own: a value of it can be moved, borrowed, and kept in a list, an array or a `Box`, and `a + 1` for a `T` is an error, as are `a = b` (which needs `T: Eq`) and a copy of one. Contracts can speak of the values (`size(items)`, `get(items, 0)`) as usual.
- **A copy of a `T` needs a bound.** Use `T: Copy` for implicit copies and `array(n, x)`. Use `T: Clone` for `clone(x)`, `x.clone()`, `Array::filled(n, x)` and `BoxSlice::filled(n, x)`. For example, `fn twice<T: Clone>(x: T) -> List<T> { return [clone(x), x]; };` clones once and moves the original. The bound is checked at the call. An `impl<T: Clone> Two<T>` can stand beside an `impl<T> Two<T>` for methods that do not need to clone. See Bounded types.
- **A function that calls itself** gives each of its type parameters as it is, in any order, or a type that does not use them (`f(b, a, n - 1)`, `f(1, n - 1)`). `f([a], n - 1)` is an error: native code has a copy of the function for each type, and a type that grows at each call would need one for each depth.
- **A call ties the references it is given together.** The function may move a value of a `T` from one argument into a place another argument reaches, so at the call every holder an argument reaches through an update reference may hold any reference any argument lends or holds afterwards (Lent parameters, "A borrow ends at the last use of the reference").
- **Not a function.** A type parameter is a type of value: `id(inc)` for a function `inc` is an error, since native code has no copy of a function for it.
- **Native code is made for each type.** The compiler matches argument and result types to specialize functions for each list of type and size arguments used. Here it makes `wrap<Int>` and `pick<List<Int>>`. Moving a list transfers ownership of its storage, while an `Int` is copied.
- **Structs and enums** can also have type and size parameters. Methods can declare further parameters, as the `HashMap` lookup methods do for the probe type.

See [examples/type_parameters.tersus](examples/type_parameters.tersus).

### Structs with types

A struct can have types as well as sizes: `struct Pair<T>` is a struct for each type, and `struct Vec<T, n>` one for each type and size. A type gives the arguments in declaration order. Here `swap` takes the pair by value and moves the fields into the result, so it needs neither `U: Copy` nor `U: Clone`:

```tersus test:check-pass
struct Pair<T> {
    a: T,
    b: T,
};

fn swap<U>(p: Pair<U>) -> Pair<U> {
    Pair { a: x, b: y } = p;
    return Pair<U> { a: y, b: x };
};

struct Holder<T> {
    items: BoxSlice<T>,
    len: Int,
};

q = swap(Pair<List<Int>> { a: [1], b: [2, 3] });
return size(q.a);   // 2
```

- **Each list of types and sizes is a struct of its own.** `Pair<Int>` and `Pair<Bool>` cannot be compared or given for each other (`argument 1 of f: expected Pair<Int>, got Pair<Bool>`), and the fields have the types (`field b of Pair<Int>: expected Int, got Bool`). A struct written with none (`fn f(p: Pair)`) is an error, as is a type that is a function.
- **A function with type parameters takes any of them**: `swap(Pair<List<Int>> { ... })` makes `U` a `List<Int>`, as it does for a list (the compiler matches the type arguments), and native code is made for each type, so a `Pair<List<Int>>` owns its lists and transfers them on a move.
- **It is an ordinary struct otherwise**: held inline, read with `.`, updated with `..base`, held in a `Box`, a list or an array, compared when it implements `Eq`, and printed as `Pair { a: ..., b: ... }`. It may hold itself in a `Box` or a list (`next: Box<Node<T>>`), not by value. A field can be a `BoxSlice<T>` and a contract can speak of it (`return.items.len = n`), as in the library-style list below.
- **Generic enums** take type and size parameters the same way structs do: `enum Poll<T> { Ready { value: T }, Pending };`, `enum Either<L, R> { Left { left: L }, Right { right: R } };`, `enum Fixed<T, n> { Full { data: Array<T, n> }, Empty };`, and `linear enum Resource<T> { Held { v: T }, Closed };`. Variants are constructed as `Poll::Ready { value: 42 }`, `Poll<Int>::Ready { value: 42 }`, `Poll::Pending`, or `Poll<Int>::Pending`, and matched, tested (`is`), and cast (`as`) with either `Poll::Ready`, `Poll<Int>::Ready`, or `Self::Ready` inside an `impl<T> Poll<T>`. Derived `impl<T: Clone> Clone`, `impl<T> Copy`, and `impl<T: Eq> Eq` work over all variants. The marker `Copy` impl has no explicit bound; the fields must be copyable for the instance to be `Copy`. Recursive generic enums can use `Box<Tree<T>>` for child nodes. A variant of a generic enum written as a type (`Poll<Int>::Ready`, or `Poll::Ready` without type arguments) has known fields only where its enum's instance is known, as after a field of type `Poll<Int>`; a struct or an enum that holds it elsewhere, or a check of whether it holds a permission, is refused (`Poll<Int>::Ready is a variant of Poll<Int>, whose fields are not known here: give it the type of the enum`). A returned variant prints with its own name and without the type arguments, as a generic struct does: `Poll::Ready { value: 42 }`, `Poll::Pending`.
- **Type inference in literals.** `Pair<Int> { a: 1, b: 2 }` can also be written `Pair { a: 1, b: 2 }` when the fields determine the type. Write the arguments explicitly when needed. `?` is not a runtime size.

See [examples/generic_structs.tersus](examples/generic_structs.tersus).

### Impl for a struct with parameters

An `impl` for a struct with types and sizes names them after `impl`, and gives them to the struct the way a type does:

```tersus test:check-pass
struct Pair<A, B> { a: A, b: B };

impl<X, Y> Pair<X, Y> {
    fn make(x: X, y: Y) -> Self { return Self { a: x, b: y }; };
    fn first(self: &Self) -> &X from self { return &self.a; };
    fn flip(self: Self) -> Pair<Y, X> {
        Pair { a: x, b: y } = self;
        return Pair<Y, X> { a: y, b: x };
    };
};

q = Pair::make([4], true).flip();   // Pair<Bool, List<Int>>
return (*q.first(), size(q.b));     // (true, 1)
```

- **Each function has the parameters of the impl** in scope. The receiver of `first` determines `X` and `Y`, and a copy of it is made for each list of types and sizes it is called with (`Pair<List<Int>, Bool>` and `Pair<Int, Int>` each get theirs). The names of the parameters belong to the impl: `impl<U> Box2<U>` is as good as `impl<T> Box2<T>`.
- **`Self` is the struct with the parameters of the impl** (`Pair<X, Y>` here): in the signatures, the literal `Self { ... }`, and associated calls such as `Self::make(...)`. A size of the impl (`impl<n> Packet<n>`) is a value in the body and the contracts, as it is for a function.
- **A call is written as for any impl**: `x.first()`, `Pair::make(1, true)` and `Pair::first(&x)`. `first` borrows a field, so the pair stays put while the result is live. `flip` consumes the pair and moves both fields. The `impl<X, Y> Pair<X, Y>` header names both parameters of the generic struct.
- **A trait can be implemented for one** (`impl<T> Sequence for Vec<T> { type Elem = T; ... };`, see Traits And Impls). A bound on a parameter (`S: Trait`) is made for each type a call gives, see Bounded types.

### A list written in Tersus

The pieces above are enough to write a growable list as a library: a `BoxSlice<T>` holds the storage and `len` counts the elements in use. Start with the invariant and constructor:

```tersus test:check-pass
struct Vec<T> {
    data: BoxSlice<T>,
    len: Int,
} invariant [{ affirm len >= 0; affirm len <= data.len; affirm data.len >= 1; }];

impl<T: Clone> Vec<T> {
    fn new(filler: T) -> Self [{}] [{ affirm return.len = 0; }] {
        return Self { data: BoxSlice::filled(4, filler), len: 0 };
    };
};

v = Vec::new(0);
affirm v.len = 0;
return v.len;
```

[examples/vec.tersus](examples/vec.tersus) adds `get`, `pop`, `impl<T> Sequence for Vec<T>` and `impl<T: Clone> Growable for Vec<T>`. In that implementation `v.push(5); v.push(6);` updates the same `v` twice. While `len < data.len`, a push writes the next spare slot. When the slice is full, the example makes a slice twice as large, copies the live elements over and writes the new one.

- **The invariant keeps `0 <= len <= data.len` and a capacity of at least 1.** The constructor proves it, and methods that update a `Vec` must preserve it. `get` requires `0 <= i < self.len`, so `v.get(1)` on a one-element vector is refused. `pop` requires `(*self).len >= 1`. It decrements the logical length; the old element stays in the spare slot until overwritten or dropped.
- **A loop that pushes can track `size(v) = i`.** The `size` method relates the sequence size to `len`. The `push` contract relates the updated size to its old value: `size(*self) = old(size(*self)) + 1`. The loop in the example tracks both `size(squares)` and `squares.len`.
- **The elements may own things.** `BoxSlice::filled` clones the filler into every slot. `set` takes the replacement and drops the old value. The example uses `get` to clone a live element out of a borrowed vector. `getRef` borrows it without a clone. The same implementation works for a `Vec<List<Int>>` or a `Vec<Vec<Int>>`.
- **A `Vec` is not a `List`.** It is a teaching example, not a prelude type. Programs normally use `List`, with list literals, `for`, methods and built-in proof facts. A field-by-field `Eq` implementation for `Vec` would compare unused slots too. To compare only the live elements, use `len` and the prefix it selects.

**The prelude.** Programs implicitly import `std::prelude` unless the prelude is disabled (for example, with `--no-prelude`). [The prelude](lib/std/prelude/prelude.tersus) re-exports `Sequence` and `Growable` from [std::ops](lib/std/ops/ops.tersus). `Sequence` declares `type Elem`, `size`, the ghost element model `atSpec`, `getRef`, `getMut` and `set`. It supplies `isEmpty`, `firstRef`, `lastRef` and, for cloneable elements, `getClone`. `Growable` adds `push`. An array implements `Sequence`, not `Growable`.

## HashMap

`HashMap<K, V>` maps keys to values. The prelude re-exports it from [std::map](lib/std/map/map.tersus). The map owns a dense list of entries. A separate table uses the hash to select a starting slot and probes consecutive slots until it finds a match or an empty slot. Inserting a new entry starts with at least eight slots and doubles the table before the load would exceed three quarters. `insert` and `remove` update the map in place and return a `Bool`: `insert` reports whether the key was new, and `remove` whether it was present.

```tersus test:check-pass
counts = HashMap::new();
counts.insert("the", 1);
counts.insert("cat", 1);
counts.insert("the", 2);                   // returns false: still two keys
n = counts.lookup("the", 0);               // 2 (0 when there is no such key)
t = counts.contains("cat");                // true
counts.remove("cat");
return counts.size();                      // 1
```

The literals here give `counts` the key type `Str<'static>`. [examples/hashmap.tersus](examples/hashmap.tersus) also inserts enough integer keys to grow the table.

- **A key type needs `Hash`, and only operations that clone keys or values need `Clone`** (`entries`, `clone` and `hashMapRetainIf` need `K: Clone, V: Clone`; `keys` needs `K: Clone`; `lookup`, `get`, `fetch`, `lookupOrElse`, `values`, and `valueAt` need `V: Clone`); `insert`, `insertIfAbsent`, `insertIfAbsentBorrowed`, `remove`, `removeEntry`, `clear`, `reserve`, `contains`, `lookupIndex`, `lookupRef`, `lookupRefOr`, `lookupMut`, `entryRef`, `valueRefAt`, and `valueMutAt` require only `K: Hash` (since `trait Hash: Eq`) and do not require cloning the stored entries.
- **Hashing.** The trait is in the prelude (`fn hash(self: &Self) -> Int` promising a result from 0 to 2147483646, plus `ghost fn hashEq(self: &Self, other: &Self) -> Int [{ affirm self = other; }] [{ affirm Hash::hash(self) = Hash::hash(other); }]`), and `Int`, `Byte`, `Bool`, `I8`, `I16`, `I32`, `I128`, `ISize`, `U16`, `U32`, `U64`, `U128`, `USize`, `()`, tuples up to arity 5, `String`, `Str<'a>`, `CowStr<'a>`, `List<T, a>` (`T: Hash`, `a: Alloc`, zero-clone via `getRef`), `Box<T, a>` (`T: Hash`, `a: Alloc`), `Option<T>` (`T: Hash`), `Result<T, E>` (`T: Hash, E: Hash`), `Slice<'a, T>` and `BoxSlice<T>` (`T: Hash`), and `Array<T, n>` (`T: Hash`) have impls. A struct or an enum gets one by writing `impl Hash for Point { fn hash(...) { ... }; ghost fn hashEq(...) { return 0; }; };` (for `ExactEq` types, `return 0;` discharges `hashEq` directly by congruence), combining the hashes of its fields with `hashCombine(h, x)`, one step of division-free bitwise mixing that keeps every step in range without overflow. Equal keys are proved to hash equal via `Hash::hashEq`; the hash is not made to resist anyone, so a key set chosen to collide makes probes longer (still correct, just slow).
- **The functions and methods** are `HashMap::new()` (the types of an empty map are decided by what is put in it, as for an empty list), `withCapacity(capacity)`, `insert(k, v)`, `insertIfAbsent(k, v)`, `insertIfAbsentBorrowed(&q, v)` (borrows `q: Q` where `Q: Hash + Equivalent<K> + ToOwned<K>`, allocating `q.toOwned()` only on miss), `remove(&q)`, `removeEntry(&q)` (takes the stored pair out as `Option<(K, V)>`), `contains(&q)`, `lookup(&q, fallback)` (the value at the key, or the fallback), `get(&q)` (`Option<V>`), `lookupOrElse(&q, &fallback)`, `fetch(&q)` (the value at the key, which the caller says is there), `lookupIndex(&q)`, `size()`, `isEmpty()`, `clear()`, `reserve(additional)`, `entries()` (every entry as an `Entry { key, value }`), `keys()`, `values()`, `lookupRef(&q)` (a reference to the value at the key, which the caller says is there, read where it is instead of cloned out), `lookupRefOr(&q, &fallback)`, `lookupMut(&q)` (an exclusive `&mut V` reference to the value at the key, requiring the key to be present), `valueRefAt(idx)`, `valueMutAt(idx)`, `entryRef(n)` (a reference to the nth entry in the order of `entries()`, which the caller says is there, instead of cloning every entry out with `entries()`), and the ghost method `lemmaKeyEq(k1, k2)`. See also `hashMapForEach`, `hashMapFold` and `hashMapRetainIf`.
- **Borrowed keys.** The probe and removal methods (`contains`, `lookup`, `get`, `fetch`, `lookupOrElse`, `lookupIndex`, `lookupRef`, `lookupRefOr`, `lookupMut`, `remove`, `removeEntry`) are single methods generic over `Q: Hash + Equivalent<K>`, so `&K` callers work unchanged via `impl<K: Eq> Equivalent<K> for K` (which promises `return === (self = key)`) while `HashMap<String, V>` also accepts `&Str<'a>` (static or scoped) and `&CowStr<'a>` with zero `String` allocation; `insert` and `insertIfAbsent` take `K` by value. While a reference from `lookupRef`, `lookupMut`, `valueRefAt`, `valueMutAt`, or `entryRef` is live the map cannot be assigned or moved.
- **What the contracts say.** `HashMap` maintains a zero-`forall` ghost-erased linear-probing invariant (over the shared `std::table::TableCore` with Knuth Algorithm R backward-shift deletion) that proves full lookup-completeness against `mapEntryOf(entries, q)`: after `insert(k, v)`, `contains(k)` is proved `true`, `lookup(k, fallback)` / `fetch(k)` / `*lookupRef(k)` are proved to return `v`, `get(k)` returns `Option::Some { value: v }`, `insert` preserves other keys, `insertIfAbsent` keeps an existing value, `reserve` preserves the entries, `remove(k)` and `clear()` prove `contains(k)` is `false`, `lemmaKeyEq` proves cross-representative lookup for coarse `Eq` types via `Hash::hashEq`, and equality compares sizes and checks `mapSubFirstMiss` in both directions. For heterogeneous `&Q` probes (`Q: Hash + Equivalent<K>`), `if m.contains(&q)` discharges the precondition of `fetch(&q)`, `lookupRef(&q)`, and `lookupMut(&q)`.

## HashSet

`HashSet<K>` holds distinct `K: Hash` keys in contiguous storage and uses the same open-addressed `std::table::TableCore` as `HashMap`. The prelude re-exports it from [std::set](lib/std/set/set.tersus). `insert` and `remove` update the set in place and report whether membership changed.

- **A key type needs `Hash`, and only operations that clone keys need `Clone`** (`elements`, `fromList`, `extend`, `extendList`, `union`, `intersection`, `difference`, `clone`, and `hashSetRetainIf` need `K: Hash + Clone`); `new`, `withCapacity`, `size`, `isEmpty`, `clear`, `reserve`, `keyList`, `elementRef`, `contains`, `lemmaKeyEq`, `insert`, `insertBorrowed`, `remove`, `take`, `isSubset`, `eq`, `hashSetForEach`, and `hashSetFold` require only `K: Hash` (since `trait Hash: Eq`) and do not require cloning the stored keys.
- **The functions** are `HashSet::new()`, `HashSet::withCapacity(capacity)`, `insert(k)` (takes `K` by value), `insertBorrowed(&q)` (generic over `Q: Hash + Equivalent<K> + ToOwned<K>`, probing without allocation on hit and calling `q.toOwned()` only on miss), `remove(&q)`, `take(&q)` (returns the stored key as `Option<K>`) and `contains(&q)` (generic over `Q: Hash + Equivalent<K>`, accepting both `&K` and borrowed views such as `&Str<'a>` and `&CowStr<'a>` on `HashSet<String>`), `clear()`, `reserve(additional)`, `isSubset(other)`, `size()`, `isEmpty()`, `keyList()`, `elements()`, `elementRef(n)`, `fromList(xs)`, `extend(other)`, `extendList(xs)`, `union(other)`, `intersection(other)`, `difference(other)`, and `lemmaKeyEq(k1, k2)`, plus `hashSetForEach`, `hashSetFold`, and `hashSetRetainIf`. While a reference from `keyList()` or `elementRef(n)` is live the set cannot be assigned or moved.
- **What the contracts say.** `HashSet` maintains the same zero-`forall` ghost-erased linear-probing invariant over `std::table::TableCore` as `HashMap`, proving full lookup-completeness against `setKeyOf(keys, q)`: after `insert(k)` (returning `true` when absent and `false` with unchanged `keys` when already present), `contains(k)` is proved `true`, `insert` / `reserve` preserve prior elements, `remove(&q)` and `clear()` prove `contains(&q)` is `false`, `lemmaKeyEq` proves cross-representative membership for coarse `Eq` types via `Hash::hashEq`, `isSubset` is proved against `setSubFirstMiss`, and equality compares sizes and checks `setSubFirstMiss` in both directions.

Similarly, `std::interner::Interner<K>` (`lib/std/interner/interner.tersus`) generalizes `contains(&q)` and `lookup(&q)` over `Q: Hash + Equivalent<K>` and provides `internBorrowed(&q)` (`Q: Hash + Equivalent<K> + ToOwned<K>`), returning the existing `0..N-1` ID with zero allocation on hit and calling `q.toOwned()` only on miss (while `intern(k)` continues to take `K` by value).

Use `entryRef(n)` or `elementRef(n)` to inspect one entry or key without cloning the collection. See [REFERENCES.md](REFERENCES.md) for the lifetime of the borrow.

## Threads

`Thread<'a, T>` (usually written `Thread<T>`, eliding the leading lifetime to `'_`) runs a closure and gives its result when joined. It is re-exported by the prelude from [std::thread](lib/std/thread/thread.tersus). Here the loop proves a bound on each partial sum. The invariant on `Partial` makes that bound available even after `join`, so the final addition is checked too:

```tersus test:run-eq
// stdout: 499500
struct Partial { value: Int } invariant [{ affirm value >= 0; affirm value <= 1000000; }];

fn sumRange(lo: Int, hi: Int) -> Partial
    [{ affirm lo >= 0; affirm lo <= hi; affirm hi <= 1000; }]
    [{}]
{
    s = 0;
    i = lo;
    while i < hi
        [{ affirm i >= lo; affirm i <= hi; affirm s >= 0; affirm s <= i * 1000; }]
        shrinks hi - i
    {
        s = s + i;
        i = i + 1;
    };
    return Partial { value: s };
};

a = Thread::spawn(fn() -> Partial => sumRange(0, 500));
b = sumRange(500, 1000);
left = a.join();
return left.value + b.value;   // 499500
```

- **`Thread::spawn(f)`** (`impl<'a, T: NoRef> Thread<'a, T>`) takes a `Fn(self) -> T` callable by value (`move fn`, borrowing read-only `fn`, named function `work`, or `&w` for a reusable `Fn(&self)` closure) and returns a `Thread<'a, T>` carrying `f`'s internal borrows transitively (`from f`) until **`t.join()`**. Any user lifetime-parameterized handle struct (such as `struct Handle<'a> { ... }`) may likewise declare `from(...)` on functions returning it.
- **Compiler-checked `NoRef` marker trait:** `@lang("no_ref") trait NoRef { };` (defined in `std::core::ownership` and exported by the prelude) is satisfied structurally by any type containing no scoped borrows at any depth (including primitives, `Addr<T>`, function pointers, boxed closures, and containers, structs, enums, `Block<T>`, and closures whose elements/fields/captures satisfy `NoRef`). Shared `'static` references and `Str<'static>` also qualify. Manual `impl NoRef` blocks are refused. `Thread::spawn` bounds its result type by `T: NoRef`, and any generic function can use `T: NoRef` to exclude scoped borrows.
- **Borrowing and escaping:** when the callable has no scoped borrows (for example, a `move fn` that captures only owned data or a named function), the returned `Thread<T>` carries no loans and can be returned from functions or passed freely. When the closure borrows outer data read-only (`fn() -> Int => size(&xs)`), the borrowed bindings stay frozen until `t.join()` and returning the `Thread<T>` past their scope is refused. Closures capturing `&mut` references and results containing scoped borrows are refused.
- **`&F` implements `Fn(self)` for `F: Fn(&self)`:** passing `&w` to any `Fn(self)`-bounded function (including `Thread::spawn(&w)`) borrows `w` read-only so `w` can be spawned multiple times or called again after `join()`.
- **What a caller can prove.** `join` returns `T` without a postcondition relating it to the closure body. The caller can rely on the invariant of `Partial`, but not on an arbitrary `Int` result being a particular number. A closure that needs a fact about a capture can put it in its input contract, proved where the closure is made (see Closures).

  ```tersus test:proof-fail
  // error: Could not prove: r = 42
  t = Thread::spawn(fn() -> Int => 42);
  r = t.join();
  affirm r = 42;
  ```
- **A `Thread` is linear**: consume it exactly once with `join` or `tryJoin`, and the program cannot return a live thread handle from `main`. A thread handle cannot be stored in a list, so use recursive fork-join for a dynamic number of linear handles, or see `std::thread::JoinHandle` for an affine handle that joins on drop.
- **Launch failure**: when the OS refuses a thread, `Thread::spawn` exits the process with status 103, since its callers (such as `std::sync::parallel`) have no serial fallback. `Thread::trySpawn(f)` returns the same loan-carrying handle, which `t.isValid()` reports as unlaunched; `t.tryJoin()` consumes it and returns `Option::None` for a thread that never ran (its closure was already dropped) or `Option::Some` of the result, while `t.join()` on an unlaunched handle exits with status 103. `JoinHandle::spawn` reports failure through `isValid()` and joins to 0. `FixedThreadPool::new` keeps the workers that started and runs tasks inline when none did; `execute`/`spawnOn` on `ioThreadPool()` returns `PoolError::SpawnFailed` and retries starting the pool on the next call.
- **Native execution** runs each spawned closure concurrently on an OS thread (`SYS_clone` + shared-futex join in freestanding Linux binaries; `pthread_create` / `pthread_join` in hosted POSIX binaries). Output from concurrent threads interleaves in no fixed order. A failed hosted `pthread_join` exits the process with status 103 without reading or freeing the thread's state. At process exit the runtime shuts `ioThreadPool()` down for good on both backends. It waits for `execute` calls already in flight (including blocked sends) to finish, then closes the queue and joins every worker before freeing the pool's memory; `execute` calls that start during or after the shutdown, including ones from tasks still draining, return `PoolError::Shutdown`. A second, concurrent shutdown returns only once the first has finished. On a pool worker thread (a task calling libc `exit()`), the shutdown is declined: the pool keeps running, and the exit path only flushes standard output and error, leaving the timer driver, buffers, leak check and heap memory alone.
- **Structured fork-join (`std::sync::parallel`):** `import std::sync::parallel { parallel };` (explicit import) accepts heterogeneous `Fn(self) -> ..R` (`..R: NoRef`) tasks and returns their results in argument order as an inline tuple `(..R)`. It runs the last task inline and spawns workers for the others. With no tasks it returns `()`; with one it needs no worker:

  ```tersus test:check-pass
  import std::sync::parallel { parallel };
  xs = [1, 2, 3];
  buf = [4, 5];
  reusable = fn(&self) -> Bool => true;
  () = parallel();
  (only,) = parallel(fn() -> Int => size(&xs));
  (a, b, c) = parallel(fn() -> Int => size(&xs), move fn() -> List<Int> => buf, &reusable);
  return (only, a, b, c);
  ```

  Each task may borrow outer bindings read-only, consume moved captures (`move fn`), name a top-level `fn`, or borrow a reusable `Fn` closure (`&w`); borrowed bindings are frozen during `parallel(...)` and mutable again once the call and any other borrows end. `&mut`-capturing closures and results containing scoped borrows are refused. See [examples/parallel.tersus](examples/parallel.tersus) and [examples/threads.tersus](examples/threads.tersus).

## Bytes

`Byte` is the unsigned 8-bit integer type (`U8`), distinct from `Int`. Its values range from 0 to 255. Arithmetic and comparisons work on bytes. Widen to `Int` before an operation whose result might not fit in a byte:

```tersus test:check-pass
b = toByte(200);
let bs: List<Byte> = [65, 66];
bs.push(b);
return (toInt(b) + 100, b < 255, last(bs));   // (300, true, 200)
```

`toByte(x)` requires proof that `0 <= x <= 255`. For example, `readByte()` returns an `Int` from -1 to 255. After `if x >= 0` the conversion is safe. `toInt(b)` preserves the value of `b`. The validator knows the range of every `Byte`, whether it came from a parameter, field, list or function result. No input contract is needed to bound this sum:

```tersus test:check-pass
fn sum(a: Byte, b: Byte) -> Int [{}] [{ affirm return <= 510; }] {
    return toInt(a) + toInt(b);
};
return sum(200, 100);   // 300
```

A `Byte` occupies one byte in native memory and prints as a number. An in-range integer literal can take the expected type in an argument (`writeByte(104)`), a field, a return value or a list literal such as `let bs: List<Byte> = [1, 2, 3];`. An existing `Int` does not narrow implicitly. Use `writeByte(toByte(n))` once the range is proved. See [examples/bytes.tersus](examples/bytes.tersus).

```tersus test:check-fail
// error: argument 1 of writeByte: expected Byte, got Int
n = 65;
writeByte(n);
```

## Fixed-width integers

Tersus provides the full 12-type fixed-width integer matrix: signed `I8`, `I16`, `I32`, `I64` (`Int`), `I128`, `ISize` and unsigned `U8` (`Byte`), `U16`, `U32`, `U64`, `U128`, `USize` (`ISize` and `USize` are 64-bit on Linux x86-64 and nominally distinct from `I64` and `U64`). Integer literals support Rust-style radices (`0x`, `0b`, `0o`), `_` digit separators, type suffixes (`i8`..`usize`), and contextual coercion of unsuffixed literals up to 128 bits:

```tersus test:check-pass
struct Header { kind: U16, flags: Byte, length: I32 };

h = Header { kind: 7, flags: 1, length: -5 };    // unsuffixed literals coerce where the target type is known, and are refused out of range
n = h.length.toInt() + 10;                        // narrow word types provide from/toInt in std::word
x = I32::from(n);                                 // narrows an Int; the validator proves the range
return x.toInt() + h.kind.toInt();                // 12
```

- **Each is a type of its own**: an `I32` is not an `Int`, and `ISize` is not `I64`. Equality (`=` and `!=`) and ordering (`<`, `<=`, `>`, `>=`) work on all 12 integer types (signed comparisons for `I*`, unsigned comparisons for `U*`), and `Hash` is implemented for all 12 (including `I128` and `U128`).
- **Checked arithmetic with compile-time no-overflow proofs**: All 12 integer types support checked `+`, `-`, `*`, `/`, `%`, and unary `-` (`-x` desugars to `0 - x`) with bidirectional unsuffixed literal coercion. Across all 12 integer types (`I8`..`I128`, `ISize`, `U8`..`U128`, `USize`, including `I64` / `Int`), the validator proves at compile time that the mathematical result lies in `[MIN(T), MAX(T)]` (plus `divisor != 0` and signed `!(a = MIN && b = -1)`), so ordinary arithmetic needs no runtime overflow trap. A loop over valid indexes can still fail validation if an accumulated sum is unbounded. Inside proof contexts (`affirm`, `define`, `rewrite`, `invariant`, `shrinks`), ordinary arithmetic is mathematical: intermediate proof expressions need not fit the runtime type.
- **Wrapping, saturating, bitwise, and compound-assignment operators**: All 12 integer types support Zig-style wrapping (`+%`, `-%`, `*%`, unary `-%`), saturating (`+|`, `-|`, `*|`), and bitwise (`&`, `|`, `^`, unary `!` overloaded with `Bool` logical NOT, `<<`, `>>` — arithmetic right shift on signed types and logical right shift on unsigned types) operators with bidirectional contextual literal coercion. Precedence (lowest to highest): `||` < `&&` < `= != < <= > >= is` < `|` < `^` < `&` < `<< >>` < `+ - +% -% +| -|` < `* / % *% *|` < unary `! -% & &mut *`. Compound assignment (`+=`, `-=`, `*=`, `/=`, `%=`, `+%=`, `-%=`, `*%=`, `+|=`, `-|=`, `*|=`, `&=`, `|=`, `^=`, `<<=`, `>>=`) works on variables, `&mut` derefs, direct struct fields, and tuple parts. Both `<<`/`<<=` and `>>`/`>>=` combine adjacent zero-whitespace `<`/`>` tokens in the parser so nested generics (`List<List<I32>>`) and nested projections (`<<X as Outer>::Mid as Inner>::Leaf`) never collide.
- **Shift-count proofs and bit-manipulation methods**: Shifts (`<<`, `>>`, `intrinsic::shl`, `intrinsic::lshr`, `intrinsic::shr`) require the validator to prove `0 <= shift < width(T)` where `width(T)` is the bit width of the left operand (`8`, `16`, `32`, `64`, or `128`). All 12 integer types also provide `minValue`, `maxValue`, `leadingZeros`, `trailingZeros`, `countOnes`, `swapBytes`, `rotateLeft`, and `rotateRight` in `std::word` (backed by native LLVM intrinsics with zero libcalls), plus range-checked `intrinsic::cast*` and equal-width `intrinsic::bitCast*`.
- **Freestanding OS intrinsics (`std::sys`)**: Effectful freestanding kernel/memory intrinsics (`intrinsic::syscall0`..`syscall6`, `runtimeState`, `rawLoadInt`, `rawStoreInt`, `rawLoadByte`, `rawStoreByte`, refused in proofs) back `std::sys` (`lib/std/sys/{mem,linux,console,alloc,io,sha256,runtime}.tersus`). On Linux x86-64, programs without foreign calls are freestanding by default. Both the default and `--freestanding-checked` builds of these programs link statically with `-nostdlib -static` and have no libc/libgcc/CRT dependencies (including pure-Tersus 128-bit division/remainder).
- **The validator knows the exact range of each integer type** (`[MIN(T), MAX(T)]` using arbitrary-precision `ValInt`) wherever it comes from (a parameter, a field, an element, or a result), so, for example, converting an `I32` to `Int` gives a value below 2147483648 without an extra input contract.
- **Natively**, every integer type uses its native LLVM width (`i8`, `i16`, `i32`, `i64`, `i128`) in registers and memory (see Layout).

## Layout

Native code lays values out as C does, so that memory a program manages by hand can be shared with C (see Addresses and permissions, and `extern fn` in Assumptions):

- **An `Int`, an address, a function pointer and a `Box` are 8 bytes** on x86-64. `Box<Array<T, N>>` is still one pointer. A borrowed `Slice` or `Str` occupies 16 bytes (address and length). **A `Byte` and a `Bool` are 1 byte** (a `Bool` is 0 or 1), and a fixed-width integer as many as it has bits over 8.
- **A struct is its fields in the order they are declared**, each at an offset that is a multiple of its alignment (its size, for a number), and its size is rounded up to the largest alignment: `struct Header { kind: U16, flags: Byte, length: I32 }` is 8 bytes, as the same struct of C is.
- **An enum is a tag, a `U32`, and then the fields of its variant**, laid out as a struct from the first offset after the tag at which every variant's fields can start, with the room of the widest variant. C has no equivalent, so an enum is not given to C by address.
- **An array is its elements**, each the size of one apart, as in C; the backing storage of a `List<Byte>` (and so of a `String`) uses one byte per element, separate from the list header.
- **Every place keeps a value's alignment**, up to 16 bytes: heap blocks, frame slots, the capture of a boxed closure (after a 32-byte header) and the argument of a thread job (after a 16-byte header), so an `I128` field is 16-byte aligned wherever its value lives.
- **Proofs about sequences** use lengths and elements, not byte offsets. The 8192-word limit on a value in a frame still applies (see Size parameters).

## Strings

A double-quoted literal is a `Str<'static>` view of UTF-8 bytes in read-only storage. A `String` owns a `List<Byte>`. Use `String::fromStr(name)` or `name.toString()` when you need an owned, mutable copy. Here `concat` makes an owned result from two views:

```tersus test:check-pass
name = "caf\u{e9}";            // Str<'static> pointing at [99, 97, 102, 195, 169] in .rodata
affirm size(name) = 5;         // the number of bytes, not of characters
greeting = "hi, ".concat(name);
greeting.push(toByte(33));
affirm size(greeting) = 10;
affirm get(greeting, 9) = toByte(33);
```

The escapes are `\n`, `\r`, `\t`, `\0`, `\"`, `\\` and `\u{hex}` (a character from U+0000 to U+10FFFF, not a surrogate). A literal cannot run over a line. The prelude re-exports `String` and `Str` from [std::string](lib/std/string/string.tersus). `String` implements `Sequence` with `type Elem = Byte` and `Growable`. `s.set(i, b)` replaces a byte and `s.push(b)` appends one, both in place. Byte offsets are not character positions, and editing bytes need not preserve UTF-8. Two `String` values compare by their bytes. Use `s.eqStr(view)` to compare an owned string with a `Str`.

`push` promises the new size, the appended byte and the old prefix unchanged. For two owned strings, `a.concat(&b)` consumes `a` and borrows `b`. For two views, `a.concat(b)` copies their bytes into a `String`. Both contracts give the sum of the byte lengths and describe both parts of the result. For the second part, use the offset from the contract: the byte at `leftLen + j` comes from index `j` of the right operand. This matters when the validator instantiates a `forall` at an index named in a proof. See [examples/strings.tersus](examples/strings.tersus).

```tersus test:check-pass
a = String::fromStr("ab");
b = String::fromStr("cd");
leftLen = size(a);
c = a.concat(&b);
affirm get(c.bytes, leftLen + 1) = get(b.bytes, 1);
return c.eqStr("abcd");
```

#### Numbers as text, slices and search

Method reference (fragments, not a program): `s` and `other` are `String` values, `needle` is a `Str`, and the indexes count bytes.

```text
String::fromInt(0 - 120)       // "-120": the decimal text of an Int (the least Int too)
s.slice(from, to)              // owned copy of the bytes from from up to, not including, to
s.asStr(), s.sub(from, to)    // borrowed Str slice into s (no allocation; implements Hash and Format)
s.find(b, from)                // the index of the first Byte b at or after from, or size(s) when there is none
s.findStr(needle, from)        // the index of the first occurrence of needle at or after from, or -1
s.contains(needle)             // whether needle occurs in s
s.startsWith("ab")             // whether the string starts with the bytes of another
s.endsWith("cd")               // whether the string ends with the bytes of another
s.cmp(&other)                   // lexicographical byte order: -1, 0 or 1
s.asBytes(), s.intoBytes(), String::fromBytes(bs)   // borrow, unwrap, or wrap the underlying List<Byte>
```

`fromInt` promises at least one byte. `slice` needs `0 <= from <= to <= size(s)` (it is refused otherwise) and promises the size `to - from` and the bytes at the same places (`get(t, j) = get(s, from + j)`).

`asStr` and `sub` return a borrowed `Str<'a>` fat-pointer view (`bytes: Slice<'a, Byte>`, 16-byte `{ ptr, i64 }` `Copy` + `Clone` aggregate passed by value in registers at runtime) without copying bytes; `Str` (re-exported from `std::prelude` alongside `Slice`) provides `size`, `isEmpty`, `get`, `sub`, `toString`, `same`, `sameString`, `startsWith`, `endsWith`, `contains`, `find`, `findStr`, `concat`, `then`, `concatString`, `thenString`, `format`, `formatInto`, `print`, `printError`, `Eq`, `Hash` (sharing `hashBytes` with `String::hash`), and `Format`. `String` adds `String::new()`, `String::fromStr(Str)`, `eqStr(Str)`, `pushStrView(Str)`, `concatStr(Str)`, and `thenStr(Str)`, while `HashMap`, `HashSet`, and `std::interner::Interner` handle borrowed `Str` lookups and conditional-owned inserts directly through `Equivalent` and `ToOwned` (`lookupIndex`, `contains`, `lookupRef`, `lookupRefOr`, `lookup`, `insertIfAbsentBorrowed`, `insertBorrowed`, `internBorrowed`), and `std::strkey` provides the coherent `StrKey<'a>` wrapper (`Hash + Equivalent<Str<'b>> + Equivalent<String>`) for probing `HashMap<Str<'static>, V>` and `HashSet<Str<'static>>`. The map helpers `hashMapLookupIndexStaticStr` and `hashMapLookupRefOrStaticStr` accept scoped `Str` probes.

Generic borrowed slices `Slice<'a, T>` (`std::slice`, `Copy` + `Clone`, re-exported in `std::prelude` alongside `SliceSplit`, `Iter`, `Cow`, `Lines`, `Split`, and `CowStr`) provide `List::asSlice`, `Slice::fromList`, `Slice::fromBoxSlice`, `BoxSlice::asSlice`, `size`, `isEmpty`, `sub`, `splitAt`, `iter`, `get`, `first`, `last`, `toList`, `same`, `startsWith`, `endsWith`, and `contains`; `Str<'a>` adds `trimStart`, `trimEnd`, `trim`, `stripPrefix`, `stripSuffix`, `lines`, `split`, `splitOnce` and `rsplitOnce`; and `Cow<'a, T>` and `CowStr<'a>` provide verified copy-on-write containers.

Shared references and view structs support 2-state `'static` lifetimes (`&'static T`, `<'a>`, `Str<'static>`, `Slice<'static, T>`; omitting `'a` at use sites defaults to scoped `'_`, `&mut 'static` and `&'static` to interior-mutable atomics are refused, `&'static T` and `Str<'static>` satisfy `NoRef`, containers/`&mut`/contravariant fields are invariant, and top-level covariant read-only views shorten `'static` or `'a` to scoped).

`find` needs `0 <= from <= size(s)` and promises an index from `from` to `size(s)` with no match earlier in the searched range (`forall j in from..return: get(s, j) != b`). `findStr` needs `0 <= from <= size(s)` and returns `-1` when absent; `cmp` promises `-1 <= return <= 1`. `startsWith`, `endsWith` and `contains` guarantee success for an empty pattern and failure for one longer than the string. See [examples/text.tersus](examples/text.tersus).

Verified mutable slices `SliceMut<T, r: Alloc>` (`List::asSliceMut`, `len`, `isEmpty`, `subMut`, `asSlice`, `get`, `replace`, `set`, `swap`, `reverse`, `fill`, `toList`) provide exclusive in-place mutation, and `impl<'a> From<Str<'a>> for String` / `impl<'a, E: Clone> From<Slice<'a, E>> for List<E>` enable `.into()` conversions.

A literal can appear in a proof, too: `s = "ab"; affirm s = "ab";` compares two `Str` values. Element facts about a concatenation do not automatically prove a whole-string equality. Use `print()` to write text; returning an owned string displays the struct, for example `String { bytes: [104, 105] }`.

### Format

```tersus test:check-pass
x = 7;
name = "Ada";
ok = true;
line = "x = {}, name = {}, ok = {}\n".format(x, name, ok);
line.print();
```

`template.format(args)` works on `Str` and `String` (see Variadic functions). Each `{}` takes the text of the next argument, borrowed through the `Format` trait. The result is an owned `String`. These are abbreviated declarations from [std::string](lib/std/string/string.tersus), with bodies and contracts omitted:

```text
trait Format {
    fn writeTo(self: &Self, out: &mut String) -> Int writes(out);
    fn toFormattedString(self: &Self) -> String;   // default provided
};

impl String {
    fn format<..T: Format>(self: &Self, args: &..T) -> String;
    fn formatInto<..T: Format>(self: &Self, out: &mut String, args: &..T) -> Int writes(out);
    fn formatPart(self: &Self, out: &mut String, from: Int, toHole: Bool) -> Int writes(out);
};
```

`Int` (decimal, with a `-` when it is negative, the least Int too), `Byte` (its number in decimal), `Bool` (`true` or `false`) `String`, `Str` and `CowStr` (their bytes) implement `Format`.

- **The template is read once, left to right.** `{{` writes `{` and `}}` writes `}`. Any other brace, `{x}` included, is written as it is. Inserted text is not read again: `"{}{}".format("{}", 7)` is `{}7`.
- **A count that does not match is not an error.** A `{}` with no argument left is written as nothing, and arguments after the last `{}` are not written: `"a{}b{}c".format(1)` is `a1bc`, and `"a{}b".format(1, 2)` is `a1b`. Templates can be computed at runtime. The argument count is not checked against the number of holes.
- **`formatInto(&mut out, args)`** formats onto the end of `out` in place and returns its new byte length, and `format` runs `formatInto` on an empty string. A type is made formattable with one method, which can format its parts into the same buffer:

  ```tersus test:check-pass
  struct Point { x: Int, y: Int };
  impl Format for Point {
      fn writeTo(self: &Self, out: &mut String) -> Int writes(out) { return "({}, {})".formatInto(out, self.x, self.y); };
  };
  s = "p = {}".format(Point { x: 3, y: -4 });
  s.print();   // p = (3, -4)
  ```

- **`formatPart`** appends template text up to the next `{}` when `toHole` is true and returns the next index, or -1 at the end. The final call consumes the remaining template, skipping unfilled holes.
- **What the contracts say.** `formatInto` promises the new buffer length, not the text. For example, the validator cannot prove that `"ab".format()` has length 2. Build with `concat`, `push` and `slice` when a proof needs facts about the bytes.
- **`Format` is in the prelude**, alongside `String` and `Str`. Defining another trait with the same name does not disable the prelude.
- **Ambiguous method names.** If a type implements both `Format` and a second trait `W` with a `writeTo` method, qualify the call: `Format::writeTo(&x, &mut out)` or `W::writeTo(&x, &mut out)`.
- **Default `toFormattedString()`:** every `Format` implementation inherits `x.toFormattedString() -> String`, which allocates an empty `String`, calls `self.writeTo(&mut out)`, and returns it.
- **Limits.** Lists, arrays and boxes do not automatically implement `Format`. A `{}` hole does not take width or radix options.

**What it costs.** The standard implementations append to one buffer. An `Int` uses a small inline digit buffer rather than a temporary `String`. A literal template needs no allocation. `format` starts with an empty output string; `formatInto` can reuse a buffer you already have. The compiler specializes the variadic argument pack, while `formatPart` scans the template. See [examples/format.tersus](examples/format.tersus).

### Output

`writeByte(b)` writes one `Byte` to standard output and returns that byte. `writeByte(104)` writes `h`. Both `Str` and `String` have a `print()` method. It writes the bytes without adding a newline and returns the byte count. You can ignore a call's result by writing it as a statement:

```tersus test:check-pass
greeting = "Hello, ".concat("caf\u{e9}!\n");
count = greeting.print();
affirm count = 14;
writeByte(10);
return count;          // Hello, café! followed by two newlines, then 14
```

The validator checks the contracts of a call statement just as it checks a call whose result you use. An arbitrary expression such as `x + 1;` is not a statement. The proof above establishes a byte count, not that the destination accepted those bytes.

`tersus run` validates, compiles and runs native code. Like a binary produced by `tersus build`, it prints the top-level return value after the program's own output. Omit the `return` to write only the requested bytes. Use `writeError(b)` or `s.printError()` for standard error. The runtime buffers standard output and standard error separately. For stream operations that report errors, see `std::io` (`stdout()`, `stderr()`, `Write`, `BufWriter`) and [IO.md](IO.md). For files, see Files below.

See [examples/hello.tersus](examples/hello.tersus) for string and byte output in the same program.

### Input

`readByte()` returns the next byte from standard input as an `Int` from 0 to 255, or `-1` for end of input or a read error. The validator knows the range, not which byte will arrive. `String::readLine` and `String::read` take a nonnegative byte limit and guarantee `size(return.bytes) <= limit`. The limit lets each loop finish even if the stream never ends:

```tersus test:check-pass
line = String::readLine(100);   // up to the next new line (read and dropped), the end of the input, or 100 bytes
rest = String::read(1000);      // up to the end of the input or 1000 bytes
rest.print();
```

`readLine` consumes the newline only if it reaches it before the limit. The rest of a longer line is left for the next read. `tersus run` passes standard input to the native program. If the source itself was read from standard input with `-`, there is no more input for the program. For errors distinct from end of input use `std::io` (`stdin()`, `Read`, `BufReader`).

A loop that reads until end of input with no bound can use `~` instead of a decreasing measure. A function that reads input, directly or through another function, cannot be called in a proof. Two calls with the same arguments need not give the same result:

```tersus test:proof-fail
// error: Could not prove: a = b
a = readByte();
b = readByte();
affirm a = b;
```

### Arguments

`tersus run program.tersus one two` and `./program one two` give the program two arguments. `argCount()` counts arguments after the program name. `argByte(i, j)` reads byte `j` of argument `i`, both zero-based, and returns `-1` if either index is out of range. These are raw argument bytes, not decoded characters. `String::arg(i, limit)` reads up to `limit` bytes and returns an empty string for a missing argument. The validator knows the count is nonnegative and each byte result lies between -1 and 255. A proof cannot call the argument readers directly. Save the count in a local before using it in a loop invariant:

```tersus test:check-pass
n = argCount();
i = 0;
while i < n [{ affirm i >= 0; affirm i <= n; }] shrinks n - i {   // it ends: the count is not negative
    String::arg(i, 1000).print();
    writeByte(10);
    i = i + 1;
};
return n;
```

Use `std::env` to distinguish an empty argument from a missing one or to read the program name (`argv[0]`).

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

Files are read and written with `std::fs` (see [IO.md](IO.md)). `readToString(path, limit)` is the file at `path` as a `String` of up to `limit` bytes (`limit >= 0`), `read(path, limit)` the same as a `List<Byte>`, `metadata(path)` its `Metadata` (`size`, `fileType`, `mode`, `mtimeSec`), and `writeStr(path, s)` / `write(path, &bytes)` make the file hold those bytes and nothing else (it is made if it is not there). Each gives a `Result` whose error is an `IoError` with an `IoErrorKind` (`NotFound`, `PermissionDenied`, `InvalidInput`, ...); pass a `String` path as `path.asStr()`. This example copies at most 100000 bytes, without opening the destination if the read fails:

```tersus test:check-pass
import std::fs { readToString, writeStr };

input = readToString("in.txt", 100000);
if input is Result::Err { return -1; };
text = input.unwrap();
if writeStr("out.txt", text.asStr()) is Result::Err {
    "could not write\n".printError();
    return -1;
};
return size(text);
```

Paths are byte strings. Each call makes its own NUL-terminated copy. An empty path, an embedded NUL or a path longer than 4095 bytes gives `InvalidInput` rather than a truncated name. File operations can fail independently even with identical arguments. Check the `Result` of each call; the validator cannot infer the file contents. `~` allows the operation to block without a termination proof. Use `std::fs` in place of the old byte-at-a-time file builtins and `String` file methods. See [examples/files.tersus](examples/files.tersus) for a copy that uppercases ASCII letters.

### Linux OS Primitives (`std::os::linux`)

Import explicitly via `import std::os::linux { Memfd, SealedMemfd, raiseStackLimit };`:

- **`Memfd`** (affine, `Drop` closes fd): anonymous Linux memory-backed file created via `memfd_create(MFD_CLOEXEC [| MFD_ALLOW_SEALING])` (`Memfd::create(name: Str, sealable)`, `Memfd::fromBytes(name: Str, data: &List<Byte>, sealable)`, `Memfd::fromString(name: Str, text: &String, sealable)`, `Memfd::fromStr(name: Str, text: Str, sealable)`). Implements `Read`, `Write`, `Seek`, `readAt(offset, dst, maxBytes)`, `len()`, `asRawFd()`, `intoRawFd()`, `close()`, and `sealImmutable(self) -> Result<SealedMemfd, IoError>` (applies `F_SEAL_WRITE | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_SEAL` and verifies via `F_GET_SEALS`, closing the descriptor on any error).
- **`SealedMemfd`** (affine, read-only, `Drop` closes fd): immutable sealed descriptor returned by `Memfd::sealImmutable()` exposing `readAt`, `len()`, `asRawFd()` (for `execveat(AT_EMPTY_PATH)`), and `close()`.
- **`raiseStackLimit(minBytes: Int) -> Result<Int, IoError>`:** raises the calling process's soft `RLIMIT_STACK` via `prlimit64(0, RLIMIT_STACK, ...)` up to at least `minBytes` (clamped at `rlim_max`; `minBytes <= 0` raises soft to `rlim_max`), never lowering the current soft limit and handling unsigned `rlim64_t >= 2^63` / `RLIM64_INFINITY` (`-1`).

### Processes (`std::process` and `std::async::process`)

Import explicitly via `import std::process { Command, Stdio, Child, ChildStdin, ChildStdout, ChildStderr, Output, ExitStatus, id, exit, waitPid, tryWaitPid, setFdNonblocking, pollPipeEvents };` or asynchronously via `import std::async::process { AsyncCommand, AsyncChild, AsyncChildStdin, AsyncChildStdout, AsyncChildStderr, AsyncProcFuture };`:

- **Identity & exit:** `id() -> Int` returns the calling process PID; `exit(code: Int) -> Int` flushes stdout/stderr and terminates the calling process (all threads in its thread group).
- **`Command` & `Stdio`:** `Command::new(program: Str)` configures a program to run via `execve(2)` and `Command::fromExecFd(fd, argv0: Str)` selects an open executable descriptor (such as a sealed `memfd`) via `execveat(AT_EMPTY_PATH)`. Configure arguments (`.arg(Str)`, `.args(&List<String>)`), environment overrides (`.env(Str, Str)`), working directory (`.currentDir(Str)`), stdio streams (`Stdio::inherit()`, `Stdio::null()`, `Stdio::piped()`, `Stdio::fromRawFd(fd)`), and child `RLIMIT_STACK` (`.raiseStackLimit(Bool)`, `.stackLimit(minBytes)`). Embedded NUL bytes or negative descriptors are rejected with `IoErrorKind::InvalidInput` before `fork()`, and pre-`exec` failures (`chdir`, `execve`/`execveat`) are propagated back to the parent over a `CLOEXEC` error pipe as `IoError::fromErrno(...)`.
- **`Child`, pipes, and `Output`:** `spawn()` returns `Result<Child, IoError>`; the `Child` is affine (`Drop` closes un-taken pipes and non-blockingly reaps already-exited children). `takeStdin()`, `takeStdout()`, and `takeStderr()` return `Option` values containing any available affine `ChildStdin` (`Write`), `ChildStdout` (`Read`), and `ChildStderr` (`Read`) handles. `wait()`, `tryWait()`, `kill()`, `waitWithOutput()`, and `waitWithOutputBounded(maxStdout, maxStderr)` manage process completion; `output()` / `waitWithOutput()` concurrently drain stdout and stderr via `poll(2)` so one full output pipe does not block the other. The bounded variants report `IoErrorKind::InvalidInput` if a cap is exceeded.
- **`ExitStatus`:** wraps the raw Linux `wait4(2)` status word with `success() -> Bool`, `code() -> Option<Int>` (`0..255` on normal exit), `signal() -> Option<Int>` (`1..126` on signal termination, `Option::None` for stopped/continued `0x7f` words), and `exitCodeCompat() -> Int` (`128 + signal` when signaled).
- **Async execution (`std::async::process`):** `AsyncCommand` (`spawn`, `status`, `output`, `outputBounded` + `*On<P: ThreadPool>` variants) and `AsyncChild` / `AsyncChildStdin` / `AsyncChildStdout` / `AsyncChildStderr` run blocking waits and pipe I/O on `ioThreadPool()` (or an explicit `ThreadPool`).

### Lists In Native Code

The validator models `List<T>` as a sequence. Native code uses the fields of the library type. This declaration is an excerpt from [lib/std/core/types.tersus](lib/std/core/types.tersus), not a type to redeclare in a program:

```text
@lang("list_literal")
@model(sequence)
struct List<T, a: Alloc> {
    addr: Addr<T>,
    len: Int,
    cap: Int,
    ghost blk: Block<T, a>,
} invariant
    [{
        affirm base(blk) = addr;
        affirm addrBase(addr) = addr;
        affirm addrIdx(addr) = 0;
        affirm whole(blk);
        affirm cap(blk) = cap;
        affirm count(blk) = len;
        affirm len >= 0;
        affirm len <= cap;
        affirm cap = 0 => addr = Addr::null();
        affirm forall j in 0..len: filled(blk, j) = true;
        affirm forall j in len..cap: filled(blk, j) = false;
    }];
```

`lib/std/core/types.tersus` owns the `List<T, a>` (`@lang("list_literal") @model(sequence)`) and `Box<T, a>` (`@lang("box") @model(box)`) structs, their physical `Addr`/`Block` invariants, and their `Drop` impls; `lib/std/core/storage.tersus` (`std::core::storage`) provides the `@model(...)` storage helper functions. List literals and container operations lower directly during elaboration to calls of those `@model(...)` functions. `std::core` compiles through the same pipeline as every other module, while `./tersus validate-self` physically verifies `std::core` storage against its `Addr`/`Block` invariants and callers validate against the abstract sequence/box model through `lib/mir/encode/` (see [MIR.md](MIR.md)).

- **List operations.** `size` reads `len`. To inspect an element without cloning it, borrow it with `getRef`. `getClone` gives an owned copy when `T: Clone`. The storage helpers for in-place `push`, `set` and `pop` are `listPushMut`, `listSetMut` and `listPopMut`. They use the internal helpers `listPush`, `listSet` and `listPop` to put updated storage back into the same list. `set` drops the old element and `pop` discards the last one. Pushing into a full list grows the allocation through its allocator. The `Drop` implementation drops the live elements and releases the storage. A clone has independent list storage.
- **Literals.** A nonempty list literal of numbers, Booleans or bytes can be copied from constant data into its own allocation. A quoted string literal is different: its `Str<'static>` points directly into read-only data.
- **Box operations.** `Box<T>` has one runtime field, `addr`. `Box::new` allocates a slot for one `T`; `Box::unbox` takes the value out. Dropping an intact box drops the value and frees the slot. A `Box<Array<T, N>>` stores the whole inline array in that slot. A `BoxSlice<T>` instead wraps `List<T>` storage and carries its length at runtime.
- **Names and linking.** Normal user compilation reserves `List`, `Box` and
  the native helper function names. Native linking also refuses a user/helper
  function collision, even if the body was copied exactly. Repeated copies of
  a helper unit deduplicate only with the same unit identity and contents.
- **After erasure.** A list retains `addr`, `len` and `cap` in that order. The ghost `Block` describing which slots are initialized takes no runtime space. `tersus owned <file>` shows the resulting calls, moves and drops.

### Structs with sizes

A struct can have sizes too: `struct Packet<n>` is a struct for each size, and a type gives them, as `Packet<4>`. A field can use the size, or hold another struct of the same size:

```tersus test:check-pass
struct Packet<n> {
    id: Int,
    body: Array<Int, n>,
};

struct Frame<n> {
    kind: Int,
    packet: Packet<n>,
};

impl Packet<3> {
    fn middle(self: &Self) -> Int { return get(self.body, 1); };
};
fn frame<m>(kind: Int, p: Packet<m>) -> Frame<m> {
    return Frame<m> { kind: kind, packet: p };
};

a = Packet<3> { id: 7, body: #[1, 2, 3] };
f = frame(5, a);
g = frame(6, Packet<1> { id: 1, body: #[10] });
return (f.packet.middle(), size(g.packet.body));   // (2, 1)
```

- **Each size gives a distinct type.** `Packet<3>` and `Packet<2>` are not interchangeable. Write the size in a type (`Packet<3>` or `Packet<m>`), not `Packet` or `Packet<?>`. A literal can specify the size or let the field types determine it, as in `Packet { id: 7, body: #[1, 2, 3] }`.
- **A function with sizes takes any of them.** `frame` infers `m` from the packet and uses the same `m` in the returned `Frame`. The first call makes a `Frame<3>` and the second a `Frame<1>`. The function takes ownership of the packet; the example does not need a copy.
- **It is an ordinary struct otherwise**: held inline (a `Packet<4>` is the words of its fields), read with `.`, updated with `..base`, held in a `Box` or a list, compared if it implements `Eq`, and printed as `Packet { id: 7, body: [1, 2, 3] }`. A struct with sizes may hold itself in a `Box` (`next: Box<L<n>>`), not by value.
- **Methods and traits can target a concrete size.** `impl Packet<3>` can define `middle` using index 1 without a bounds precondition. The method is not available on `Packet<1>`. Use `impl<n> Packet<n>` for methods shared by all sizes. For a runtime-sized heap buffer, use `BoxSlice<T>` instead of an unsized field. Both structs and enums accept type and size parameters (`struct Packet<T, n>`, `enum Fixed<T, n>`).
- **How it is made.** Each concrete size determines the layout of the fields. The compiler specializes `frame` for the sizes it uses, substituting each size in both `Packet<m>` and `Frame<m>`.

See [examples/sized_structs.tersus](examples/sized_structs.tersus) for `Clone` and `Copy` implementations, a blank packet built from an array shape and a struct update with `..base`.

### Elements that own something

An array owns its elements as a struct owns its fields. Moving the array transfers ownership. Dropping it drops the elements; replacing an element drops the old one. An array of lists is not `Copy`. To fill it from a single list, use `Array::filled`, which clones the list into each slot:

```tersus test:check-pass
a = Array::filled(3, [1]);    // Array<List<Int>, 3>: three independent lists
a.set(1, [2, 3]);             // drop the previous list in slot 1
l = a.getClone(0);            // keep the original list in the array
l.push(9);
return (a, l);                // ([[1], [2, 3], [1]], [1, 9])
```

- **Copy, clone or move.** `array(n, x)` requires `Copy`. `Array::filled(n, x)` requires `Clone`. `Array::fromList(xs)` moves the elements, and `a.set(i, x)` takes the replacement. Borrow with `a.getRef(i)` or make an independent copy with `a.getClone(i)` or `clone(get(a, i))`. Array equality uses the elements' `Eq` implementation. See [examples/array_owners.tersus](examples/array_owners.tersus).
- **Literal elements.** `#[...]` supports `Int`, `Byte`, `Bool` and nested array literals of these types. `#[[1], [2]]` is not an array literal of lists. Use `let a: Array<List<Int>, 2> = Array::fromList([[1], [2]]);` instead.
- **Element restrictions.** Functions and direct reference types (`&T`, `&mut T`) cannot be array elements.
- **Frame limit.** The 8192 words an array held in a frame can have are counted in words of the elements (`Array<P, 3000>` for a struct of 3 words takes 9000).
- **On the heap.** `BoxSlice::filled(n, x)` and `BoxSlice<T>` hold elements of any of these types too and free them when dropped.

A list can be cloned but cannot be copied implicitly:

```tersus test:check-fail
// error: array(n, x) requires a Copy element type, got List<Int>
return array(3, [1]);
```

## Custom Allocators And Regions

Custom allocators and region types let code parameterize allocation by a region (`a: Alloc`) and scope local allocators with `with` blocks (`ALLOCATORS.md`).

- **Traits and standard allocators**: `Allocator`, `BulkFree: Allocator`, and `System` are in the prelude (`lib/std/core/ownership.tersus`). `import std::alloc { Arena, ArenaMark, LocalHeap, Pool, StatsAlloc, Checked, Fixed, trimHeap, liveSlabBytes };` provides:
  - `Arena`: bump allocator over OS pages with geometric chunk growth (`Arena::new(bytes)`, `Arena::withChunkSize(initial, maxChunk)`, `Arena::unbounded()`, `ar.reset()` via `&mut Self`, `ar.used()`, `ar.capacity()`, `ar.mark()` / `ar.rewind(mark)`), implementing `Allocator`, `BulkFree`, and `Drop`.
  - `LocalHeap`: single-threaded lock-free 39-class slab allocator (16 B–64 KiB slabs plus direct OS pages for larger blocks; `LocalHeap::new()`, `lh.liveCount()`, `lh.liveBytes()`, `lh.mappedBytes()`), implementing `Allocator` and `Drop`.
  - `Pool`: fixed-slot O(1) free-list slab allocator (`Pool::new(slotBytes, chunkSlots)`, `pl.slotBytes()`, `pl.liveCount()`, `pl.mappedBytes()`, `pl.reset()`), with a separate chain of mapped blocks for oversized allocations, implementing `Allocator` and `Drop`.
  - `StatsAlloc`: instrumented wrapper over the system allocator (`StatsAlloc::new()`, `st.allocCount()`, `st.resizeCount()`, `st.freeCount()`, `st.liveCount()`, `st.liveBytes()`, `st.peakBytes()`, `st.totalAllocatedBytes()`, `st.resetStats()`), implementing `Allocator`.
  - `Checked`: per-allocation checking allocator (`Checked::new()`, `ck.liveCount()`, `ck.liveBytes()`, `ck.liveBytes()`), implementing `Allocator` and `Drop` (fails on drop if allocations remain live).
  - `Fixed<cap>`: zero-syscall bump allocator over an inline `Array<Int, cap>` (`Fixed::fromArray(array(64, 0))`, `fx.used()`, `fx.remaining()`, `fx.canAllocBytes(bytes)`, `fx.reset()`), implementing `Allocator` and `BulkFree`.
  - `System`: zero-sized global allocator; erased to direct `Addr::alloc`/`Addr::resize`/`Addr::free` during monomorphization (backed by 43 homogeneous per-class slabs covering 16 B–1 MiB with O(1) automatic `munmap` past a bounded warm reserve, plus direct `mmap`/`munmap` for >1 MiB blocks). `trimHeap()` unmaps all globally cached warm empty slabs back to the OS (exiting threads also flush their per-thread caches via `allocThreadExit`), and `liveSlabBytes()` reports total OS-mapped bytes currently held in pooled `System` slabs.
- **Region parameters and implicit regions**: the library types `List<T, a: Alloc>` and `Box<T, a: Alloc>` (and any struct or enum containing them, such as `String`, `HashMap`, `HashSet`, or user records) carry an implicit region parameter when a region is omitted. Functions that mention a region-bearing type receive an implicit context region (`ctx`), while top-level code defaults to `System`. Inside `with ar { ... }`, allocations for lists, owned strings, `Box::new`, clones and region-polymorphic calls default to `ar`. A quoted literal is still a `Str<'static>` view and needs no allocation. Explicit region parameters (`a: Alloc`) can still be written on types and functions (`struct Slab<T, a: Alloc> { ... }`, `fn makeSlab<a: Alloc>(...) -> Slab<Int, a>`). Borrows (`&T`) accept any region of `T`; `&mut T` preserves region identity. Inside a region-polymorphic function, `a.alloc(n)`, `a.resize(p, n, b)`, and `a.free(p, b)` dispatch to the specialized allocator kind (`&K` handle threaded automatically during specialization; erased for `System`).
- **The `with` block**: `with ar { ... }` lends `ar` immutably for the block and introduces a fresh scoped region named `ar`. Values whose type mentions `ar` (including `Block<T, ar>`) cannot escape via `return`, assignment to an outer variable, or use after the block, and are dropped on every exit. `with System { ... }` switches the context back to `System`.
- **Permission helpers & CLI**: `Block::assumeResized(b, q, n)` and `Block::retire(b)` support custom `Allocator` implementations; `tersus sig <file> <function>` prints a function's elaborated signature including its region parameters.

## Current Limitations

- Validation is incomplete. A refusal can mean the claim is false or the validator couldn't derive it. See [How validation works](#how-validation-works) and [Debugging proofs](PROOF_HELPER.md). A variable product or divisor generally needs more help than multiplication or division by a constant. In particular, `x / c * c = x` need not hold after rounding.
- In `forall`, `in lo..hi` is half-open. You can also use `where` guards without a range. Quantifiers cannot nest and there is no `exists` syntax. Name the read you need in an `affirm` or `define` and establish its guards. State a loop invariant if the inferred facts do not describe how the result grows.
- A [termination measure](#termination) is a single decreasing value, not a lexicographic tuple. `continue` must still make progress. A loop or function marked `~` may not terminate.
- Branching expressions and value blocks are runtime code, not proof terms. A `define` or termination measure cannot contain their control flow. A plain `fn` value does not carry a named target's contracts. Use an [explicitly contracted function type](#function-values) when the caller needs those facts.
- An empty list may need a type, as in `let fields: List<Field> = [];`. `array(n, x)` needs a `Copy` element. Use `Array::filled` for explicit cloning. A very deep recursive call, clone or drop can exhaust the stack even when termination is proved.
- Variadic packs cannot be forwarded in a contract or validation statement. A function with a pack is not a function value. See [Variadic functions](#variadic-functions).
- Only `//` line comments are supported. The CLI reads UTF-8 files or `-` for standard input and does not have a REPL.

## Lifetimes

Named lifetime parameters (`'a`, `'b`, `'static`), named mutable borrows (`&'a mut T`), and outlives bounds (`'a: 'b`, `T: 'a`, `T: 'static`) are supported on functions, structs, enums, traits, trait methods, impls, and lending Generic Associated Types (`type Item<'a> where Self: 'a;`; see `REFERENCES.md` § Named Lifetimes and § Associated Types, GATs, and Lending GATs). Proof-gated lifetime rebinding (`affirm 'a: 'b;` and `affirm T: 'a;` in blocks and function/trait `requires` preconditions; a statement assertion holds only for the rest of its own block, `if` branch, `match` arm, or `let ... else` failure block, and `affirm S: 'static;` for a concrete type `S` is discharged statically only when `S` holds no borrowed reference, otherwise the validator must prove it; `expr as &'b T` / `expr as &'b _` / `expr as &'b mut T` / `expr as &'b mut _` / `expr as 'b` / `expr as PairView<'c, 'd>`, and `affirm live(r);` call witnesses) is checked by the validator with zero runtime cost. Lifetimes are erased before codegen; `'static` mutable references (`&'static mut T`) are refused.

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
