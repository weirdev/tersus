# AST as data

The native frontend exchanges AST and interface data without running the proof
engine. The current formats are described under [Versioned ownership transport](#versioned-ownership-transport)
and [The parser written in Tersus](#the-parser-written-in-tersus). References to
the former Haskell frontend and version-1 AST are historical.

## APIs

Haskell (`src/AstData.hs`):

```haskell
writeParsed     :: [Statement] -> Result String String
readParsed      :: String -> Result [Statement] String
writeInterfaceRecord :: InterfaceRecord -> Result String String
readInterfaceRecord  :: String -> Result InterfaceRecord String
writeBuiltinTable    :: [BuiltinRecord] -> Result String String
readBuiltinTable     :: String -> Result [BuiltinRecord] String
writeMirPayloadLines :: [Statement] -> Result [String] String
readMirPayloadBytes  :: [ByteString] -> Result [Statement] String
```

`InterfaceData.writeInterface`/`readInterface` write and read an
`Interface.ModuleInterface` through `InterfaceRecord`, its plain-syntax form
(`AstData` stays below the checker). The builtin table lives in Tersus
(`lib/elaborate/builtintable.tersus`), used in-process via `"builtins default"`
on elaboration requests.

`writeParsed` writes the supplied syntax, including `Mark`s when the parser
kept locations.

Tersus (`lib/data/reader/reader.tersus`, read by the entry of the
`ast_reader` package, `lib/ast_reader/ast_reader.tersus`):

The reader imports `data::codec::codec` for the shared token, integer, escaping
and size/type wire codec, `data::intrinsics::intrinsics` for the canonical
`AstPrim` primitive enum and wire codec (shared with the parser, elaborator,
and MIR passes alongside `MirBinOp` and `MirIntrinsic`), and `data::ast::ast`
for the AST arena schema and writer. The native parser imports those same
modules but not the reader, which
is a module of its own (`data::reader`) with the strict record, reference and
UTF-8 checks, so that anything written in Tersus that reads the data reads it
the same way. MIR records remain in the MIR package. The
codec's type writer has one mode for older MIR data (`printTypeWith` with
`listTokens`), which the MIR eraser writes with.

- `readAst() -> Parsed<AstProgram>` reads standard input. Only `ok: true` gives
  a usable program.
- `printAst(p: &AstProgram) -> Int` writes the program and returns its byte count.
- `AstProgram` carries its stage, `List<AstNode>` arena and root ID.
  `AstNode` is a discriminated union of typed syntax payloads: `AstValue`,
  `AstBody`, `AstExpression`, `AstStatement`, `AstTermination`, `AstValidation`,
  `AstProof`, `AstRule`, `AstSignature`, `AstTraitFn`, `AstBound`, `AstArg`,
  fields/variants, options and typed list links. Reference fields are integer
  IDs whose required kinds are checked before the program is returned.
- With no argument, the executable reads and writes. `mutate` changes every
  primitive `Plus` node to `Minus` before writing, to demonstrate an AST edit,
  not token forwarding. It does not repair contracts or occurrence types;
  edits must be checked by the appropriate later compiler stage. `count` writes
  the unmodified AST and returns the writer's byte count, for testing the
  `printAst` API (the runtime prints that count after the data).
- Malformed input or an unknown argument reports an error and returns `1`,
  like the MIR reader (the native runtime prints the returned value).

The syntax includes complete native and builtin function values: parameter
names, signatures, contracts, exported proofs, bodies and termination clauses.
Builtin values are **not** reconstructed from the standard library: that would
lose metadata, because `Eq Value` deliberately ignores a builtin's metadata.
`Ctor` arguments are structural `ArgSize`/`ArgType` nodes, and `Field` preserves
its optional owner. Primitive names come from `BuiltinRegistry`; parameterized
builtins (`Ctor`, `Field`, `Is`, `Project`, `Cast`, `ToWord`, `FromWord`, `Rel`) have their
own payloads. All fixed-width narrowing and widening intrinsics are covered.

No `Iota`, solver, term table, rule environment or proof-engine execution state
is serialized. Syntactic axioms and proofs are `AxiomDef` and `ProofDef`, not
an execution `RuleContext`.

## Parsed patterns and checked decision plans (version 2)

`Match SUBJECT ARMS`, `IfLet SUBJECT PATTERN YES NO`, `LetPattern PATTERN SUBJECT`, `LetElse PATTERN SUBJECT OTHERWISE`, and `WhileLet PATTERN SUBJECT VS T XS` are statements.
`MatchExpr SUBJECT ARMS` and `IfLetExpr SUBJECT ARM NO` are expressions.
Statement bodies refer to `Statements` lists; expression bodies refer to an
expression. `IfLetExpr` uses a single `FlatExprArm` (with `FlatExprArmEnd` as its tail) for the success pattern and body (`GuardedExprArm` is refused on `IfLetExpr`). Match lists use `FlatStmtArm PATTERN BODY TAIL`/`GuardedStmtArm PATTERN GUARD BODY TAIL`/`FlatStmtArmEnd` (kind `56`) and `FlatExprArm PATTERN BODY TAIL`/`GuardedExprArm PATTERN GUARD BODY TAIL`/`FlatExprArmEnd` (kind `57`) where `GUARD` is a `parsed`-stage `Expression` (kind `6`).

Pattern nodes (kind `55`, `parsed` stage only):
- `FlatPattern CTOR BINDINGS LINE COL` holds a constructor name and a list of `FlatBinding FIELD BINDER TAIL LINE COL` records ending in `FlatBindingEnd`.
- `PatWild LINE COL` matches any value without binding.
- `PatBind NAME LINE COL` binds a value to a local name.
- `PatTuple ITEMS LINE COL` matches a unit or tuple using a list of `PatItem PATTERN TAIL` records ending in `PatItemEnd` (kind `59`).
- `PatCtor CTOR FIELDS HAS_REST LINE COL` matches a struct or variant constructor using a list of `PatField FIELD PATTERN TAIL LINE COL` records ending in `PatFieldEnd` (kind `60`).
- `PatBool VALUE LINE COL` matches a `Bool` literal (`true` or `false`).
- `PatInt NAME LINE COL` matches an unsuffixed integer literal (`NAME` holds the canonical signed decimal string, coerced to the scrutinee's `<=64-bit` integer type).
- `PatIntRange LO HI LINE COL` matches an unsuffixed half-open integer range `LO..HI` (`LO <= x && x < HI`, `LO < HI`, both `Name` records holding canonical signed decimal strings).
- `PatIntRangeIncl LO HI LINE COL` matches an unsuffixed inclusive integer range `LO..=HI` (`LO <= x && x <= HI`, `LO <= HI`, both `Name` records holding canonical signed decimal strings).
- `PatTypedInt NAME KIND LINE COL` matches an explicitly suffixed integer literal (`NAME` holds the canonical signed decimal string; `KIND` is the `IntKind` tag `0..11`).
- `PatTypedIntRange LO HI KIND INCLUSIVE LINE COL` matches an explicitly suffixed integer range (`LO..HI` when `INCLUSIVE` is `false`, `LO..=HI` when `INCLUSIVE` is `true`; `KIND` is the `IntKind` tag `0..11`).
- `PatOr ITEMS LINE COL` matches an ordered disjunction `p1 | p2 | ...` using a list of `PatItem PATTERN TAIL` records ending in `PatItemEnd` (kind `59`); all alternatives expose the same binder names with compatible types, borrow modes, and ghostness, unified onto one shared `$local` per binder name.
- `PatSeq PREFIX REST SUFFIX HAS_REST LINE COL` (tag `318`, kind `55`) matches a sequence pattern (`[]`, `[x]`, `[a, b]`, `[first, ..rest, last]`) over `Array<T, N>`, `Slice<'a, T>`, or `List<T, a>`, using `PatItem` lists (kind `59`) for `PREFIX` and `SUFFIX`, an `OptName` (kind `19`) for optional named `..rest`, and one-based coordinates. When `HAS_REST` is `false`, `REST` must be `NoName` and `SUFFIX` must be `PatItemEnd`.
- `PatStr VALUE LINE COL` (tag `324`, kind `55`) matches a `Str<'a>` or `String` literal (`VALUE` is a kind `4` `VList` of byte `VInt`s, identical to `StringLit` for lossless `\0`/`\n`/`\"`/UTF-8 round-tripping).
- `PatAt NAME PATTERN LINE COL` (tag `325`, kind `55`) binds `NAME` (kind `1`) to the matched slot while matching subpattern `PATTERN` (kind `55`), parsing tighter than `|` and chaining right-associatively (`x @ y @ Pat`).
- `PatConstRange LO HI LOMODE HIMODE INCLUSIVE LINE COL` (tag `327`, kind `55`) matches an integer range with at least one named `const` endpoint (`LO..HI`, `LO..=HI`, `0..=MAX`, `LO..`, `..HI`, `..=HI`, `-CONST..=CONST`). `LO` and `HI` are `OptName` records (kind `19`, `NoName` iff the corresponding mode is `0`, `SomeName` otherwise); `LOMODE`/`HIMODE` encode `0` = open, `1` = const path, `2` = negated const path, `3` = unsuffixed integer literal, `4..15` = typed integer literal (`4 + IntKind` tag `0..11`). The reader requires at least one const endpoint (`1` or `2`), at least one non-open endpoint, and forbids `INCLUSIVE = true` with `HIMODE = 0`. Pure literal ranges stay on `PatIntRange`/`PatIntRangeIncl`/`PatTypedIntRange`; standalone bare `const` patterns parse as `PatBind` and qualified `const` patterns (`mod::CONST`, `Type::CONST`, `Self::CONST`) as fieldless `PatCtor`.

Checked decision plan nodes (`elaborated` stage only):
- `MatchPlan SETUP PLAN ARMS WRAPPED` (statement), `MatchPlanExpr SETUP PLAN ARMS` (expression), `LetElsePlan SETUP PLAN BINDERS OTHERWISE` (statement), and `WhileLetPlan SETUP PLAN BINDERS VS T XS` (statement) carry checked setup statements, a `DecisionStep` list (kind `61`: `DecisionStepEnd`, `DecisionBind STMT NEXT TAIL`, `DecisionSwitch CASES FALLBACK TAIL`), and checked arm bodies (`LetElsePlan` keeps success `BINDERS` in the surrounding scope and drops owned initializer/test temporaries before `OTHERWISE`, which must structurally diverge with no CFG edge to the continuation; `WhileLetPlan` lowers to a `LoopRec` whose `LoopCfg` cutpoint sits before `SETUP`, checking `VS`/`T` in the outer scope, dropping owned per-attempt temporaries on mismatch before exiting and in LIFO order after `BINDERS`/`XS` on each latch). Each `DecisionBind` `STMT` must be either `Let` or `ValidationStatement` wrapping `ProofAssert` (never `Assume`, `Rewrite`, `AssignProofVar`, or any other statement).
- `DecisionSwitch` holds a `DecisionCase` list (kind `62`: `DecisionCaseEnd`, `DecisionCase TEST TARGET TAIL`). Step targets are non-negative step indices (`>= 0`) or encoded arm indices (`-1 - armIndex < 0`), preserving the arena's strict single-parent tree invariant (`validDecisionPlanWithArms(..., 2)` for `LetElsePlan` and `WhileLetPlan`).
- Coordinates are one-based. Flat matches continue to elaborate directly to checked `Let`, `Block`/`BlockExpr`, and `If`/`IfExpr` records; irrefutable `LetPattern` splices checked `Let` statements directly into the enclosing scope; structural matches emit `MatchPlan`/`MatchPlanExpr`, `let ... else` emits `LetElsePlan`, and `while let` emits `WhileLetPlan`, lowering to CFG blocks with linear `isvariant` switch chains.

From `tersus/`, after building the compiler and setting the verified
`TERSUS_RUNTIME_SEED_FILE` (or staging `bootstrap/runtime.ll`), run
`bash scripts/check-flat-pattern-integration.sh ./tersus`. The compiler & MIR CI
bucket runs the same command. It uses the explicit `data`, `mir` and `compiler`
package roots as needed, warms an isolated cache with `tersus check`, and passes
that cache's certified validator executable to the projection fixture. It checks
the fixtures' returned integers, not just the `tersus run` process status. The
loop fixture checks two distinct matches over two reference-analysis rounds:
one coverage check per site and one cache hit per site. The projection fixture
validates a guarded read, an entry read before any explicit tag test, and rejected
reads after a wrong edge, a write, or removal of the entry fact. It does not execute
the rejected MIR. The proof encoder checks the current argument passed to a
variant-typed by-value formal on direct and supported indirect calls, and before
using a named callee's proof contract. Modeled call shortcuts and proof templates
that cannot encode that check reject narrowed formals. Returning an enum value
uses its parent layout and does not give the caller a tag fact. A generic proof
cannot cover a tag obligation exposed by a concrete call signature; those MIR
copies are checked again, including uses in proofs. The validator fixture tests
covered direct and indirect calls and an ordinary `fn(Int)` control.

## Version 1 (historical)

The original Haskell frontend used the headers below. The current native AST
reader rejects version 1; one-shot parser replies use `tersus-ast 2 parsed`.

The first record was exactly one of:

```
tersus-ast 1 parsed
tersus-ast 1 elaborated
tersus-ast 1 interface
tersus-ast 1 builtins
tersus-ast 1 mir
```

Each subsequent line is one node. Its zero-based ID is its position after the
header. The final line is `root ID`; no other record or blank line may follow.
A final newline is optional. Empty records are refused.

A reference must point to an earlier node of the required kind. Every node
except the root must be referenced **exactly once**, and the root must be the
last node. Thus the arena is a tree, not an arbitrary graph: dangling, forward,
cyclic, reused, wrong-kind and unreachable references are errors. This avoids
exponential expansion when Haskell reconstructs recursive syntax.

Lists are typed links, not variable-length node records. For example,
`StatementsEnd` has no fields; `StatementsCons HEAD TAIL` references a
`Statement` and another `Statements` node. `Break` and `Continue` are
argument-free statements. `LoopStep S` refers to the generated increment
statement at the end of a counted loop, which a `continue` must run.
`InvariantDef ATOMIC SHARED NAME PARAMS STATE CTX GHOSTS INV STEP HASSTEP
MONOTONIC` is a `local_invariant`, `atomic_invariant` or `atomic_invariant
shared` declaration: its type-parameter `Names`, the state parameter's name,
the context parameters and the non-`pub` ghost parameters as `Fields` (a
context field marked pub was written `pub ghost`), its `invariant` and `step`
clauses as `Validations`, and whether a `step` block (and `monotonic`) was
written. `InvOpen TARGET BINDERS BODY` is a `local(inv) |ghost st| { ... }` or
`local(inv) |cur, ghost st| { ... }` open expression; BINDERS holds `st` or
`cur, st`; the reader refuses an empty list or more than two names (the
zero-binder `atomic(...) { op }` and binderless `local(...) { op }` forms are
retired and refused by the parser). Both
appear only in parser output: `lib/elaborate/invariants.tersus` lowers them
before anything else reads the program. The lowering names the builtins it
uses by their typed `Builtin` values and the traits its impls implement
(`Clone`, `Copy`, `Drop`) by `$lang$<Role>` names, which elaboration binds to
the lang item's single provider once the module's own `@lang` declarations are
known; neither is a source spelling, so no declaration in the user's module
can capture them.
Other list kinds are `Names`,
`Values`, `Expressions`, `Validations`, `Proofs`, `Fields`, `Variants`,
`ValueFields`, `Types`, `Args`, `TraitFns` and `Bounds`.

Names and decimal literal text are also linked: `NameEnd`, and
`NamePart "TEXT" TAIL`. Haskell splits names into at most 512 Unicode scalar
values per part. Strings use the MIR escaping: printable ASCII bytes except
`"` and `\` appear literally, and all other UTF-8 bytes are uppercase `\xHH`.
Malformed escapes, missing separators and invalid UTF-8 are refused. No name
is normalized. The reader consumes its growing string when joining decimal
chunks, preserving their byte order without cloning each accumulated prefix.
`VInt NAME` contains decimal text, so a constructed Haskell
syntax value outside the runtime's signed-64-bit range is also lossless.
The source parser still rejects out-of-range integer literals before producing
an AST; this bridge does not change that behavior. Size arguments also have to
fit the signed-64-bit AST/MIR representation, so the native parser refuses an
oversized size before checking. The retired Haskell grammar could construct
that unsupported AST and leave the rejection to the checker.

Example: the syntax `[Return (Val (VInt 7))]` is:

```
tersus-ast 1 parsed
StatementsEnd
NameEnd
NamePart "7" 1
VInt 2
Val 3
Return 4
StatementsCons 5 0
root 6
```

An elaborated root is `Elaborated STATEMENTS TYPES`, where `TYPES` references
the complete occurrence-type list, in the order the lowering takes them. It is
the elaborator's own arena, which its lowering reads; the host neither writes
nor reads one. All other syntax node tags are their
Haskell constructor names, with fields in constructor order. `FieldBuiltin`
is the builtin `Field`; `Field` is the `(name, Type)` field declaration.
`Bound`, `Variant`, `ValueField` and `Signature` follow their Haskell tuple or
constructor order. Options are `NoName`/`SomeName NAME` and
`NoTermination`/`SomeTermination TERMINATION`. Booleans are `true`/`false`;
relations are `Eq`, `NotEq`, `Lt`, `Gt`, `LtEq`, `GtEq`.

The parser writes a function of an impl as an `Assign` of `<Type>::f` (or
`<Type as Trait>::f`), except one with bounds of its own, which stays a
`BoundedDef` whose `Assign` names the bare `f`; the elaborator renames it to
`<Type>::f` as it reads the parsed file, before anything else looks at it.

An elaborated program is the `Instance` records first, then the module's
statements, then a `BoundedDef BOUNDS STATEMENT` for each function with bounds
the module defines: its body as checked against its bounds, an `Assign` of the
function with its type parameters as parameters, whose expression types follow
the module's in the type list. `Instance NAME FUNCTION ARGS NAMES SIGNATURE`
(response only; no parser writes it) says what a callee name the program uses
and does not define stands for: the copy `NAME` (`total[List<Int>]`) of the
function with bounds `FUNCTION` for the type and size `ARGS`, which may name the
type parameters of the function with bounds that uses it, or, with an empty
`FUNCTION` and no `ARGS`, a function a bound gives (`<$param T as Tr>::g`;
`FUNCTION` is `$builtin` for one of the prelude's `Sequence` or `Growable` that a
builtin has), with the parameter names and signature of `NAME`. The records are
in name order and claim no expression types (MIR.md, "The copy step").

A variadic function's pack of types is the type parameter `..T` (the name keeps
its dots, which no program can write as a name), in the signature's type
parameters and in its `Bound` records, and its pack parameter has the type
`param "..T"`, or `ref` of it when lent; the elaborator names the type of an
element `..T#k` for `get(args, k)` and `..T@n` for any other element, and writes
`get(args, k)` as the builtin `Field` with the owner `$pack` and the field `k`. A call that forwards the pack, or `slice(args, a, b)`, gives
three arguments in its place: the pack variable, then the bounds of the part
forwarded (`0` and `size(args)` for all of it); its `Instance` names the
caller's pack among its type arguments (`g['..T]`), and its signature has the
parameters `rest` (of the pack type, `ref` when the callee's pack is lent),
`rest lo` and `rest hi` in place of the callee's pack (MIR.md, "Copies of
variadic functions").
`PackLoop INDEX ELEMENT PACK LO HI TAKE VALIDATIONS STATEMENTS` (parser and
response) is a loop over the pack, which each copy unrolls: the index runs from
`LO` to `HI - 1`, the element is the argument at the index (the parser names the
one the program does not, `$index LINE:COL` or `$element LINE:COL`; a range loop
names no element and reads none), `TAKE` is `true` for `for a in args`, and
`VALIDATIONS` is the invariant the program writes (`for a in args [{ ... }]`),
which holds where each iteration starts, before its element.
The parser writes it whatever the pack's passing, which it does not know;
the elaborator keeps it `true` only for a pack taken by value, whose loop
takes the elements, and writes `false` for a lent pack. In an elaborated program its first expression type is the element's.

A mir root is a `Statements` list: the validator's payloads of a lowered unit,
each one statement record (`MIR.md`, "Version 4: a lowered unit"). The full
proof-MIR reader resolves these records before running MIR passes.

An interface root is `Interface PACKAGE MODULE TYPES CTORS GENERICS INVARIANTS
TRAITS TRAITPARAMS FUNCTIONS IMPLS ASSOC IMPLARGS IMPLBOUNDS COPIES LINEAR DROPS
AXIOMS PROOFS EXTERNS TEMPLATES COMPANIONS`, the fields of
`Interface.ModuleInterface` in order (`MODULE` is an optional name). A map is
an `Entries` list (`EntriesEnd`, `EntriesCons ENTRY TAIL`) in ascending key
order, with no key twice, and every entry of one map is of the one kind it
holds: `NamesEntry NAME NAMES` (types, trait parameters, companions),
`CtorEntry NAME OWNER FIELDS`, `GenericEntry NAME NAMES FIELDS`,
`GenericEnumEntry NAME NAMES VARIANTS` (in the `GENERICS` list alongside `GenericEntry`),
`InvariantEntry NAME VALIDATIONS`, `TraitEntry NAME SUPERS WHEREPREDS TRAITFNS ITEMS`,
`FunctionEntry NAME NAMES SIGNATURE VALIDATIONS VALIDATIONS OPTTERMINATION
PROOFS`, `PairEntry NAME NAME` (impls), `AssocEntry NAME NAME OPTNAMES`,
`ImplArgsEntry NAME NAME TYPE ARGS`, `ImplBoundsEntry NAME NAME BOUNDS WHEREPREDS`,
`ImplAssocTypeEntry TRAITSPEC OWNER NAME TYPE` (in the optional 28th `IMPLASSOCTYPES` slot on `Interface`), `GenericBoundsEntry NAME WHEREPREDS` (in the optional 29th `GENERICBOUNDS` slot on `Interface`), `ConstEntry TRAITSPEC OWNER NAME TYPE EXPRESSION` (in the optional 30th `CONSTS` slot on `Interface`), and
`TemplateEntry NAME BOUNDS WHEREPREDS TYPEENTRIES OPTTYPE NAMES SIGNATURE VALIDATIONS
VALIDATIONS OPTTERMINATION STATEMENTS`, of which a call is checked against the
name, bounds, return type, parameter names and signature: the elaborator writes
the `TypeEntry NAME TYPE` list, the contracts, the termination and the body
empty, and reads none of them (the record keeps them for the pinned seed until
the next one). The companions map is written empty. A set is a `Names` list in ascending order; `OptNames` is a
list of `NoName`/`SomeName`, and `NoType`/`SomeType TYPE` an optional type.
Both readers refuse an entry of the wrong kind for its map and entries or set
members out of order (Haskell in `InterfaceData`; names compare by code point,
which is UTF-8 byte order, and a pair by its first name, then its second).

The field after `CONSTS` is `IMPLHEADERS` (token 30, counting `Interface` as token 0).
It is a list of `ImplHeaderEntry PACKAGE MODULE ID TRAITSPEC OWNER METHOD SELF ARGS TARGET`
records, not a sorted map. `ID` is a nonnegative integer; `SELF` references a type,
`ARGS` an argument list, and the other fields names. The checked module emits only its
own records in declaration order. A trait impl has a record with empty method and
target even when it supplies no methods. Explicit and derived methods carry their actual symbol;
an empty trait name denotes an inherent method. Package, module and the local ordinal
identify a declaration independently of the sorted definition table. An inherited
default contributes an association for the local impl, not a new method definition.

A parsed `ImplDef` with size binders wraps its receiver in `TForall` so the checker
can distinguish impl bindings from file constants and method-local bindings. The
checked `SELF` has no such wrapper: a resolved size constant is numeric, while a
bound size remains a parameter. An associated size that depends on a type parameter
uses `size sassoc` with its checked owner, trait and arguments, not a type variable.
The declaration and its methods use the same receiver checked under the impl's
bounds and `where` constraints. If a package constant or associated type projection
is not yet available, the producer keeps the declaration scope with the pending
receiver. The `IMPLARGS` record still describes ordinary dispatch without header
rewriting. For example, `P<N>` keeps its size parameter there even when its
coherence header says `P<3>`. Before checking a consumer, the loader normalizes the producer's `IMPLARGS`
dispatch record under its producer scope (including `Array` receiver
normalization) and cross-checks it against `IMPLHEADERS` after loading
dependencies that may supply projection values. Canonical positions (outer
heads, non-size type arguments, normalized `Type::TProj`, literal `SizeConst`,
and `SizeAssoc` item names) must match structurally; for uncanonicalized legacy
`SizeParam` and `SizeAssoc` positions whose impl-level size binders and
file-local import tables are intentionally omitted from `IMPLARGS`,
`IMPLHEADERS` is the authoritative producer-checked size record (validated
recursively by receiver-shape checks and diamond origin consistency). It never
substitutes the coherence header into the dispatch table.

The reader requires all 30 fields (31 tokens, rejecting truncated legacy arities), and the checker requires the new section,
including an empty list when appropriate. It checks receiver shapes and matches each
producer's headers against its own definitions, associations and trait impl records
before checking coherence across dependencies. A previous import cannot supply a
missing header. Associations are exported per origin, so a local trait method does
not re-export an imported inherent method with the same name.
Canonical type names and generic parameters are collected before decoding receiver types. Field or
variant data and `where` constraints are filled independently: a zero-field type can
still have bounds.

`TraitDef NAME PARAMS SUPERS TRAITFNS ITEMS` and `FnTraitDef KIND NAME PARAMS SUPERS TRAITFNS ITEMS` carry structured supertraits (`AstTraitRefs` / `TraitRef NAME ARGS CONSTRAINTS`, or higher-ranked `QuantTraitRef LIFETIMES NAME ARGS CONSTRAINTS` with kind `47`, replacing the legacy `":Super"` string-prefix encoding) and associated item declarations (`TraitTypeDef`, `TraitConstDef`). `Bound PARAM TRAIT TYPES CONSTRAINTS` (and higher-ranked `QuantBound PARAM LIFETIMES TRAIT TYPES CONSTRAINTS`, kind `14`) carry associated constraints (`AssocTypeEq`, `AssocTypeBound`, `AssocConstEq`), and `WhereDef WHEREPREDS STMT` (`WhereTypeBound`, higher-ranked `WhereQuantTypeBound LIFETIMES TYPE BOUNDS` of kind `51`, `WhereTypeEq`, `WhereConstEq`, `WhereLifetimeOutlives`, `WhereTypeOutlives`), `ImplTypeDef`, `ImplConstDef`, `ConstDef`, and `ConstFnDef` represent `where` clauses, associated impl items, and `const` / `const fn` declarations (see `ASSOC_TYPES_CONSTS.md`). In all three higher-ranked forms, `LIFETIMES` is a non-empty `Names` list (`kind 22`) of distinct declared lifetime parameter names (`'a`, excluding `'static` and `'_`). In the shared codec, `Type::TProj` serializes as `proj <selfTy> "<trait>" <traitDef> <nTraitArgs> ... "<assoc>" <nAssocArgs> ...`, and `Size::SAssoc` serializes as `sassoc <selfTy> "<trait>" <traitDef> <nTraitArgs> ... "<assoc>"`.

A builtin-table root is an `Entries` list of `BuiltinEntry BUILTIN SURFACES
SCHEME VALUE`: the builtin, the names a program calls it by (`SurfaceEntry
SPACE NAME`, `SPACE` one of `std`, `pointer`, `ghost`, `proof`, `method`,
`syntax`, `intrinsic`), its signature scheme (`SigFn TYPES TYPE`, with `param` types for its
type parameters; `SigDynamic` when the program's declarations give it, as for a
constructor; `SigValueError MESSAGE` when it cannot be used as a value) and the
value the checker writes for it (its parameter names and, for a primitive
contract, its contract). It is built directly by `lib/elaborate/builtintable.tersus`
(used in-process via `"builtins default"` on elaboration requests); the
parameterized constructors, fields, projections, `is` tests and casts are made
from a program's declarations.

The expression tags also include `MethodCall TARGET METHOD ARGS`, `TupleLit ITEMS`, `TupleIndex TARGET INDEX`, `StringLit VALUE`, `RangeExpr START END`, `IfExpr CONDITION THEN ELSE`, `BlockExpr STATEMENTS RESULT` and `Ascribed EXPRESSION TYPE`. Dot-method calls (`x.m(a, b)`) are represented structurally by `MethodCall` (receiver expression, method name, extra argument expressions list) and lowered to resolved calls during elaboration. Tuple literals (`()`, `(a,)`, `(a, b)`) and positional tuple projections (`t.0`) are represented structurally by `TupleLit` (`AstExpression::TupleLit`), `TupleIndex` (`AstExpression::TupleIndex`), and `ProofTupleIndex TARGET INDEX` (`AstProof::TupleIndex`), with `Type::TTuple` (`tuple N T0 ... TN-1`) in the shared codec. String literals (`"..."`) are represented structurally by `StringLit VALUE` (`AstExpression::StringLit`) and `ProofStringLit VALUE` (`AstProof::StringLit`, where `VALUE` is a `VList` of byte `VInt`s) and elaborated via `@lang("string_literal")` instead of hardcoding `"String"`/`"bytes"` in the parser. Half-open range expressions (`a..b`) are represented structurally by `RangeExpr START END` (`AstExpression::Range`, tag 326) and lowered during elaboration via `@lang("range")` (`std::ops::Range`) into its two-`Int` struct constructor; `for i in a..b` unpacks `AstExpression::Range` in the parser, while chained `a..b..c`, inclusive `a..=b` in expression position, and open-ended `..b` / `a..` are rejected. Proof implications (`A => B`) are represented structurally by `Implies LHS RHS` (`AstProof::Implies`) instead of a synthetic `Forall`, and parser-minted function traits (`Fn`, `FnMut`, `FnOnce`) are written `FnTraitDef KIND NAME PARAMS FNS` (with `KIND` one of `fn`, `fn_mut`, `fn_once`), preserving structured `FnTraitKind` and `LangItem` into `DefEntry` (packed in `DefEntryNode.flags`). Conditional results remain syntax until CFG lowering; a block keeps its statements, lexical bindings and final result. An annotation is checked and erased during elaboration. The compiler's own code is parsed and elaborated by the frontend unit (`F0`) inside the pinned `tersus.ll` seed (`bootstrap/tersus.sha256`), so new syntax forms enter compiler source only after a seed that reads them is pinned. `Let NAME EXPRESSION` is both an explicit local declaration and the binding form used for patterns. The strict single-use and kind checks apply to every new child reference. Per-yield reference provenance is checker metadata, not another wire node; it is consumed during checking and the resulting syntax/type stream remains the lowering boundary.

A contract-carrying function type is written `fnc`, beside the unchanged
`fn` of a plain function type:

```
fnc N <arg type>... <return type> N <quoted parameter name>... <clauses> <clauses>
clauses:  K <clause>...        (K clauses; input clauses, then output clauses)
clause:   M <token>...         (M at least 1)
token:    w <word> | q <quoted name>
```

The parameter-name count must equal the argument count (`""` names an
unnamed parameter), a non-empty parameter name may not repeat, a clause
may not be empty, and a clause token is only `w` or `q`; anything else is
refused by every reader. A clause is a sequence of word and name tokens
that this layer preserves exactly, as the Tersus codec preserves a named
type's argument tokens: it does not interpret them. In Haskell the type is
`TFnContract` with an `FnContract` of `FnClause` token lists in `Types`,
deliberately not `Syntax`'s `ValidationStatement` (`Syntax` imports
`Types`, so the contract side could not hold the syntax type without a
cycle); the Tersus codec mirrors it as `Type::TFnContract` with an
`FnContract` of token lists. No writer emits `fnc` for a plain `TFn`; its
encoding is unchanged.

`closure`, `closuremut`, `closureonce`, and `sendclosureonce` are distinct
boxed-closure type tags. Each must be followed by a `fn` or `fnc` signature.
Argument and result types can contain boxed types in turn, including inside
named type arguments. AST and interface codecs preserve the mode and all nested
contract tokens. Internal instance keys use the full canonical wire spelling,
so contracts that print the same way and ordinary nominal `Closure` types
cannot collide with boxed owners.

For source function types, the parser emits one token list per relational
`affirm` (splitting a conjunction as it does for function declarations). Each
list is one prefix proof term expressed in the existing `w` and `q` tokens:

```
term:  w name q <formal name>
     | w int w <signed decimal>
     | w bool w <true or false>
     | w app w <builtin> w <arity> <term>...
```

The builtins are `Eq`, `NotEq`, `Lt`, `Gt`, `LtEq`, `GtEq`, `Plus`, `Minus`,
`Times` (two arguments), and `Size` (one argument). For example, `affirm x > 0;`
is `7 w app w Gt w 2 w name q "x" w int w 0`. An empty block has zero clauses.
The validator decodes the terms into its existing proof syntax. These are
self-contained: there are no references to the containing AST arena. Lowering
preserves the tokens in MIR3 until validation; the runtime view uses the
plain function signature.

`Type TYPE` and `Size SIZE` use the exact MIR recursive codecs and Tersus
`Type`/`Size` enums, including the MIR `TNamed`'s preserved argument tokens.
A builtin-scheme lang-item or model placeholder (`TNamed` with an empty base
and `defId <= -2`) is written `namedid <defId> <count> <args>...` instead of
`named`, so its identity survives the builtins round trip.
The builtin's `Arg` is structural even when its type contains such a named
type. `DataCodec` shares Haskell quoting, token parsing and type/size output
with `MirData`; the AST reader adds strict numeric, count and UTF-8 checks.
The shared Tersus modules are checked by canonical import identity, exact wire
output, preserved named-type argument tokens, malformed-input refusals and the
existing AST/MIR/native parser parity sweeps.

Unquoted numeric payloads and MIR type/size numbers are signed 64-bit decimal;
counts must be nonnegative and fit the record. Records are bounded by the
MIR reader's 1,000,000-byte limit. The type codec remains recursive within
one record; syntax/proof/list depth does not grow a record or require a
recursive Tersus walk. The checked Haskell writers return `Error` for
out-of-range type/size numbers, unsupported fixed-width types or a type
record exceeding the limit; they never wrap, truncate or emit unreadable
data. Those cases are not supported by the exact MIR representation;
integer **value** literals have no such numeric limit.

## Elaboration requests (historical)

This section describes the retired version-1 elaboration envelope. See
[Versioned ownership transport](#versioned-ownership-transport) for the current protocol.

An elaborator answers a request for one module (`ElaborateRequest`). The request
is the module, whether it predeclares its own types (a package module does),
whether it is a module of the compiler libraries (which see a generic struct's
constructor as the struct it builds), which interface to give back (none for a
single-file program, `module` for every ordinary package module, `lib` for a
compiler-library module's physical constructor view), the interfaces of the modules
it imports in merge order (the first wins a name), the interfaces of the modules
that define the functions with bounds it calls (their defining contexts), the
compiler libraries it may be given, and its statements as read:

```
tersus-elaborate 1
module "PACKAGE" none|"MODULE"
predeclare true|false
library true|false
extract none|module|lib
builtins
data LINES          (the builtin table, `tersus-ast 1 builtins`)
...
interfaces N
data LINES          (N times: a `tersus-ast 1 interface` block of LINES lines)
...
definitions N
definition INTERFACES (N times: one provider's checked context)
data LINES          (INTERFACES ordinary interface blocks; provider interface first)
...
libraries N         (when the module may be given compiler libraries)
library "NAME" K "IMPORT"... (N times, in the libraries' order: what the library imports)
data LINES          (its interface)
...
data LINES          (the program's `tersus-ast 1 parsed` syntax, as read)
```

The `definitions` blocks extend the experimental `tersus-elaborate 1` envelope; they are mandatory, and older envelopes without them are refused rather than accepted with missing context. A call of an imported function with bounds is checked against its signature and bounds alone, which may name types, traits and impls of modules the importer does not import: from these blocks the elaborator takes what they declare under canonical names (types, constructors, traits and impls, `contextFacts`), and none of their functions, so nothing becomes visible by a name the module can write. They reuse ordinary interface records and do not change the AST/interface record schema. The `libraries` section is optional, and a request without it is the envelope as it was.

For a module of a package (in a `package` load, below), the elaborator resolves the module's names before it checks them: it names each file's
declarations canonically (`package$module$file$Local`; the entry module's keep their names), rewrites each file's
references through the spellings its imports give, puts the files' statements in the package's order of the module's
files with types and traits first, then impls, then the rest, and refuses a module that impls a trait for a type when neither is the module's. (`List` and `Box` operations are discovered dynamically via `@model(...)` attributes rather than reserved function names.) With libraries, it selects those the
module's statements as read call for (the rule a program is parsed with; for a module, the
`String`, `HashMap` and `HashSet` the interfaces it imports name count as mentions) and sees their interfaces, closed
over what they import (the list and Box types only when selected) and without what the module declares itself, in
front of the module's `interfaces`; a module that impls Drop without the prelude sees the prelude's Drop trait alone,
and the `definitions` it is given add only canonical names. A replacement `Eq` beside library
impls checked against the library's `Eq` has to be that `Eq` exactly.

Each function with bounds the module itself defines (a bounded function, a
function of a bounded impl, and the check of a bounded trait impl's function
against the trait) is checked once against its bounds alone, after the module's
statements are, and given back with its type parameters (a `BoundedDef`, above);
a call of a function with bounds, the module's or an imported one, is checked
against its signature and bounds alone and names its copy, which the copy step
makes (LANGUAGE.md, Bounded types). Every program's functions with bounds are
checked, the compiler libraries put in front of a single-file program included.

The response is `tersus-elaborated 1` and then `accepted`, `interface none` or
`interface` with a `data` block of the interface, the module's MIR and, when the elaborator selected compiler libraries,
`libraries N "NAME"...`, which the compiler links; or `refused "MESSAGE"` (the module does not check),
`unresolved "MESSAGE"` (its names do not resolve, or the libraries it calls for
cannot be given it; the message is whole),
`unmodelled "WHAT"` (the elaborator
does not handle the program yet, which is no verdict on it),
`interfaceFault "MESSAGE"` (interface metadata the elaborator reads or writes is malformed: an impl header, an
ownership transport or a checked ownership declaration) or `internal "MESSAGE"` (the elaborator's own state is
broken). The status word is the whole classification: `refused`, `unresolved` and `unmodelled` are source refusals
that a negative test can expect, while `interfaceFault` and `internal` are compiler faults that never satisfy one,
whatever their message says (`St.status` 1, 4, 2, 3 and 5).
The MIR is `mir N` and the N lines of the module's lowered unit (`tersus-mir 4`,
MIR.md, "Version 4", its payload block included), or `mir refused "MESSAGE"` when the
lowering refuses the module for its source (`lib/elaborate/lower.tersus` and its siblings: a type error, an integer
literal out of range or a misused intrinsic), or `mir failed "MESSAGE"` when the lowering meets something only a
compiler fault produces (a broken arena or a construct that should not reach it); either is the
compiler's lowering error, in those words. The elaborator lowers each module against
the interfaces the compiler lowers it with: for a module request, the request's
interfaces; for a program, the libraries it selected, in the libraries' order, without
`eq` when the program declares a trait `Eq`; for a package module, the interfaces its
answer names as `lowering`; for a compiler library, the libraries it imports. The compiler
reads the unit (`Lowering.lowerAccepted`) and finishes it (`MirMoves.finishLowered`); the
names a module declares and its `assume`s, which it takes from the unit's `declared`,
`nested` and `assumes` records, are all it needs of the module's statements.

The compiler sends a module request itself only for a program it is given as statements
(`Compile.lowerStatementsWith`); files, packages and the compiler libraries go as load requests (below), whose answers
carry module responses. In production the elaborator is an executable of the elaborator written in Tersus
(`ElaboratorTool`): the seed F0 for the compiler's own code (its tools, the compiler libraries and the List and Box
helper units) and the source elaborator for the programs and modules it is given. A failure of the executable refuses
the module; nothing answers in its place. The differential harness (`test/Differential.hs`) records the requests and
puts them to another elaborator too.

## Loading

The elaborator written in Tersus also loads: it reads a program's or a package's files from a snapshot the compiler
captures, parses them in process with the parser's declarations library (`lib/parser/syntax/`), seeds each file with
the declarations its imports name, reads a module's files again until its declarations settle, walks the import graph
and elaborates what the request asks for (`lib/elaborate/load.tersus`, `units.tersus`, `snapshot.tersus`,
`decls.tersus`). The compiler lists directories and reads files (`Modules.captureFilesystemInput`, which follows the
loader's own reads, reading each file's import prefix with P0 to know which modules to follow); it parses nothing else.
One request is one package or one program, so that a process parses each file
once and elaborates the modules in the order it loaded them:

```
tersus-elaborate 1
load graph|package|program|parse|equality|libraries
noPrelude true|false
reserving true|false
roots N ("NAME" "ROOT")*                (the --package-root map)
std none|"ROOT"                         (the --std-root)
entry none|"PATH" file|source           (source: the program came on standard input)
canonical N ("FROM" "TO")*              (each root as the filesystem canonicalized it)
dirs N
dir "PATH" S "SUB"... F "FILE"...       (N times: what listing the directory gave)
files N
file "PATH" BYTES                       (N times, followed by the file's UTF-8 bytes and a line feed)
sources N
source "NAME" implicit|native BYTES     (the compiler libraries' sources, then their bytes and a line feed)
builtins
data LINES
libraries N ...                         (as in a module request: the compiled libraries, for an elaboration)
```

`graph` answers the module graph the compiler reports and tests (each module's files with their declarations, imports
and parsed syntax, the packages' policies and the files read), or `standalone "PATH"` and the program's syntax for a
program with no package; `package` answers every module of the entry's package and its dependencies, in order, each
with the interfaces it is lowered with (`module P M`, `lowering K ...`, then a module response), and stops at the first
refusal (a program with no package is `notLoaded`); `program` answers one single-file program's response; `parse` and
`equality` answer a program as read: `parsed`, `libraries N "NAME"...` for the libraries it is read with (the type,
clone and equality libraries it calls for, for `equality`), each library's statements as read in the libraries'
order, then the program's; `libraries` answers each compiler library (and List and Box helper) with what it imports,
its statements as read and its response. A load that fails answers `notLoaded "MESSAGE"` in the words the Haskell
loader used (`unparsed "MESSAGE"` when a file does not parse, which the compiler reports at the parse stage, and
`internal "MESSAGE"` when the loader's own state or a parsed arena it reads is broken, which is no verdict on the source), and a program that does not parse `unparsed "MESSAGE"`. The compiler asks through a `Loader`
(`Pipeline.loadFromEntry`, `PackageCompile.compileModulesUsing`, `Compile.lowerSourceUsing`,
`LibPackage.compileLibPackageWith`), F0 for its own code and the source elaborator otherwise.

The compiler libraries' sources are the ordinary std package: a source imports `std::module` or `std::module::file`
with the names it uses, the files of one module are consecutive sources named `module/file`, and the modules are
compiled as the package `std` is, under canonical names (`std$core$types$List`); a program is then given its selected
libraries as imports of the names it spells, which its own declarations and imports still shadow, and the libraries
`types` and `clone` it would select are the module `core`. The request's std root carries a thin `std/package.tersus` (`noPrelude = true; core = core;`), while compiler-known roles are declared directly on stdlib structs and traits with `@lang("...")` attributes. A source in the earlier shape, a module of a synthetic `tersuslib` package
that imported `tersuslib::name` and kept its bare names (which the elaborator read until the std cutover), is refused.

## Load kinds

The elaborator accepts `load graph`, `load package`, `load tests` and `load proof-test:NAME` over the ordinary package snapshot (`Modules.withInstalledStd` mounts the embedded `std` package at `<std>` unless `--std-root`, `--package-root std=...`, a sibling `std/`, or package `std` itself is present). Standalone files and stdin use the same `load package` path as packages, with an empty package name (`""`). When effective `noPrelude` is `false`, `lib/elaborate/load.tersus` inserts a single implicit prelude import from `std::prelude` (whose `lib/std/prelude/prelude.tersus` declares all prelude re-exports via `pub import`) before import discovery and seeding. Optional `libraries` catalog entries carry precompiled `std` interfaces that `load package` reuses only when the snapshot uses the exact built-in installed `std` mount (`<std>`). Legacy `load program`, `load libraries`, `load parse`, `load equality`, and `assembly` recipe sections are removed.

The link selection walks the compiled catalog over the closure of the original
library selection. `types` is eligible only when directly selected. This is not
the lowering interface list: the latter also carries defining contexts and
module dependencies and applies its own Eq filter. A module with effective
`noPrelude` contributes no implicit libraries. The failed-library diagnostic's
separate graph request is unchanged.

`load tests` and `load proof-test:NAME` are package loads with a compiler-generated
entry overlay. Both keep the `protocols 0` line immediately after the load line.
In the entry module the loader retains declarations and only the final generated
entry statement; imported modules still have to contain only declarations.
Unselected test declarations contribute no nodes, including location marks.
Selected bodies become ordinary functions, so there is no test-only AST or
MIR variant. Source files on disk are never rewritten.

The frontend also accepts `tersus-elaborate 2` followed by `discover-tests N`,
then N source bytes and a newline (and `end-request` under worker framing).
Discovery returns `tests 1` and one record per declaration, or a diagnostic.
A record holds kind, 1-based line, byte offsets for the declaration start,
optional parameters (or opening brace), opening brace, closing brace and
semicolon, followed by the quoted name, rejection stage and expectation.
`discover-tests N fixture` tolerates an intentionally malformed fixture payload,
but still returns complete declarations so mixed inputs can be rejected. The
compiler matches offsets to the exact discovered bytes before building. For
`load proof-test:NAME`, the loader checks the generated `NAME` function's parsed
block for a direct assertion and rejects returns belonging to that block.

## Versioned ownership transport

All elaboration requests use `tersus-elaborate 2`, and all AST documents use
`tersus-ast 2` (the legacy version-1 request and AST formats are retired). After
`extract`, a module request requires `protocols N` and ascending
`protocol "ROLE" COUNT "PROVIDER"...` records, followed by the existing
builtin table, interfaces, defining contexts, library catalog, package and
syntax. A load request carries the same `protocols` records after the `load`
line before the snapshot; every unit the load elaborates (the modules of a
package, a program, the compiler libraries) is checked and answered as version
2, so the interfaces the units give one another carry the transport too.
Unknown versions, missing records, repeated keys and incomplete provider/callee
pairs are refused.

Checked ownership facts and interfaces are carried in `tersus-ast 2` via
`OwnershipFacts PROTOCOLS OWNERSHIP` (emitted after the `mir` section as
`ownership`, `data N` and the N lines) and
`OwnershipInterface INTERFACE PROTOCOLS OWNERSHIP`; `INTERFACE` refers to the
existing interface record. The two metadata references point to ascending
`NamesEntry` maps. Ownership entries carry seven names: Copy provider, then
Drop, Clone and Deref provider/callee pairs. Empty pairs mean checked absence;
a half-empty pair is malformed. Legacy DTOs carry `Nothing`, not a checked
empty map. Readers and printers preserve this distinction.
Ownership entries are keyed by declared type names and by instances at their
final types. An unknown lifetime in an instance is written `'_`, as the lowered
MIR writes it, so no key names a unit-local inference variable (`?lN`), whose
number would name a different lifetime in every other unit at link time. A
variant type (`E<'_>::A`) is named the same way in keys and in the lowered MIR:
by its constructor's owner at the owner's final type, with an unknown type
argument as `Int` and an unknown lifetime as `'_`.

The native elaborator produces this metadata only for version-2 requests,
through its existing checked impl and bounded-call machinery. A selected callee
that is a function with bounds is named as the copy a call of it names
(`<Vessel as Clone>::clone[Cell]`), through the same reference as a call, so
the module's MIR names that copy; under version 2 the canonical
templates of a defining context are read too, which only a fact can select (no
source spells their names). The copy step makes a copy only for a call it finds,
so a consumer that calls a selected callee inserts the call before the copy
step. Version-1 checking and output remain unchanged. This prerequisite does not
relocate the standard library or activate the strict schema. The next PR
removes the legacy version and makes complete selected facts mandatory.
Its bootstrap must use the regenerated bootstrap seed (`bootstrap/tersus.sha256`): that seed accepts
version-2 requests and produces real checked facts, including conditional
ineligibility, before compiling the next frontend stage.

## The packages

`lib/data/` is the `data` package: `codec/codec.tersus` (tokens, escaping, decimal
numbers and size/type wire helpers), `ast/ast.tersus` (AST arena schema and
writer) and `reader/reader.tersus` (the reader of every stage of the data). The parser (`lib/parser/`) and the AST reader (`lib/ast_reader/`) are
packages of their own beside it. The parser is compiled from its embedded
snapshot so its Unicode predicates match the serving Haskell compiler.

| Entry | What it does | With no input |
| --- | --- | --- |
| `parser/syntax/` | Native source/file parser grammar imported in-process by the elaborator (`lib/elaborate/`), building exact AST arenas and reading imports plus declaration state alongside the checked-in Unicode classifier (`lib/data/unicode/unicode.tersus`). Compiled into the frontend unit (`f1_`) of the unified `tersus.ll` bootstrap seed (`bootstrap/tersus.sha256`) | |
| `ast_reader/ast_reader.tersus` | Parsed, elaborated, interface and builtin-table data, read into typed syntax arena payloads and written again, including contracts, proofs, builtin arguments and metadata, source marks and ordered occurrence types. Reuses the MIR type/size codec; `mutate` changes `Plus` to `Minus` as a semantic edit demonstration | returns `1` with no input and reports that the input is not AST data |

## The parser written in Tersus

`lib/parser/syntax/syntax.tersus` builds the AST arena from lexer tokens.
Its sibling `lib/parser/syntax/request.tersus` reads parser requests and
serializes declaration seeds and replies. It writes `tersus-ast 2 parsed`,
including every desugaring (a statement `match` becomes an `if` chain of `Is` and
`Project`; an expression `match` keeps scoped bindings and a yielding `IfExpr`
chain, and `if let` uses the same projections in its success branch; a `for`
becomes a `while`, struct literals become `Ctor`
applications, a standard `Eq` or `Clone` impl is written out, and so on).
Generated Eq/Clone text consumes owned field and variant accumulators; the
shared `catStrings` helper still borrows both arguments.
The arena is built in parse order and renumbered at the end into the emission
order above; nodes a failed speculation built are unreachable and dropped.

The parser's grammar is a library module, `lib/parser/syntax/syntax.tersus`:
the elaborator (`lib/elaborate/`) imports it and parses in-process inside the
`__tersus_fe` worker mode of the unified freestanding `tersus` binary. There is
no separate parser or frontend seed — compiler, frontend (with parser), and
emitter are combined into the single `tersus.ll` seed pinned by
`bootstrap/tersus.sha256` (`TERSUS_SEED_FILE` or local `bootstrap/tersus.ll`),
alongside `runtime.ll` (`bootstrap/runtime.sha256`, `TERSUS_RUNTIME_SEED_FILE`).
The parser package uses the checked-in `lib/data/unicode/unicode.tersus`
classifier (Unicode 15.0). Cold-building `./tersus` via `bootstrap/build.sh`
requires only `clang` and those two verified seeds; there is no Haskell or
interpreted parser fallback.

Runtime entry points preflight verified seeds before forcing immutable library
or tool compilation values. Transient IO failures are not cached as tools;
a missing native executable is rebuilt through the existing cache lock.
The pure cached library/program values are read after successful IO bootstrap,
not used as a mutable-configuration or retry interface.

The frontend's one-shot `__tersus_fe parse` entry reads one raw-AST request
through `lib/parser/syntax/request.tersus`; package loads use the grammar
in-process instead:

```
tersus-parse 1
<locating> <nsegments>
<byte count>
<that many raw bytes>
... (per segment)
```

A successful reply is the parsed AST:

```
tersus-ast 2 parsed
... AST records ...
root <id>
```

Callers can decode it with `parseAstLines` or `parseAstStr` in
`lib/data/reader/reader.tersus`. The reader checks the stage and single-use tree
and rejects trailing records. On success, stdout ends at the AST root with no
extra `0`.
A syntax refusal returns `1` and writes its `line L:C:` diagnostic to stderr.
The runtime prints `1\n`; its process exit may still be successful. A nonzero
process exit is always a tool failure, even when stdout resembles an AST.

`Pipeline.validatedSource` and `compileSource` send the source as a `program` load:
the elaborator probes it for the libraries it calls for, parses it with their
declarations and elaborates it in one process. Standalone compilation still
rejects unlinked imports. `ParsedFile` holds only the file, import and
declaration records; `AstData` depends on `Syntax`, not the checker.

Immutable input is indexed once; consumed state uses lightweight checkpoints
and append-only arena rollback. Flat arena-list emission is iterative.
`lib/data/unicode/unicode.tersus` is checked in: balanced comparisons over the
Unicode 15.0 general categories (letter is L*, upper is Lu or Lt), split into
functions of at most 32 intervals so that each validates.
`dev/parser-unicode/generate.py` writes it and refuses to run on a
Python whose `unicodedata` is not Unicode 15.0, so a regeneration cannot change
the tables unnoticed; moving to another Unicode version is a change of that
script. P1, the elaborator's in-process parser and the frontend fingerprint all
include the file, so a classifier change needs a re-pinned `tersus.ll` seed (`bootstrap/tersus.sha256`). P0 retains
the classifier recorded in its authenticated LLVM asset (made with GHC 8.10's
tables). The ASCII identifiers of the bootstrap corpus let P0 read the sources
without requiring the two Unicode versions to agree. New bootstrap
identifiers must be accepted by P0 before they can be used. No names or source
bytes are normalized.

`testParser` enforces exact AST parity for every source under `examples/` and
`lib/`, including rejected sources, plus generated/desugaring and large-arena
cases. Only three explicit parser smoke programs run interpreted. Tool failures
fail the gate. `testModules` checks imports, final declaration state and real
module compilation; Pipeline substitution and failed-bootstrap tests cover the
production frontend boundary.

## Tests

`testAstData` checks constructor fixtures, all registry builtins and metadata,
ordered elaborated types, UTF-8/chunking, deep expression syntax, malformed
records and every source in `examples/`, `examples/rejected/` and `lib/`, plus
generated sources. Rejected programs still have syntax and are round-tripped;
elaboration is round-tripped wherever it succeeds, without validation. The
one fixture rejected by the parser itself, `rejected/for_assigns_counter.tersus`,
is counted separately with its exact expected parser error; it has no AST.
Unexpected parser failures fail the corpus test.

It also round-trips every module interface of the compiler's tools and
libraries, checks that `lib/data/builtins.ast` is the registry's table and
refuses interfaces with entries out of order or of the wrong kind;
`testAstReader` round-trips those interfaces and the table natively and refuses
the malformed interfaces. `testDifferential` records every request the compiler
makes over the corpus (single files, the tool packages, `examples/modules` and
the compiler libraries as loads, and the programs of `testTypeCheck` as module
requests) and requires the compiler's frontend to agree with itself on each: a
module request and its response take a second trip through the text protocol,
so one that loses something fails; a load is asked again as it was (the host has
no reader of load requests, so a load request that loses something is not caught
here), and load requests with a section malformed must go unanswered. It
also checks that a candidate with a wrong type, other words or nothing modelled
is not counted as agreeing, and that the lowering takes exactly the elaborated
expression types, in their order.

`testParser` compares P0 and P1 over the same corpus and generated snippets. A
file alone is parsed by both with the declarations of every compiler library; a
package file with the declarations accumulated where its package's load reads
it (the libraries', then those of the modules before its own, then its own
module's, round after round), and P0 has to read every package file.
The language tests keep their independent literal ASTs, verdicts and rejected
fixtures, parsed through native test fragment wrappers. `TestParserUnicode`
checks the classifiers at every boundary of the checked-in intervals and parses
identifiers of letters new in Unicode 13 to 15 through the production frontend
and P1.
`testParserBootstrap` compares P0/P1 ASTs and all final declarations for every
file of the current parser package, read with its accumulated declarations, then requires identical checked/lowered
MIR and regenerated IR and compares P1 and P2 the same way. It does not require historical
P0 seed IR to equal current IR. Within one fixpoint, successful P0 replies are
reused only for byte-identical complete file requests. The loaded package is
lowered once; the result must equal P1's actual prepared emitter input. Independent E1 emission must equal the LLVM saved by
P1's successful build before P2 is built and checked. P1 and P2 parsing and all
comparisons still execute.

P1's executable and `.ll` sidecar share its compiled-input identity and
publication lock. The sidecar is atomically replaced after clang succeeds and
before the executable is published. A missing executable or sidecar rebuilds
both from the prepared input, rather than treating regenerated IR as the
previous build's output.

## Refreshing the bootstrap seed

The parser's grammar (`lib/parser/syntax/`) is compiled inside the frontend unit
of the unified `tersus.ll` bootstrap seed (`bootstrap/tersus.sha256`). Regenerate
and verify fixpoints (`T1 == T2`, `R1 == R2`) from `tersus/` with:

```sh
./tersus bootstrap --parallel --check-fixpoints --emit-seed /tmp/tersus.ll
sha256sum /tmp/tersus.ll
```

Publish the verified bytes as `tersus.ll` under release
`bootstrap-<first 12 digest characters>` and update `bootstrap/tersus.sha256`
with the SHA-256 digest. `TERSUS_SEED_FILE` or the ignored `bootstrap/tersus.ll`
supplies local bytes instead (verified against the same pin). CI verifies cold
reproducibility (`C1 + F1 + E1 == T0` and `R1 == R0`) before merge.


`testAstReader` checks small interpreted round trips and the `Plus` to `Minus`
mutation (`7 + 2` becomes `7 - 2`, evaluated as `5` by Haskell), then native
round trips over that whole corpus, the reader's own source, constructor
fixtures and large/deep fixtures. Native refusal checks share the Haskell
malformed-input corpus. `testHostValidation` (on a CI runner of its own) checks the
new example with no input, which validates the reader.

The native tests use the host-tool bootstrap route already used by
`MirHousekeeping`: the reader is one of the compiler's own programs, built
through `programFromFiles` as the host builds it (linked, its ghosts erased,
not validated: `MirHousekeeping.toolProgram`; `testHostValidation` validates
it), and `Pipeline.nativeProgram` supplies the canonical container library
erased by `MirHousekeeping`. The owned MIR is compiled by the pinned
`Seed.cachedSeed` executable. The cache key is the actual owned MIR and seed
hash. Every erasure and code-generation result on this route must succeed;
failures still fail the test. The reader itself also passes the production
`check` command.

```
stack test --test-arguments='-j 2 testAstData testAstReader'
```
