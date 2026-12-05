module TestTraits (testTraits) where

import MirEval (fromMirValue, runProgram)
import MirHousekeeping (eraseGhosts, verifyProgram)
import qualified Modules
import qualified PackageCompile
import Compile (lowerSource)
import ElaboratorTool (noVerdict)
import Data.List (isInfixOf, isPrefixOf)
import qualified Data.Map.Strict as Map
import qualified Mir as M
import Pipeline (compileModulesValidated, runStatements, validateStatements)
import Types
import Syntax
import Solver
import TestHarness
import Utils

-- Traits and impls: the functions of a type, how they are called, and what an impl has to meet
testTraits :: Test
testTraits =
    let types =
            unlines
                [ "enum Shape { Circle { radius: Int }, Rect { width: Int, height: Int }, Empty };"
                , "struct Counter { value: Int };"
                , "impl Clone for Shape { }; impl Copy for Shape { };"
                , "impl Clone for Counter { }; impl Copy for Counter { };"
                ]
        noPreludePackageSnap body =
            Modules.Snapshot (Modules.resolverFromFiles [("app/package.tersus", "noPrelude = true;\n"), ("app/own/own.tersus", "trait Clone { fn clone(self: &Self) -> Self; };\n"), ("app/main.tersus", "import app::own { Clone };\n" ++ body)]) "app/main.tersus" False
        noPreludePackageRuns body expected =
            case PackageCompile.compileModulesLinked (noPreludePackageSnap body) `bindResult` \p -> verifyProgram p `bindResult` \_ -> eraseGhosts p `bindResult` runProgram of
                Ok result -> testAssertEq (fmap fromMirValue result) (Just expected)
                Error e -> Just ("Evaluation failed with error: " ++ e)
        noPreludePackageRejected body expected =
            testAssertErrorContains expected (compileModulesValidated (noPreludePackageSnap body))
        runs body expected = parseEvalProgramHelper (types ++ body) (Just (VInt expected))
        later = "c = Counter { value: 1 }; x = c.later(); impl Counter { fn later(self: Self) -> Int { return 1; }; }; return x;"
        valid body = parseValidProgramHelper (types ++ body)
        rejected body expected = parseValidateFailProgramHelper (types ++ body) expected
        parseFails source = case parseValidProgramHelper source of
            Just err | "Parse error" `isInfixOf` err || "parse error" `isInfixOf` err -> Nothing
            _ -> Just ("Expected a parse error for: " ++ source)
        conflict =
            unlines
                [ "trait Name { fn label(self: Self) -> Int; fn make() -> Self; };"
                , "trait Code { fn label(self: Self) -> Int; fn make() -> Self; };"
                , "impl Name for Counter { fn label(self: Self) -> Int { return 1; }; fn make() -> Self { return Self { value: 10 }; }; };"
                , "impl Code for Counter { fn label(self: Self) -> Int { return 2; }; fn make() -> Self { return Self { value: 20 }; }; };"
                , "impl Counter { fn label(self: Self) -> Int { return 3; }; };"
                ]
        -- (the prelude is put in front of a program by the pipeline, so these programs are read as the command line reads them)
        runsLib source expected = case runSourceUnvalidated source of
            Ok result -> testAssertEq (fmap fromMirValue result) (Just (VInt expected))
            Error e -> Just ("Evaluation failed with error: " ++ e)
        validLib source = case validateSource source of
            Ok _ -> Nothing
            Error e -> Just ("Validation failed with error: " ++ e)
        measure =
            unlines
                [ "trait Measure { fn sides(self: Self) -> Int [{ }] [{ affirm return >= 0; }]; };"
                , "impl Measure for Shape {"
                , "    fn sides(self: Self) -> Int [{ }] [{ affirm return >= 0; }] {"
                , "        return match self { Self::Circle { radius: r } => 1, Self::Rect { width: w, height: h } => 4, Self::Empty => 0 };"
                , "    };"
                , "};"
                ]
        traitCheckerCases =
            [ ("lacks a function", "trait Step { fn a() -> Int; fn b() -> Int; }; impl Step for Counter { fn a() -> Int { return 1; }; };", "impl Step for Counter lacks the function b")
            , ("has an extra function", "trait Step { fn a() -> Int; }; impl Step for Counter { fn a() -> Int { return 1; }; fn b() -> Int { return 2; }; };", "has a function b, which Step does not declare")
            , ("wrong parameter type", "trait Step { fn a(self: Self) -> Int; }; impl Step for Counter { fn a(self: Shape) -> Int { return 1; }; };", "a is fn(Shape) -> Int, but Step declares fn(Counter) -> Int")
            , ("wrong result type", "trait Step { fn a() -> Self; }; impl Step for Counter { fn a() -> Int { return 1; }; };", "a is fn() -> Int, but Step declares fn() -> Counter")
            , ("unknown trait", "impl Missing for Counter { };", "unknown trait Missing")
            , ("implemented twice", "trait Step { }; impl Step for Counter { }; impl Step for Counter { };", "Counter already implements Step")
            , ("two functions of one name", "impl Counter { fn a() -> Int { return 1; }; }; impl Counter { fn a() -> Int { return 2; }; };", "does not model yet: two functions with one name")
            , ("a type does not implement the trait", (measure ++ "return Measure::sides(Counter { value: 1 });"), "Counter does not implement Measure")
            , ("no function of the type", "x = Counter { value: 1 }.nothing();", "Counter::nothing is not defined before this call")
            , ("wrong argument", "impl Counter { fn plus(self: Self, by: Int) -> Int { return by; }; }; x = Counter { value: 1 }.plus(true);", "argument 2 of <Counter>::plus: expected Int, got Bool")
            , ("wrong number of arguments", "impl Counter { fn plus(self: Self, by: Int) -> Int { return by; }; }; x = Counter { value: 1 }.plus();", "<Counter>::plus takes 2 arguments, got 1")
            , ("a method of an integer", "x = 5; y = x.double();", "Int::double is not defined before this call")
            , ("a trait function with no Self parameter, through the trait", "trait Make { fn make() -> Self; }; impl Make for Counter { fn make() -> Self { return Self { value: 0 }; }; }; c = Make::make();", "has no Self parameter to tell the type by")
            , ("a function the trait lacks", "trait Make { }; x = Make::nothing(Counter { value: 1 });", "trait Make has no function nothing")
            , ("a trait cannot read a field of Self", "trait Step { fn a(self: Self) -> Int [{ affirm self.value > 0; }]; };", "a trait does not know the fields of Self")
            , ("writes names only update parameters", "trait Step { fn a(self: &Self) -> Int writes(self); };", "does not name an update parameter")
            , ("from names a reference parameter", "trait Step { fn a(self: &Self, n: Int) -> &Int from n; };", "n, which is not a reference parameter")
            , ("reference result needs a source when two parameters are lent", "trait Step { fn a(self: &Self, n: &Int) -> &Int; };", "more than one reference parameter")
            , ("implementation may not widen writes", "trait Step { fn a(self: &mut Self, n: &mut Int) -> Int writes(self); }; impl Step for Counter { fn a(counter: &mut Self, n: &mut Int) -> Int { return 0; }; };", "does not meet the trait's writes clause")
            , ("a generic call cannot write outside an implementation's declared targets", "fn touch<T>(p: &mut T, v: T) -> Int { *p = v; return 0; }; trait Step { fn a(self: &mut Self, n: &mut Int) -> Int writes(self); }; impl Step for Counter { fn a(counter: &mut Self, n: &mut Int) -> Int writes(counter) { return touch(&mut *n, 1); }; };", "this call may change n")
            , ("implementation may not widen from", "trait Step { fn a(self: &Self, n: &Int) -> &Int from n; }; impl Step for Counter { fn a(counter: &Self, n: &Int) -> &Int from counter { return &counter.value; }; };", "does not meet the trait's from clause")
            , ("a type error in a trait is found at the trait", "trait Step { fn a(n: Int) -> Int [{ affirm n < true; }]; };", "expected Int, got Bool")
            , ("a trait named like a type", "struct Same { a: Int }; trait Same { };", "Same is already defined")
            , ("a trait is defined once", "trait T { }; trait T { };", "T is already defined")
            , ("a trait inside a function", "fn f() -> Int { trait T { }; return 1; }; x = f();", "a trait can only be defined at the top")
            , ("an impl inside a function", "fn f() -> Int { impl Counter { }; return 1; }; x = f();", "an impl can only be written at the top")
            ]
        traitParseCases =
            [ ("an impl needs a declared type", "impl Nothing { };")
            , ("a variant cannot also be a function", "enum E { A, B }; impl E { fn A() -> Int { return 1; }; };")
            , ("Self is not a type name", "struct Self { a: Int };")
            , ("Self is not an enum name", "enum Self { A };")
            , ("Self is not a trait name", "trait Self { };")
            , ("a trait function has no body", "trait T { fn a() -> Int { return 1; }; };")
            , ("a trait repeats a function", "trait T { fn a() -> Int; fn a() -> Int; };")
            , ("an impl is ended with a semicolon", "struct S { a: Int }; impl S { } x = 1;")
            ]
        showSize = "trait Show { fn show(self: &Self) -> Int [{ }] [{ affirm return >= 0; }]; }; trait Size { fn measure(self: &Self) -> Int [{ }] [{ affirm return >= 0; }]; }; struct Cell { v: Int }; impl Show for Cell { fn show(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 1; }; }; impl Size for Cell { fn measure(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 2; }; }; "
        bounded body expected = parseEvalProgramHelper (showSize ++ body) (Just (VInt expected))
        -- (refused in the program's words: an internal compiler error of a copy is not the refusal asked for)
        boundedRejected body expected = case validateSource (showSize ++ body) of
            Error e | "internal compiler error" `isInfixOf` e -> Just ("an internal compiler error instead of a refusal: " ++ e)
            _ -> parseValidateFailProgramHelper (showSize ++ body) expected
        -- (the checker's own refusal: an elaborator that failed as a tool, or an internal error, is not it)
        checkerRefuses source expected = case runSourceUnvalidated source of
            Ok value -> Just ("accepted, giving " ++ show (fmap fromMirValue value))
            Error e
                | noVerdict e || "internal compiler error" `isInfixOf` e -> Just ("no refusal by the checker: " ++ e)
                | expected `isInfixOf` e -> Nothing
                | otherwise -> Just ("expected " ++ show expected ++ ", got: " ++ e)
        compiledRejected source expected = case lowerSource True source of
            Ok _ -> Just ("accepted: " ++ source)
            Error e -> if take (length expected) e == expected then Nothing else Just ("expected an error starting " ++ show expected ++ ", got: " ++ e)
        rejectedBoth body firstExpected secondExpected = case (rejected body firstExpected, rejected body secondExpected) of
            (Nothing, Nothing) -> Nothing
            (Just err, _) -> Just err
            (_, Just err) -> Just err
     in TestList
            "testTraits"
            [ TestList
                "calls"
                [ -- A function of a type, called by the type's name; Self is the type in the impl
                  testCase "associated function" (runs "impl Counter { fn new(v: Int) -> Self { return Self { value: v }; }; }; return Counter::new(4).value;" 4)
                , testCase "Self in a signature and a body" (runs "impl Shape { fn unit() -> Self { return Self::Rect { width: 1, height: 1 }; }; }; s = Shape::unit(); return (s as Shape::Rect).width;" 1)
                , -- The same function called on a value
                  testCase "method call" (runs (measure ++ "return Shape::Empty.sides() + Shape::Rect { width: 1, height: 2 }.sides();") 4)
                , testCase "method call with arguments" (runs "impl Counter { fn plus(self: Self, by: Int) -> Self { return Self { value: self.value + by }; }; }; c = Counter { value: 1 }; return c.plus(2).plus(3).value;" 6)
                , testCase "the receiver is an expression" (runs "impl Counter { fn plus(self: Self, by: Int) -> Self { return Self { value: self.value + by }; }; }; c = Counter { value: 1 }; return (Counter { value: 2 }).plus(c.value + 1).value;" 4)
                , testCase "method on a value cast to a variant" (runs (measure ++ "s = Shape::Circle { radius: 2 }; return (s as Shape::Circle).sides();") 1)
                , testCase "called by the type's name" (runs (measure ++ "return Shape::sides(Shape::Empty) + Shape::sides(Shape::Circle { radius: 1 });") 1)
                , -- Through the trait, the argument that is Self decides
                  testCase "through the trait" (runs (measure ++ "return Measure::sides(Shape::Rect { width: 1, height: 1 });") 4)
                , testCase "through the trait, Self not first" (runs "trait Add { fn add(by: Int, to: Self) -> Self; }; impl Add for Counter { fn add(by: Int, to: Self) -> Self { return Self { value: to.value + by }; }; }; return Add::add(3, Counter { value: 4 }).value;" 7)
                , testCase "calls nest" (runs (measure ++ "return Measure::sides(Shape::Empty) + Shape::Rect { width: 1, height: 1 }.sides() + Shape::sides(Shape::Circle { radius: 1 });") 5)
                , testCase "a function calls another of the same impl" (runs "impl Counter { fn one() -> Self { return Self { value: 1 }; }; fn two() -> Self { return Self { value: Counter::one().value + 1 }; }; }; return Counter::two().value;" 2)
                , testCase "a recursive function of an impl" (runs "impl Counter { fn count(self: Self) -> Int [{ affirm self.value >= 0; }] shrinks self.value { if self.value = 0 { return 0; } else { return 1 + Counter { value: self.value - 1 }.count(); }; }; }; return Counter { value: 3 }.count();" 3)
                , testCase "a method in a condition and a loop bound" (runs "impl Counter { fn limit(self: Self) -> Int { return self.value; }; }; c = Counter { value: 3 }; n = 0; if c.limit() > 2 { n = n + 1; }; return n;" 1)
                , testCase "a type may implement several traits" (runs (measure ++ "trait Name { fn id(self: Self) -> Int; }; impl Name for Shape { fn id(self: Self) -> Int { return 7; }; }; s = Shape::Empty; return s.sides() + Name::id(s);") 7)
                , testCase "a function of a trait impl calls an earlier one through the trait" (runs "trait T { fn first(self: Self) -> Int; fn second(self: Self) -> Int; }; impl T for Counter { fn first(self: Self) -> Int { return 4; }; fn second(self: Self) -> Int { return T::first(self) + 1; }; }; return T::second(Counter { value: 0 });" 5)
                , testCase "a trait with no functions" (valid "trait Marker { }; impl Marker for Counter { }; x = 1;")
                ]
            , TestList
                "validation"
                [ -- The contracts of a call are the impl's
                  testCase "contract of the impl at a call" (valid (measure ++ "n = Shape::Empty.sides(); affirm n >= 0;"))
                , testCase "an input contract is demanded at a method call" (rejected "impl Counter { fn from(v: Int) -> Self [{ affirm v >= 0; }] { return Self { value: v }; }; }; c = Counter::from(0 - 1);" "Could not prove: v >= 0")
                , -- An impl may ask for less than the trait and promise more
                  testCase "weaker input, stronger output" (valid "trait Step { fn advance(self: Self, by: Int) -> Self [{ affirm by > 0; }]; }; impl Step for Counter { fn advance(self: Self, by: Int) -> Self [{ affirm by >= 0; }] [{ affirm return.value = self.value + by; }] { return Self { value: self.value + by }; }; };")
                , testCase "the output contract of the impl is known to the caller" (valid "trait Step { fn advance(self: Self, by: Int) -> Self [{ affirm by > 0; }]; }; impl Step for Counter { fn advance(self: Self, by: Int) -> Self [{ affirm by >= 0; }] [{ affirm return.value = self.value + by; }] { return Self { value: self.value + by }; }; }; c = Counter { value: 1 }.advance(2); affirm c.value = 3;")
                , testCase "stronger input" (rejectedBoth "trait Step { fn advance(self: Self, by: Int) -> Self [{ affirm by > 0; }]; }; impl Step for Counter { fn advance(self: Self, by: Int) -> Self [{ affirm by > 5; }] { return Self { value: self.value + by }; }; };" "impl Step for Counter: advance does not meet what Step declares" "could not prove by > 5")
                , testCase "an impl needs the output contract itself, not what its body happens to show" (rejected "trait Measure { fn measure(self: Self) -> Int [{ }] [{ affirm return >= 0; }]; }; impl Measure for Counter { fn measure(self: Self) -> Int { return 4; }; };" "impl Measure for Counter: measure does not meet what Measure declares: could not prove return >= 0")
                , testCase "weaker output" (rejected "trait Measure { fn measure(self: Self) -> Int [{ }] [{ affirm return >= 0; }]; }; impl Measure for Counter { fn measure(self: Self) -> Int { return self.value * self.value; }; };" "impl Measure for Counter: measure does not meet what Measure declares: could not prove return >= 0")
                , -- (an impl declared ~ meets the trait as far as partial correctness goes, and a caller sees the ~ of the function it calls)
                  testCase "an impl that may diverge" (valid "trait Run { fn run(n: Int) -> Int; }; impl Run for Counter { fn run(n: Int) -> Int ~ { return n; }; }; x = Counter::run(1);")
                , testCase "trait postconditions can use the old value of an update parameter" (valid "trait Step { fn advance(self: &Self, n: &mut Int) -> Int writes(n) [{ affirm *n < 10; }] [{ affirm *n = old(*n) + 1; }]; }; impl Step for Counter { fn advance(counter: &Self, target: &mut Int) -> Int writes(target) [{ affirm *target < 10; }] [{ affirm *target = old(*target) + 1; }] { *target = *target + 1; return 0; }; }; c = Counter { value: 0 }; n = 4; c.advance(&mut n); affirm n = 5;")
                , testCase "a generic caller can prove the postcondition of a mutable trait bound" (valid "trait Counted { fn countItems(self: &Self) -> Int; fn advance(self: &mut Self) -> Int writes(self) [{ }] [{ affirm countItems(*self) = old(countItems(*self)); }]; }; fn keep<T: Counted>(item: &mut T) -> Int writes(item) [{ }] [{ affirm Counted::countItems(*item) = old(Counted::countItems(*item)); }] { return Counted::advance(&mut *item); };")
                , testCase "trait implementation can restrict writes to a field of a renamed parameter" (valid "trait Step { fn advance(self: &Self, target: &mut Counter, untouched: &mut Int) -> Int writes(target.value); }; impl Step for Counter { fn advance(counter: &Self, dest: &mut Counter, other: &mut Int) -> Int writes(dest.value) { (*dest).value = 5; return 0; }; };")
                , testCase "a trait reference can come from one of two lent parameters through a bound" (runs "trait Select { fn select(self: &Self, fallback: &Int) -> &Int from fallback; }; impl Select for Counter { fn select(counter: &Self, value: &Int) -> &Int from value { return &*value; }; }; fn run<T: Select>(c: &T, n: &Int) -> &Int from n { return c.select(n); }; c = Counter { value: 3 }; n = 7; r = run(&c, &n); return *r;" 7)
                , testCase "a function that calls it has to say so" (rejected "trait Run { fn run(n: Int) -> Int; }; impl Run for Counter { fn run(n: Int) -> Int ~ { return n; }; }; fn go() -> Int { return Counter::run(1); };" "Not guaranteed to terminate")
                ]
            , TestList
                "conflicts"
                [ -- Two impls that define the same name do not clash until a call says only the type's name
                  testCase "the trait picks the function" (runs (conflict ++ "c = Counter { value: 0 }; return Name::label(c) * 100 + Code::label(c) * 10;") 120)
                , testCase "a path names the impl in full" (runs (conflict ++ "c = Counter { value: 0 }; return <Counter as Name>::label(c) + <Counter as Code>::label(c) * 10 + <Counter>::label(c) * 100;") 321)
                , testCase "a function with no Self argument is named in full" (runs (conflict ++ "return <Counter as Name>::make().value + <Counter as Code>::make().value;") 30)
                , -- (a module is elaborated with its impls declared before its statements are checked)
                  TestCase "a function of the type written after its call is the type's" $ do
                    program <- programFromFiles "app/main.tersus" [("app/package.tersus", ""), ("app/main.tersus", types ++ later)]
                    pure $ case program `bindResult` runProgram of
                        Error e -> Just e
                        Ok value -> testAssertEq (fmap fromMirValue value) (Just (VInt 1))
                , -- (a program's statements are checked in the order it has them)
                  testCase "a function of the type written after its call in a program is not yet the type's" (rejected later "Counter::later is not defined before this call")
                , testCase "a method call is ambiguous" (rejected (conflict ++ "c = Counter { value: 0 }; x = c.label();") "Counter::label is ambiguous")
                , testCase "a call by the type is ambiguous, and the type's own function is a path too" (rejectedBoth (conflict ++ "x = Counter::label(Counter { value: 0 });") "Counter::label is ambiguous" "<Counter>::label(...)")
                , testCase "the error lists the paths" (rejected (conflict ++ "x = Counter::make();") "<Counter as Name>::make(...) or <Counter as Code>::make(...)")
                , testCase "a trait impl alone is reached by the type's name" (runs "trait Name { fn label(self: Self) -> Int; }; impl Name for Counter { fn label(self: Self) -> Int { return 4; }; }; return Counter { value: 0 }.label() + Counter::label(Counter { value: 0 });" 8)
                , testCase "a function of the type's own impl is not ambiguous without a clash" (runs "impl Counter { fn label(self: Self) -> Int { return 5; }; }; return Counter { value: 0 }.label();" 5)
                , testCase "Self::f is ambiguous in an impl too" (rejected (conflict ++ "impl Counter { fn twice(self: Self) -> Int { return Self::label(self); }; };") "Counter::label is ambiguous")
                , testCase "a full path to a function that is not there" (rejected "x = <Counter as Nothing>::f(1);" "<Counter as Nothing>::f is not defined before this call")
                , testCase "a full path inside the impl's own function" (runs "impl Counter { fn count(self: Self) -> Int [{ affirm self.value >= 0; }] shrinks self.value { if self.value = 0 { return 0; } else { return 1 + <Counter>::count(Self { value: self.value - 1 }); }; }; }; return Counter::count(Counter { value: 3 });" 3)
                , testCase "the impls of a type are checked against their traits as before" (rejected (conflict ++ "impl Name for Counter { };") "Counter already implements Name")
                ]
            , TestList
                "type errors"
                [ TestList "checker diagnostics" [ testCase name (rejected source expected) | (name, source, expected) <- traitCheckerCases ]
                ]
            , TestList
                "parsing"
                [ TestList "parse shape" [ testCase name (parseFails source) | (name, source) <- traitParseCases ]
                , testCase "ordinary names that begin like keywords" (runs "implement = 1; traits = 2; return implement + traits;" 3)
                ]
            , TestList
                "hashing and bounded impls"
                [ testCase "the hash of an Int" (runsLib "return Hash::hash(42);" 428378371)
                , testCase "the hash of a Bool" (runsLib "return Hash::hash(true) * 10 + Hash::hash(false);" 13547)
                , testCase "the hash of a Byte" (runsLib "return Hash::hash(toByte(65));" 301999383)
                , testCase "fixed-width word types implement Hash" (runsLib "a = I8::from(0 - 5); b = I16::from(1000); c = I32::from(0 - 70000); d = U16::from(50000); e = U32::from(3000000000); if Hash::hash(a) >= 0 && Hash::hash(b) >= 0 && Hash::hash(c) >= 0 && Hash::hash(d) >= 0 && Hash::hash(e) >= 0 { return 1; }; return 0;" 1)
                , testCase "equal strings hash equal" (runsLib "s = \"hello\"; return Hash::hash(s) - Hash::hash(\"hello\");" 0)
                , testCase "different strings hash different" (runsLib "if Hash::hash(\"hello\") = Hash::hash(\"world\") { return 1; }; return 0;" 0)
                , testCase "hashCombine is in range" (validLib "fn f(h: Int, x: Int) -> Int [{ affirm h >= 0; affirm h < 2147483647; }] [{ affirm return >= 0; affirm return < 2147483647; }] { return hashCombine(h, x); }; return f(3, 4);")
                , testCase "an impl for Int" (parseEvalProgramHelper "trait H { fn hash(self: &Self) -> Int [{ }] [{ affirm return >= 0; }]; }; impl H for Int { fn hash(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return self % 10; }; }; return H::hash(42);" (Just (VInt 2)))
                , testCase "a method of an Int from an impl" (parseEvalProgramHelper "impl Int { fn double(self: &Self) -> Int [{ }] [{ }] { return self * 2; }; }; return (5).double();" (Just (VInt 10)))
                , testCase "a bounded impl calls a trait on its type" (runsLib "struct M<K, V> { x: K, y: V }; impl<K: Hash, V> M<K, V> { fn h(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return Hash::hash(self.x); }; }; return M<Int, Int> { x: 42, y: 1 }.h();" 428378371)
                , testCase "a bounded impl method calls another" (runsLib "struct M<K, V> { x: K, y: V }; impl<K: Hash, V> M<K, V> { fn h(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return Hash::hash(self.x); }; fn h2(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return self.h() + 1; }; }; return M<Int, Int> { x: 42, y: 1 }.h2();" 428378372)
                , testCase "the bound is checked at the call" (parseValidateFailProgramHelper "trait H { fn hash(self: &Self) -> Int [{ }] [{ affirm return >= 0; }]; }; struct M<K, V> { x: K, y: V }; impl<K: H, V> M<K, V> { fn h(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return H::hash(self.x); }; }; return M<Int, Int> { x: 42, y: 1 }.h();" "needs K to implement H")
                , testCase "a bounded trait impl is made for each type" (parseEvalProgramHelper "trait Same { fn same(self: &Self, other: &Self) -> Int [{ }] [{ affirm return >= 0; }]; }; struct Cell { v: Int }; struct Pair<T> { a: T, b: T }; impl Same for Cell { fn same(self: &Self, other: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 1; }; }; impl<T: Same> Same for Pair<T> { fn same(self: &Self, other: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return Same::same(self.a, other.a) + Same::same(self.b, other.b); }; }; p = Pair<Cell> { a: Cell { v: 1 }, b: Cell { v: 2 } }; return Same::same(p, p) + p.same(p);" (Just (VInt 4)))
                , testCase "a bounded trait impl calls itself for a part of its type" (parseEvalProgramHelper "trait Same { fn same(self: &Self, other: &Self) -> Int [{ }] [{ affirm return >= 0; }]; }; struct Cell { v: Int }; struct Pair<T> { a: T, b: T }; impl Same for Cell { fn same(self: &Self, other: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 1; }; }; impl<T: Same> Same for Pair<T> { fn same(self: &Self, other: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return Same::same(self.a, other.a) + Same::same(self.b, other.b); }; }; r = Pair<Pair<Cell>> { a: Pair<Cell> { a: Cell { v: 1 }, b: Cell { v: 2 } }, b: Pair<Cell> { a: Cell { v: 1 }, b: Cell { v: 2 } } }; return r.same(r);" (Just (VInt 4)))
                , testCase "a type meets the trait only when it meets the bounds" (parseValidateFailProgramHelper "trait Same { fn same(self: &Self, other: &Self) -> Int [{ }] [{ affirm return >= 0; }]; }; struct Cell { v: Int }; struct Pair<T> { a: T, b: T }; impl<T: Same> Same for Pair<T> { fn same(self: &Self, other: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return Same::same(self.a, other.a) + Same::same(self.b, other.b); }; }; p = Pair<Cell> { a: Cell { v: 1 }, b: Cell { v: 2 } }; return Same::same(p, p);" "needs T to implement Same, and Cell does not")
                , testCase "a bound of a function is met through a bounded impl" (parseEvalProgramHelper "trait Same { fn same(self: &Self, other: &Self) -> Int [{ }] [{ affirm return >= 0; }]; }; struct Cell { v: Int }; struct Pair<T> { a: T, b: T }; impl Same for Cell { fn same(self: &Self, other: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 1; }; }; impl<T: Same> Same for Pair<T> { fn same(self: &Self, other: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return Same::same(self.a, other.a) + Same::same(self.b, other.b); }; }; fn twice<S: Same>(s: &S) -> Int [{ }] [{ affirm return >= 0; }] { return Same::same(s, s) * 2; }; return twice(Pair<Cell> { a: Cell { v: 1 }, b: Cell { v: 2 } });" (Just (VInt 4)))
                , testCase "a bounded trait impl is checked against the trait once, for any type" (parseValidateFailProgramHelper "trait Same { fn same(self: &Self, other: &Self) -> Int [{ }] [{ affirm return >= 0; }]; }; struct Cell { v: Int }; struct Pair<T> { a: T, b: T }; impl Same for Cell { fn same(self: &Self, other: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 1; }; }; impl<T: Same> Same for Pair<T> { fn same(self: &Self, other: &Self) -> Int [{ }] [{ }] { return Same::same(self.a, other.a) - 5; }; }; p = Pair<Cell> { a: Cell { v: 1 }, b: Cell { v: 2 } }; return Same::same(p, p);" "impl Same for Pair: same does not meet what Same declares")
                , testCase "a bounded trait impl has the trait's functions" (parseValidateFailProgramHelper "trait Same { fn same(self: &Self, other: &Self) -> Int [{ }] [{ affirm return >= 0; }]; }; struct Cell { v: Int }; struct Pair<T> { a: T, b: T }; impl<T: Same> Same for Pair<T> { fn other(self: &Self) -> Int { return 1; }; }; return 0;" "has a function other, which Same does not declare")
                , testCase "a bounded marker impl is refused" (parseValidateFailProgramHelper "trait M { }; trait N { }; struct Pair<T> { a: T, b: T }; impl<T: N> M for Pair<T> { }; return 0;" "the bounds of a marker impl are not supported")
                ]
            , TestList
                "a copy knows of a call through a bound the trait's contract"
                [ testCase "a body that needs more than the trait promises is refused where it is written" (parseValidateFailProgramHelper ("struct C { k: Int }; trait M { fn m(self: &Self) -> Int [{ }] [{ }]; }; " ++ "impl M for C { fn m(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 3; }; }; fn f<T: M>(x: &T) -> Int [{ }] [{ affirm return >= 0; }] { return x.m(); }; return f(C { k: 1 });") "Could not prove: return >= 0 (in f)")
                , testCase "and in the copy of an impl with bounds" (parseValidateFailProgramHelper "struct C { k: Int }; struct P<T> { a: T }; trait M { fn m(self: &Self) -> Int [{ }] [{ }]; }; impl M for C { fn m(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 3; }; }; impl<T: M> M for P<T> { fn m(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return M::m(self.a); }; }; return M::m(P<C> { a: C { k: 1 } });" "Could not prove: return >= 0")
                , testCase "and a proof that names the trait's function" (parseValidateFailProgramHelper "struct C { k: Int }; trait M { fn m(self: &Self) -> Int [{ }] [{ }]; }; impl M for C { fn m(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 3; }; }; fn f<T: M>(x: &T) -> Int [{ }] [{ affirm M::m(x) >= 0; }] { return 0; }; return f(C { k: 1 });" "(in f)")
                , testCase "a trait's contract over its own functions is met through them" (parseEvalProgramHelper ("trait S { fn len(self: &Self) -> Int [{ }] [{ affirm return >= 0; }]; fn at(self: &Self, i: Int) -> Int [{ affirm i >= 0; affirm i < S::len(self); }] [{ }]; }; struct W { n: Int }; impl S for W { fn len(self: &Self) -> Int [{ }] [{ affirm return = 3; }] { return 3; }; fn at(self: &Self, i: Int) -> Int [{ affirm i >= 0; affirm i < S::len(self); }] [{ }] { return i; }; }; fn atZero<T: S>(x: &T) -> Int [{ affirm S::len(x) >= 1; }] [{ }] { return x.at(0); }; return atZero(W { n: 1 });") (Just (VInt 0)))
                , testCase "a concrete caller knows the impl's contract of a copy's result" (parseEvalProgramHelper ("struct C { k: Int }; trait M { fn m(self: &Self) -> Int [{ }] [{ }]; }; " ++ "impl M for C { fn m(self: &Self) -> Int [{ }] [{ affirm return = 3; }] { return 3; }; }; fn f<T: M>(x: &T) -> Int [{ }] [{ affirm return = M::m(x); }] { return x.m(); }; c = C { k: 1 }; r = f(c); affirm r = M::m(c); affirm r = 3; affirm M::m(c) > 0; return r;") (Just (VInt 3)))
                , testCase "an impl call through a type with a list of itself ends" (parseEvalProgramHelper "struct Tree { v: Int, kids: List<Tree> }; impl Clone for Tree { fn clone(self: &Self) -> Self [{ }] [{ }] { return Tree { v: self.v, kids: clone(self.kids) }; }; }; t = Tree { v: 4, kids: push([], Tree { v: 5, kids: [] }) }; u = clone(t); return u.v;" (Just (VInt 4)))
                , testCase "a check function's body is the call of its impl's function with its parameters" checkFunctionShape
                ]
            , TestList
                "a function with bounds is validated once"
                [ testCase "where it is written, not for each call" (parseValidateFailProgramHelper "trait M { fn m(self: &Self) -> Int [{ }] [{ }]; }; impl M for Int { fn m(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 1; }; }; fn f<T: M>(x: &T) -> Int [{ }] [{ affirm return >= 0; }] { return x.m(); }; return f(3);" "Could not prove: return >= 0 (in f)")
                , testCase "with what the trait promises" (parseValidateEvalProgramHelper "struct C { k: Int }; trait M { fn m(self: &Self) -> Int [{ }] [{ affirm return >= 0; }]; }; impl M for C { fn m(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 3; }; }; fn f<T: M>(x: &T) -> Int [{ }] [{ affirm return >= 1; }] { return x.m() + 1; }; return f(C { k: 1 });" (Just (VInt 4)))
                , testCase "calls through bounds of two functions meet in the trait's function" (parseValidateEvalProgramHelper "struct C { k: Int }; trait M { fn m(self: &Self) -> Int [{ }] [{ affirm return >= 0; }]; }; impl M for C { fn m(self: &Self) -> Int [{ }] [{ affirm return = 3; }] { return 3; }; }; fn g<U: M>(y: &U) -> Int [{ }] [{ affirm return = M::m(y) + 1; }] { return y.m() + 1; }; fn f<T: M>(x: &T) -> Int [{ }] [{ affirm return = M::m(x) + 2; affirm return >= 2; }] { return g(x) + 1; }; c = C { k: 1 }; r = f(&c); affirm r = 5; return r;" (Just (VInt 5)))
                , testCase "a bounded impl is checked against its trait once, for every type" (parseValidateFailProgramHelper "trait Same { fn same(self: &Self, other: &Self) -> Int [{ }] [{ affirm return >= 0; }]; }; impl Same for Int { fn same(self: &Self, other: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 9; }; }; struct Pair<T> { a: T, b: T }; impl<T: Same> Same for Pair<T> { fn same(self: &Self, other: &Self) -> Int [{ }] [{ }] { return Same::same(self.a, other.a) - 5; }; }; p = Pair { a: 1, b: 2 }; return Same::same(p, p);" "impl Same for Pair: same does not meet what Same declares")
                , testCase "a trait contract over the trait's type parameters, through a bound" (parseValidateEvalProgramHelper "trait Fn1<A, R> { fn call(self: &Self, a: A) -> R [{ affirm a > 0; }] [{ affirm return > a; }]; }; struct Inc { n: Int }; impl Fn1<Int, Int> for Inc { fn call(self: &Self, a: Int) -> Int [{ }] [{ affirm return > a; affirm return = a + 1; }] { return a + 1; }; }; fn useIt<F: Fn1<Int, Int>>(f: &F, x: Int) -> Int [{ affirm x > 0; }] [{ affirm return > x; }] { return f.call(x); }; inc = Inc { n: 0 }; return useIt(&inc, 5);" (Just (VInt 6)))
                , testCase "and the body knows only that contract, not the impl's" (parseValidateFailProgramHelper "trait Fn1<A, R> { fn call(self: &Self, a: A) -> R [{ affirm a > 0; }] [{ affirm return > a; }]; }; struct Inc { n: Int }; impl Fn1<Int, Int> for Inc { fn call(self: &Self, a: Int) -> Int [{ }] [{ affirm return > a; affirm return = a + 1; }] { return a + 1; }; }; fn useIt<F: Fn1<Int, Int>>(f: &F, x: Int) -> Int [{ affirm x > 0; }] [{ affirm return = x + 1; }] { return f.call(x); }; inc = Inc { n: 0 }; return useIt(&inc, 5);" "Could not prove: return = x + 1 (in useIt)")
                , testCase "a method that takes self lent for updating, through a bound" (parseValidateEvalProgramHelper "trait Tick { fn tick(self: &mut Self) -> Int [{ }] [{ affirm return >= 0; }]; }; struct Counter { count: Int } invariant [{ affirm count >= 0; }]; impl Tick for Counter { fn tick(self: &mut Self) -> Int [{ }] [{ affirm return >= 1; }] { (*self).count = (*self).count + 1; return (*self).count; }; }; fn twice<T: Tick>(t: &mut T) -> Int [{ }] [{ affirm return >= 0; }] { a = t.tick(); b = t.tick(); return a + b; }; c = Counter { count: 0 }; r = twice(&mut c); return r * 100 + c.count;" (Just (VInt 302)))
                , testCase "and the body knows only what the trait promises of it" (parseValidateFailProgramHelper "trait Tick { fn tick(self: &mut Self) -> Int [{ }] [{ affirm return >= 0; }]; }; struct Counter { count: Int } invariant [{ affirm count >= 0; }]; impl Tick for Counter { fn tick(self: &mut Self) -> Int [{ }] [{ affirm return >= 1; }] { (*self).count = (*self).count + 1; return (*self).count; }; }; fn twice<T: Tick>(t: &mut T) -> Int [{ }] [{ affirm return >= 2; }] { a = t.tick(); b = t.tick(); return a + b; }; c = Counter { count: 0 }; return twice(&mut c);" "Could not prove: return >= 2 (in twice)")
                , testCase "where it is written, though nothing calls it" (parseValidateFailProgramHelper "trait M { fn m(self: &Self) -> Int [{ }] [{ }]; }; fn f<T: M>(x: &T) -> Int [{ }] [{ affirm return >= 0; }] { return x.m(); }; return 0;" "Could not prove: return >= 0 (in f)")
                , testCase "a bounded impl is checked against its trait with no copy of it" (parseValidateFailProgramHelper "trait Same { fn same(self: &Self, other: &Self) -> Int [{ }] [{ affirm return >= 0; }]; }; struct Pair<T> { a: T, b: T }; impl<T: Same> Same for Pair<T> { fn same(self: &Self, other: &Self) -> Int [{ }] [{ }] { return 0 - 5; }; }; return 0;" "impl Same for Pair: same does not meet what Same declares")
                , testCase "a trait contract that calls a builtin on a value of the trait's type parameter" (parseValidateEvalProgramHelper "trait Feed<A> { fn feed(self: &Self) -> A [{ }] [{ affirm size(return) >= 1; }]; }; struct F3 { k: Int }; impl Feed<Array<Int, 3>> for F3 { fn feed(self: &Self) -> Array<Int, 3> [{ }] [{ affirm size(return) >= 1; }] { return #[1, 2, 3]; }; }; f = F3 { k: 0 }; a = f.feed(); return get(a, 0);" (Just (VInt 1)))
                , testCase "and through a bound the body knows it" (parseValidateEvalProgramHelper "trait Feed<A> { fn feed(self: &Self) -> A [{ }] [{ affirm size(return) >= 1; }]; }; struct F3 { k: Int }; impl Feed<Array<Int, 3>> for F3 { fn feed(self: &Self) -> Array<Int, 3> [{ }] [{ affirm size(return) >= 1; }] { return #[1, 2, 3]; }; }; fn g<T: Feed<Array<Int, n>>, n>(t: &T) -> Int [{ }] [{ affirm return >= 1; }] { a = t.feed(); return size(a); }; f = F3 { k: 0 }; return g(&f);" (Just (VInt 3)))
                , testCase "and only it" (parseValidateFailProgramHelper "trait Feed<A> { fn feed(self: &Self) -> A [{ }] [{ affirm size(return) >= 1; }]; }; struct F3 { k: Int }; impl Feed<Array<Int, 3>> for F3 { fn feed(self: &Self) -> Array<Int, 3> [{ }] [{ affirm size(return) >= 1; }] { return #[1, 2, 3]; }; }; fn g<T: Feed<Array<Int, n>>, n>(t: &T) -> Int [{ }] [{ affirm return >= 2; }] { a = t.feed(); return size(a); }; f = F3 { k: 0 }; return g(&f);" "Could not prove: return >= 2 (in g)")
                , testCase "each function of a trait has a stub with the trait's contract" traitStubShape
                ]
            , TestList
                "bodies checked against their bounds alone"
                [ testCase "a body that uses what its bounds give" (bounded "fn twice<T: Show>(x: &T) -> Int [{ }] [{ affirm return >= 0; }] { return x.show() + Show::show(x); }; return twice(Cell { v: 0 });" 2)
                , testCase "a method no bound gives is refused where the function is defined" (boundedRejected "fn m<T: Show>(x: &T) -> Int { return x.measure(); }; return 0;" "m calls measure on a T, and no bound of it has a function measure")
                , testCase "even when each type it is called with has the method" (boundedRejected "fn m<T: Show>(x: &T) -> Int { return x.measure(); }; return m(Cell { v: 0 });" "m calls measure on a T, and no bound of it has a function measure")
                , testCase "a trait call needs the trait as a bound" (boundedRejected "fn m<T: Show>(x: &T) -> Int { return Size::measure(x); }; return m(Cell { v: 0 });" "m calls Size::measure on a T, and its bounds do not say T: Size")
                , testCase "a call of a bounded function is met by the caller's bounds" (bounded "fn m<T: Size>(x: &T) -> Int [{ }] [{ affirm return >= 0; }] { return x.measure(); }; fn calls<U: Size + Show>(y: &U) -> Int [{ }] [{ affirm return >= 0; }] { return m(y) + y.show(); }; return calls(Cell { v: 0 });" 3)
                , testCase "and refused when the caller's bounds do not give the callee's" (boundedRejected "fn m<T: Size>(x: &T) -> Int { return x.measure(); }; fn calls<U: Show>(y: &U) -> Int { return m(y); }; return calls(Cell { v: 0 });" "m needs T to implement Size, and the bounds of calls do not say U: Size")
                , testCase "a callee's bound is met through a bounded impl" (bounded "struct Pair<T> { a: T, b: T }; impl<T: Show> Show for Pair<T> { fn show(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return self.a.show() + Show::show(self.b); }; }; fn twice<S: Show>(s: &S) -> Int [{ }] [{ affirm return >= 0; }] { return s.show() * 2; }; fn outer<T: Show>(p: &Pair<T>) -> Int [{ }] [{ affirm return >= 0; }] { return twice(p); }; return outer(Pair<Cell> { a: Cell { v: 1 }, b: Cell { v: 2 } });" 4)
                , testCase "a size the caller's bound names is one the callee's bound can name" (bounded "trait Feed<E> { fn feed(self: &Self) -> E; }; struct Item { }; impl Feed<Array<Int, 3>> for Item { fn feed(self: &Self) -> Array<Int, 3> { return #[1, 2, 3]; }; }; fn make<T: Feed<Array<Int, n>>, n>(x: &T, a: &Array<Int, n>) -> Int { return size(a); }; fn outer<U: Feed<Array<Int, m>>, m>(x: &U, a: &Array<Int, m>) -> Int { return make(x, a); }; return outer(Item { }, #[4, 5, 6]);" 3)
                , testCase "a function of a bounded impl is checked against the impl's bounds" (boundedRejected "struct M<K, V> { x: K, y: V }; impl<K: Show, V> M<K, V> { fn h(self: &Self) -> Int { return Size::measure(self.y); }; }; return 0;" "calls Size::measure on a V, and its bounds do not say V: Size")
                , testCase "a function of a bounded trait impl is too" (boundedRejected "struct Pair<T> { a: T, b: T }; impl<T: Show> Size for Pair<T> { fn measure(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return self.a.measure(); }; }; return 0;" "calls measure on a T, and no bound of it has a function measure")
                , testCase "a body calls a function defined after it" (bounded "fn f<T: Show>(x: &T) -> Int { return later(1); }; fn user() -> Int { return f(Cell { v: 0 }); }; fn later(n: Int) -> Int { return n; }; return user();" 1)
                , testCase "a loop in a bounded body calls a bound's method in every round" (bounded "fn sum<T: Show>(x: &T) -> Int [{ }] [{ affirm return >= 0; }] { total = 0; i = 0; while i < 3 [{ affirm i >= 0; affirm i <= 3; affirm total >= 0; }] shrinks 3 - i { total = total + x.show(); i = i + 1; }; return total; }; return sum(Cell { v: 0 }) + sum(Cell { v: 1 });" 6)
                , testCase "a bounded function first called in a loop is checked against its bounds there" (bounded "fn one<T: Show>(x: &T) -> Int [{ }] [{ affirm return >= 0; }] { return x.show(); }; total = 0; i = 0; while i < 2 [{ affirm i >= 0; affirm i <= 2; affirm total >= 0; }] shrinks 2 - i { total = total + one(Cell { v: 0 }); i = i + 1; }; return total;" 2)
                , testCase "a bound of several traits meets a callee's bound of one" (bounded "fn f<T: Show>(x: &T) -> Int [{ }] [{ affirm return >= 0; }] { return x.show(); }; fn g<T: Show + Size>(x: &T) -> Int [{ }] [{ affirm return >= 0; }] { return f(x) + x.measure(); }; return g(Cell { v: 0 });" 3)
                , testCase "a function of a bounded trait impl returns a reference from self" (parseValidProgramHelper "trait R<E> { fn first(self: &Self) -> &E from self; }; struct W<T> { x: T }; impl<T: Clone> R<T> for W<T> { fn first(self: &Self) -> &T from self { return &self.x; }; }; return 0;")
                , testCase "a trait function can take self lent for updating" (parseEvalProgramHelper "trait FnMut0<R> { fn callMut(self: &mut Self) -> R [{ }] [{ }]; }; struct Counter { count: Int }; impl FnMut0<Int> for Counter { fn callMut(self: &mut Self) -> Int [{ }] [{ }] { (*self).count = (*self).count + 1; return (*self).count; }; }; fn callTwice<F: FnMut0<Int>>(f: &mut F) -> Int [{ }] [{ }] { a = f.callMut(); b = f.callMut(); return a * 10 + b; }; c = Counter { count: 0 }; r = callTwice(&mut c); return r * 100 + c.count;" (Just (VInt 1202)))
                , testCase "an impl that takes self lent where the trait takes it lent for updating is refused" (parseValidateFailProgramHelper "trait FnMut0<R> { fn callMut(self: &mut Self) -> R [{ }] [{ }]; }; struct Counter { count: Int }; impl FnMut0<Int> for Counter { fn callMut(self: &Self) -> Int [{ }] [{ }] { return (*self).count; }; }; return 0;" "declares fn(&mut Counter) -> Int")
                , testCase "and its copy is called" (parseEvalProgramHelper "trait R<E> { fn first(self: &Self) -> &E from self; }; struct W<T> { x: T }; impl<T: Clone> R<T> for W<T> { fn first(self: &Self) -> &T from self { return &self.x; }; }; w = W<Int> { x: 3 }; return *w.first();" (Just (VInt 3)))
                , testCase "a bounded trait impl whose trait's contracts call its functions" (parseEvalProgramHelper "trait Seq<E> { fn size(self: &Self) -> Int [{ }] [{ affirm return >= 0; }]; fn get(self: &Self, i: Int) -> E [{ affirm i >= 0; affirm i < size(self); }] [{ }]; }; struct Two<T> { a: T, n: Int } invariant [{ affirm n >= 0; }]; impl<T: Clone> Seq<T> for Two<T> { fn size(self: &Self) -> Int [{ }] [{ affirm return = self.n; }] { return self.n; }; fn get(self: &Self, i: Int) -> T [{ affirm i >= 0; affirm i < size(self); }] [{ }] { return clone(self.a); }; }; return Two<Int> { a: 4, n: 1 }.get(0);" (Just (VInt 4)))
                , testCase "a bounded sequence impl with getRef, called through a bound" (parseEvalProgramHelper "trait Sq<E> { fn size(self: &Self) -> Int [{ }] [{ affirm return >= 0; }]; fn get(self: &Self, i: Int) -> E [{ affirm i >= 0; affirm i < size(self); }] [{ }]; fn getRef(self: &Self, i: Int) -> &E from self [{ affirm i >= 0; affirm i < size(self); }] [{ }]; }; struct Two<T> { a: T, b: T }; impl<T: Clone> Sq<T> for Two<T> { fn size(self: &Self) -> Int [{ }] [{ affirm return = 2; }] { return 2; }; fn get(self: &Self, i: Int) -> T [{ affirm i >= 0; affirm i < size(self); }] [{ }] { if i = 0 { return clone(self.a); }; return clone(self.b); }; fn getRef(self: &Self, i: Int) -> &T from self [{ affirm i >= 0; affirm i < size(self); }] [{ }] { if i = 0 { return &self.a; }; return &self.b; }; }; fn second<S: Sq<E>, E: Clone>(s: &S) -> E [{ affirm size(s) >= 2; }] [{ }] { r = s.getRef(1); return clone(*r); }; t = Two<Int> { a: 4, b: 5 }; return second(t) * 10 + t.get(0) + *t.getRef(1);" (Just (VInt 59)))
                , testCase "a trait with type parameters and contracts on them, called through a bound" (parseEvalProgramHelper "trait Fn1<A, R> { fn call(self: &Self, a: A) -> R [{ affirm a > 0; }] [{ affirm return > a; }]; }; struct Inc { n: Int }; impl Fn1<Int, Int> for Inc { fn call(self: &Self, a: Int) -> Int [{ }] [{ affirm return > a; }] { return a + 1; }; }; fn useIt<F: Fn1<Int, Int>>(f: &F, x: Int) -> Int [{ affirm x > 0; }] [{ affirm return > x; }] { return f.call(x); }; inc = Inc { n: 0 }; return useIt(&inc, 5);" (Just (VInt 6)))
                , testCase "an impl that does not meet a trait contract on a type parameter is refused" (parseValidateFailProgramHelper "trait Fn1<A, R> { fn call(self: &Self, a: A) -> R [{ affirm a > 0; }] [{ affirm return > a; }]; }; struct Inc { n: Int }; impl Fn1<Int, Int> for Inc { fn call(self: &Self, a: Int) -> Int [{ }] [{ }] { return a + 1; }; }; return 0;" "does not meet what Fn1 declares")
                , testCase "a bound whose trait types mention a sibling type parameter" (parseEvalProgramHelper "trait Fn1<A, R> { fn call(self: &Self, a: A) -> R [{ }] [{ }]; }; struct First<T> { item: T }; impl<T> Fn1<T, T> for First<T> { fn call(self: &Self, a: T) -> T [{ }] [{ }] { return a; }; }; fn applyAt<T, F: Fn1<T, T>>(f: &F, x: T) -> T [{ }] [{ }] { return f.call(x); }; fn useIt() -> Int [{ }] [{ }] { f = First<Int> { item: 7 }; return applyAt(&f, 1); }; return useIt();" (Just (VInt 1)))
                , testCase "a bound whose trait types mention a sibling type parameter in a list" (parseEvalProgramHelper "trait Fn1<A, R> { fn call(self: &Self, a: A) -> R [{ }] [{ }]; }; struct Id<T> { item: T }; impl<T: Clone> Fn1<List<T>, T> for Id<T> { fn call(self: &Self, a: List<T>) -> T [{ }] [{ }] { return clone(self.item); }; }; fn applyAt<T, F: Fn1<List<T>, T>>(f: &F, x: List<T>) -> T [{ }] [{ }] { return f.call(x); }; fn useIt() -> Int [{ }] [{ }] { f = Id<Int> { item: 7 }; return applyAt(&f, push([], 1)); }; return useIt();" (Just (VInt 7)))
                , testCase "a bound whose trait types mention a sibling type parameter, never called" (parseValidProgramHelper "trait Fn1<A, R> { fn call(self: &Self, a: A) -> R [{ }] [{ }]; }; fn applyAt<T, F: Fn1<T, T>>(f: &F, x: T) -> T [{ }] [{ }] { return f.call(x); }; return 0;")
                , testCase "a type parameter named like the trait's parameter" (parseEvalProgramHelper "trait Ge<S> { fn ge(self: &Self) -> Int; }; struct C { }; impl Ge<Int> for C { fn ge(self: &Self) -> Int { return 4; }; }; fn f<S: Ge<Int>>(x: &S) -> Int { return x.ge() + Ge::ge(x); }; return f(C { });" (Just (VInt 8)))
                , testCase "and in a function's parameter" (parseEvalProgramHelper "trait Ge<T> { fn ge(self: &Self, t: T) -> Int; }; struct C { }; impl Ge<Int> for C { fn ge(self: &Self, t: Int) -> Int { return t; }; }; fn f<T: Ge<Int>>(x: &T) -> Int { return x.ge(4); }; return f(C { });" (Just (VInt 4)))
                , testCase "and in its result" (parseEvalProgramHelper "trait Ge<T> { fn ge(self: &Self) -> T; }; struct C { }; impl Ge<Int> for C { fn ge(self: &Self) -> Int { return 4; }; }; fn f<T: Ge<E>, E: Clone>(x: &T) -> List<E> { e = x.ge(); return push(push([], clone(e)), e); }; return size(f(C { }));" (Just (VInt 2)))
                , testCase "a function is not a type argument of a bounded function" (boundedRejected "fn g(x: Int) -> Int { return x; }; fn h<U>(x: U) -> Int { return 0; }; fn f<S: Show, T>(s: &S, x: T) -> Int { return h(x); }; return f(Cell { v: 0 }, g);" "the type T of f would be")
                , testCase "nor of a Clone bound's" (boundedRejected "fn g(x: Int) -> Int { return x; }; fn f<T: Clone>(x: T) -> Int { a = array(2, x); return 0; }; return f(g);" "and a type parameter is not a function")
                , testCase "an array too big for a frame in a copy is the call's refusal" (boundedRejected "fn f<T: Clone>(x: T) -> Int { a = array(3000, x); return 0; }; return f(#[1, 2, 3]);" "f cannot be made as f[Array<Int, 3>] for this call:")
                , testCase "a program's own Sequence is a trait like any other" (parseEvalProgramNoPreludeHelper "import std::core::types { List }; trait Sequence<E> { fn size(self: &Self) -> Int; }; impl Sequence<Int> for List<Int> { fn size(self: &Self) -> Int { return 99; }; }; fn f<S: Sequence<Int>>(s: &S) -> Int { return size(s); }; return f(push([], 1));" (Just (VInt 99)))
                , testCase "whatever its function's type" (parseEvalProgramNoPreludeHelper "import std::core::types { List }; trait Sequence { fn get(self: &Self, i: Int) -> Bool; }; impl Sequence for List<Int> { fn get(self: &Self, i: Int) -> Bool { return true; }; }; fn f<S: Sequence>(s: &S) -> Bool { return get(s, 0); }; if f(push([], 1)) { return 1; }; return 0;" (Just (VInt 1)))
                , testCase "and a program's own Growable" (parseEvalProgramNoPreludeHelper "import std::core::types { List }; trait Growable { fn push(self: Self, x: Int) -> Bool; }; impl Growable for List<Int> { fn push(self: Self, x: Int) -> Bool { return true; }; }; fn f<S: Growable>(s: S) -> Bool { return push(s, 3); }; if f(push([], 1)) { return 1; }; return 0;" (Just (VInt 1)))
                , testCase "a reference returned onward by a bound's method" (parseEvalProgramHelper "trait R<E> { fn first(self: &Self) -> &E from self; }; struct W { x: Int }; impl R<Int> for W { fn first(self: &Self) -> &Int from self { return &self.x; }; }; fn pick<T: R<Int>>(x: &T) -> &Int from x { return x.first(); }; w = W { x: 3 }; r = pick(w); return *r;" (Just (VInt 3)))
                , testCase "and by the trait's function called by its path" (parseEvalProgramHelper "trait R<E> { fn first(self: &Self) -> &E from self; }; struct W { x: Int }; impl R<Int> for W { fn first(self: &Self) -> &Int from self { return &self.x; }; }; fn pick<T: R<Int>>(x: &T) -> &Int from x { return R::first(x); }; w = W { x: 3 }; r = pick(w); return *r;" (Just (VInt 3)))
                , testCase "and through a local" (parseEvalProgramHelper "trait R<E> { fn first(self: &Self) -> &E from self; }; struct W { x: Int }; impl R<Int> for W { fn first(self: &Self) -> &Int from self { return &self.x; }; }; fn pick<T: R<Int>>(x: &T) -> &Int from x { y = x.first(); return y; }; w = W { x: 3 }; r = pick(w); return *r;" (Just (VInt 3)))
                , testCase "a reference a bound's method returns from another parameter is refused" (checkerRefuses "trait R<E> { fn first(self: &Self) -> &E from self; }; struct W { x: Int }; impl R<Int> for W { fn first(self: &Self) -> &Int from self { return &self.x; }; }; fn pick<T: R<Int>>(x: &T, y: &T) -> &Int from x { return y.first(); }; w = W { x: 3 }; v = W { x: 4 }; r = pick(w, v); return *r;" "the value returned is not a reference from x, which the signature names: return a reference to a place of one of them (in pick)")
                , testCase "a function of a bounded impl calls another of it" (bounded "struct Pair<T> { a: T, b: T }; impl<T: Show> Pair<T> { fn both(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return self.a.show() + self.one(); }; fn one(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return self.b.show(); }; }; return Pair<Cell> { a: Cell { v: 0 }, b: Cell { v: 0 } }.both();" 2)
                , testCase "and one that is not Copy is moved once, whatever the types a call gives" (parseValidateFailProgramHelper "fn twice<T: Clone>(x: T) -> Int { a = push([], x); b = push(a, x); return size(b); }; return 0;" "Move error: in twice")
                , testCase "a function with bounds that nothing calls has no copy, only its generic body for the validator" (case lowerSource True "fn unused<T: Eq>(x: T) -> Bool { return x = x; }; return 0;" of
                    Ok p -> case [n | n <- Map.keys (M.progFunctions p), "unused" `isInfixOf` n] of
                        ["unused"] -> Nothing
                        names -> Just ("the program has " ++ show names)
                    Error e -> Just e)
                , testCase "a call with a type that holds a permission is refused where it is made" (boundedRejected "struct H { a: Addr<Int>, ghost b: Block<Int> }; trait Mark { }; impl Mark for H { }; fn f<T: Mark>(x: &T) -> Int { return 0; }; fn g(h: &H) -> Int { return f(h); }; return 0;" "the type T of f would be H, which holds a permission, and a type parameter is not one")
                , testCase "clone(x) of a word copies it, whatever the program's own trait Clone says" (parseEvalProgramNoPreludeHelper "trait Clone { fn clone(self: &Self) -> Self; }; impl Clone for Int { fn clone(self: &Self) -> Int { return *self + 1; }; }; y = 5; return clone(y) * 10 + <Int as Clone>::clone(&y);" (Just (VInt 56)))
                , testCase "and a bound on the program's own trait Clone is not the clone that clone(x) calls" (noPreludePackageRejected "impl Clone for Int { fn clone(self: &Self) -> Int { return *self + 1; }; }; fn c<T: Clone>(x: T) -> T { return clone(x); }; return c(5);" "c clones a T, and its bounds do not say T: Clone")
                , testCase "and Clone::clone is the impl's, as for the type itself" (noPreludePackageRuns "impl Clone for Int { fn clone(self: &Self) -> Int { return *self + 1; }; }; fn c<T: Clone>(x: T) -> T { return Clone::clone(x); }; y = 5; return c(5) * 10 + Clone::clone(y);" (VInt 66))
                , testCase "nor for a Box of an array of no size, which the program's own Clone has an impl for" (parseValidateFailProgramNoPreludeHelper "import std::core::types { Box }; trait Clone { fn clone(self: &Self) -> Self; }; impl Clone for Box<Array<Int>> { fn clone(self: &Self) -> Box<Array<Int>> { return Array::boxed(1, 9); }; }; fn c<T: Clone>(x: &T) -> T { return x.clone(); }; b = Array::boxed(2, 7); d = c(b); return size(d);" "c clones a T, and its bounds do not say T: Clone")
                , testCase "a copy with an array of structs too big for a frame is the call's refusal" (parseValidateFailProgramHelper "struct P { a: Int, b: Int, c: Int }; impl Clone for P { }; fn f<T: Clone>(x: T) -> Int { a = array(3000, x); return 0; }; return f(P { a: 1, b: 2, c: 3 });" "f cannot be made as f[P] for this call: Array<P, 3000> takes 9000 words")
                , testCase "and of tuples" (parseValidateFailProgramHelper "fn f<T: Clone>(x: T) -> Int { a = array(3000, (x, 1)); return 0; }; return f(#[1, 2, 3]);" "f cannot be made as f[Array<Int, 3>] for this call")
                , testCase "a copy's refusal is a refusal of the program, as the elaborator's is" (case lowerSource True "fn grow<T: Eq>(x: T, n: Int) -> Int [{ affirm n >= 0; }] [{ }] shrinks n { if n = 0 { return 0; }; return grow(push([], x), n - 1); }; return grow(1, 2);" of
                    Error e | "Validation failed: Type error: grow calls itself" `isPrefixOf` e -> Nothing
                    Error e -> Just e
                    Ok _ -> Just "the program was accepted")
                , testCase "a function written for any type still cannot call a bounded one with its own type" (boundedRejected "fn f<T: Show>(x: &T) -> Int { return x.show(); }; fn h<T>(x: &T) -> Int { return f(x); }; return h(Cell { v: 0 });" "f needs T to implement Show, and T does not")
                , testCase "a function nested in a bounded body does not clone its own type parameter" (boundedRejected "fn f<T: Show>(x: T) -> Int { fn inner<U>(y: U) -> List<U> { return push(push([], clone(y)), y); }; return size(inner(x)); }; return f(Cell { v: 0 });" "inner clones a U, and its bounds do not say U: Clone")
                , testCase "and is not given the bounds of the function it is in" (boundedRejected "fn f<T: Show>(x: &T) -> Int { fn inner<T>(y: &T) -> Int { return y.show(); }; return inner(x); }; return f(Cell { v: 0 });" "show is called on a T, which has no functions")
                , testCase "nor can it call a bounded function with a type of its own" (boundedRejected "fn g<S: Show>(s: &S) -> Int { return s.show(); }; fn f<T: Show>(x: &T) -> Int { fn inner<U>(y: &U) -> Int { return g(y); }; return inner(x); }; return f(Cell { v: 0 });" "g needs S to implement Show, and U does not")
                , testCase "a type named like a type parameter gives it none of its functions" (boundedRejected "struct T { n: Int }; impl Size for T { fn measure(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 5; }; }; fn f<T: Show>(x: &T) -> Int { return x.measure(); }; return f(Cell { v: 0 });" "f calls measure on a T, and no bound of it has a function measure")
                , testCase "nor its Clone" (boundedRejected "struct T { n: Int }; impl Clone for T { }; fn f<T: Show>(x: T) -> List<T> { return push(push([], clone(x)), x); }; return size(f(Cell { v: 0 }));" "f clones a T, and its bounds do not say T: Clone")
                , testCase "the functions a bound gives are not names a program writes" (boundedRejected "fn f<T: Show>(x: &T) -> Int { return Show::show(x) + <T as Show>::show(x); }; return f(Cell { v: 0 });" "<T as Show>::show is not defined before this call")
                , testCase "a copy calls the bound's function when the type has one of its own of that name" (bounded "impl Cell { fn show(self: &Self) -> Bool { return true; }; }; fn f<T: Show>(x: &T) -> Int [{ }] [{ affirm return >= 0; }] { return x.show(); }; return f(Cell { v: 0 });" 1)
                , testCase "or another trait's" (bounded "trait Disp { fn show(self: &Self) -> Int [{ }] [{ affirm return >= 0; }]; }; impl Disp for Cell { fn show(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 7; }; }; fn f<T: Show>(x: &T) -> Int [{ }] [{ affirm return >= 0; }] { return x.show(); }; return f(Cell { v: 0 });" 1)
                , testCase "two type parameters given one type call each its own bound's function" (bounded "trait Disp { fn show(self: &Self) -> Int [{ }] [{ affirm return >= 0; }]; }; impl Disp for Cell { fn show(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 7; }; }; fn f<A: Show, B: Disp>(a: &A, b: &B) -> Int [{ }] [{ affirm return >= 0; }] { return a.show() + b.show(); }; return f(Cell { v: 0 }, Cell { v: 0 });" 8)
                , testCase "and so do trait paths" (bounded "trait Disp { fn show(self: &Self) -> Int [{ }] [{ affirm return >= 0; }]; }; impl Disp for Cell { fn show(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 7; }; }; fn f<A: Show, B: Disp>(a: &A, b: &B) -> Int [{ }] [{ affirm return >= 0; }] { return Show::show(a) + Disp::show(b); }; return f(Cell { v: 0 }, Cell { v: 0 });" 8)
                , testCase "a copy calls the bound's function on an array" (parseEvalProgramHelper "trait Show { fn show(self: &Self) -> Int; }; impl Show for Array<Int, 3> { fn show(self: &Self) -> Int { return 1; }; }; fn f<T: Show>(x: &T) -> Int { return x.show(); }; return f(#[1, 2, 3]);" (Just (VInt 1)))
                , testCase "and on a Box" (bounded "impl Show for Box<Cell> { fn show(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 3; }; }; fn f<T: Show>(x: &T) -> Int [{ }] [{ affirm return >= 0; }] { return x.show(); }; return f(Box::new(Cell { v: 0 }));" 3)
                , testCase "a bound's size on a list is the trait's, not the builtin" (parseEvalProgramHelper "trait Count { fn size(self: &Self) -> Int; }; impl Count for List<Int> { fn size(self: &Self) -> Int { return 42; }; }; fn f<T: Count>(x: &T) -> Int { return x.size(); }; return f(push([], 7));" (Just (VInt 42)))
                , testCase "even when its type is not the builtin's" (parseEvalProgramHelper "trait Count { fn size(self: &Self) -> Bool; }; impl Count for List<Int> { fn size(self: &Self) -> Bool { return true; }; }; fn f<T: Count>(x: &T) -> Bool { return x.size(); }; if f(push([], 7)) { return 1; }; return 0;" (Just (VInt 1)))
                , testCase "a method two bounds of one parameter have is ambiguous where it is written" (boundedRejected "trait Disp { fn show(self: &Self) -> Int [{ }] [{ affirm return >= 0; }]; }; impl Disp for Cell { fn show(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 7; }; }; fn f<T: Show + Disp>(x: &T) -> Int { return x.show(); }; return f(Cell { v: 0 });" "show is ambiguous for T, whose bounds give several: write Show::show(...) or Disp::show(...)")
                , testCase "a refusal found before the first copy is an ordinary refusal of the program" (compiledRejected (showSize ++ "struct Plain { v: Int }; impl Show for Plain { fn show(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 3; }; }; fn f<T: Show>(x: &T) -> Int { return x.measure(); }; return f(Plain { v: 0 });") "Type error: f calls measure on a T, and no bound of it has a function measure")
                , testCase "and so is one of a function a copy calls" (compiledRejected (showSize ++ "fn g<T: Show>(x: &T) -> Int { return x.measure(); }; fn f<T: Show>(x: &T) -> Int { return g(x); }; return f(Cell { v: 0 });") "Type error: g calls measure on a T, and no bound of it has a function measure")
                , testCase "a copy made before the definition check reports the definition's error" (boundedRejected "struct Plain { v: Int }; impl Show for Plain { fn show(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 3; }; }; fn f<T: Show>(x: &T) -> Int { return x.measure(); }; return f(Plain { v: 0 });" "Type error: f calls measure on a T, and no bound of it has a function measure")
                , testCase "a size in a callee's bound is the caller's" (boundedRejected "trait Feed<E> { fn feed(self: &Self) -> E; }; struct Item { }; impl Feed<Array<Int, 3>> for Item { fn feed(self: &Self) -> Array<Int, 3> { return #[1, 2, 3]; }; }; fn make<T: Feed<Array<Int, n>>, n>(x: &T, a: &Array<Int, n>) -> Int { return size(a); }; fn outer<U: Feed<Array<Int, m>>, m>(x: &U, a: &Array<Int, m>) -> Int { b = #[1, 2, 3, 4]; return make(x, b); }; return outer(Item { }, #[4, 5, 6]);" "make needs T to implement Feed<Array<Int, 4>>, and U implements Feed<Array<Int, m>>")
                , testCase "a body compares a list of a type parameter only with an Eq bound" (boundedRejected "fn f<T: Show>(xs: &List<T>) -> Bool { return xs = xs; }; return 0;" "List<T> is compared with =, which needs it to implement Eq, and T does not")
                , testCase "and != too" (boundedRejected "fn f<T: Show>(a: T, b: T) -> Bool { return a != b; }; return 0;" "T is compared with =, which needs it to implement Eq: bound it, as in <T: Eq>")
                , testCase "array(n, x) of a type parameter asks for a Clone bound" (boundedRejected "fn f<T: Show>(x: T) -> Array<T, 2> { return array(2, x); }; return 0;" "T does not implement Clone: bound it, as in <T: Clone>")
                , testCase "a function of an impl can have bounds of its own, called as a method and by the type's name" (bounded "struct Acc { total: Int }; impl Acc { fn add<T: Size>(self: &Acc, t: &T) -> Acc { return Acc { total: self.total + t.measure() }; }; fn of<T: Size>(t: &T) -> Acc { return Acc { total: t.measure() }; }; fn plain(self: &Acc) -> Int { return self.total; }; }; a = Acc::of(Cell { v: 0 }); b = a.add(Cell { v: 0 }); c = Acc::add(b, Cell { v: 0 }); return c.plain();" 6)
                , testCase "its bounds join the impl's, with self lent, self taken, no self and a nested function" (bounded "struct Pair<T> { a: T, b: T }; impl<T: Show> Pair<T> { fn both(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return self.a.show() + self.b.show(); }; fn with<U: Size>(self: &Self, u: &U) -> Int [{ }] [{ affirm return >= 0; }] { return self.both() + u.measure(); }; fn take<U: Size>(self: Self, u: U) -> Int [{ }] [{ affirm return >= 0; }] { fn inner(x: Int) -> Int [{ affirm x >= 0; }] [{ affirm return >= 0; }] { return x + 1; }; return inner(self.a.show() + u.measure()); }; fn make<U: Size>(a: T, b: T, u: &U) -> Self { return Self { a: a, b: b }; }; }; p = Pair::make(Cell { v: 0 }, Cell { v: 1 }, Cell { v: 2 }); x = p.with(Cell { v: 3 }); y = Pair::with(p, Cell { v: 4 }); z = p.take(Cell { v: 5 }); return x * 100 + y * 10 + z;" 444)
                , testCase "and with self lent for updating" (bounded "struct Counter { n: Int }; impl Counter { fn bump<U: Size>(self: &mut Self, u: &U) -> Int writes(self.n) [{ }] [{ }] { (*self).n = (*self).n + u.measure(); return 0; }; }; c = Counter { n: 1 }; Counter::bump(&mut c, Cell { v: 0 }); Counter::bump(&mut c, Cell { v: 0 }); return c.n;" 5)
                , testCase "a call whose types do not meet a method's own bound is refused" (boundedRejected "struct Plain { v: Int }; struct B { v: Int }; impl B { fn f<U: Size>(self: &Self, u: &U) -> Int { return u.measure(); }; }; b = B { v: 0 }; return b.f(Plain { v: 1 });" "<B>::f needs U to implement Size, and Plain does not")
                , testCase "and one whose types do not meet the impl's" (boundedRejected "struct Plain { v: Int }; struct Pair<T> { a: T, b: T }; impl<T: Show> Pair<T> { fn with<U: Size>(self: &Self, u: &U) -> Int { return u.measure(); }; }; p = Pair<Plain> { a: Plain { v: 0 }, b: Plain { v: 0 } }; return p.with(Cell { v: 0 });" "<Pair>::with needs T to implement Show, and Plain does not")
                , testCase "a method's body is checked against its bounds alone" (boundedRejected "struct B { v: Int }; impl B { fn f<U: Size>(self: &Self, u: &U) -> Int { return u.show(); }; }; return 0;" "<B>::f calls show on a U, and no bound of it has a function show")
                , testCase "and against the impl's, which it is given" (boundedRejected "struct Pair<T> { a: T, b: T }; impl<T: Show> Pair<T> { fn with<U: Size>(self: &Self, u: &U) -> Int { return self.a.measure(); }; }; return 0;" "<Pair>::with calls measure on a T, and no bound of it has a function measure")
                , testCase "and for moves" (boundedRejected "struct B { v: Int }; impl B { fn f<U: Size>(self: &Self, u: U) -> Int { a = push([], u); b = push(a, u); return size(b); }; }; return 0;" "Move error: in <B>::f")
                , testCase "a method's own type parameter does not reuse a name of its impl's" (boundedRejected "struct W<T> { t: T }; impl<T: Show> W<T> { fn f<T: Size>(self: &Self, x: &T) -> Int { return x.measure(); }; }; return 0;" "<W>::f names T twice among its own type and size parameters and its impl's: give one of them another name")
                , testCase "nor does a function with bounds name a parameter twice" (boundedRejected "fn f<T: Size, T: Show>(x: &T) -> Int { return 0; }; return 0;" "f names T twice among its type and size parameters: give one of them another name")
                , testCase "a method with its own bounds borrows its dot receiver for updating" (bounded "struct Counter { n: Int }; impl Counter { fn bump<U: Size>(self: &mut Self, u: &U) -> Int writes(self.n) [{ }] [{ }] { (*self).n = (*self).n + u.measure(); return 0; }; }; c = Counter { n: 1 }; c.bump(Cell { v: 0 }); return c.n;" 3)
                , testCase "and so does a method of a bounded impl" (bounded "struct C<T> { n: Int, t: T }; impl<T: Show> C<T> { fn bump(self: &mut Self, u: Int) -> Int writes(self.n) [{ }] [{ }] { (*self).n = (*self).n + u; return 0; }; }; c = C<Cell> { n: 1, t: Cell { v: 0 } }; c.bump(5); return c.n;" 6)
                , testCase "and a read reference is not one for updating" (boundedRejected "struct Counter { n: Int }; impl Counter { fn bump<U: Size>(self: &mut Self, u: &U) -> Int writes(self.n) [{ }] [{ }] { (*self).n = (*self).n + u.measure(); return 0; }; }; c = Counter { n: 1 }; Counter::bump(&c, Cell { v: 0 }); return c.n;" "a read reference (&T) cannot be given where an update reference (&mut T) is wanted")
                , testCase "a function of an impl of a trait has no bounds of its own" (boundedRejected "struct B { v: Int }; impl Show for B { fn show<U: Size>(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 1; }; }; return 0;" "show in impl Show for B has bounds on its types, but a function of an impl of a trait has the types the trait declares")
                , testCase "nor of a bounded impl of a trait" (boundedRejected "struct Pair<T> { a: T, b: T }; impl<T: Show> Show for Pair<T> { fn show<U: Size>(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 1; }; }; return 0;" "show in impl Show for Pair has bounds on its types, but a function of an impl of a trait has the types the trait declares")
                , testCase "a function nested in another has no bounds" (boundedRejected "fn outer(x: Cell) -> Int { fn inner<U: Size>(u: &U) -> Int { return u.measure(); }; return inner(x); }; return 0;" "a function with bounds on its types can only be defined at the top of the program or in an impl of a type, not in a block or a function")
                , testCase "nor one in a block" (boundedRejected "{ fn inner<U: Size>(u: &U) -> Int { return u.measure(); }; }; return 0;" "a function with bounds on its types can only be defined at the top of the program or in an impl of a type, not in a block or a function")
                ]
            ]

-- The validator takes a check function `Tr for O::g` as its impl's function (SelfHostedMir.validatorSymbol), which holds
-- only while its body is the call of that function with its parameters, in order, and returns what it gives
checkFunctionShape :: TestResult
checkFunctionShape = case lowerSource True source of
    Error e -> Just e
    Ok program ->
        let checks = [fn | fn <- Map.elems (M.progFunctions program), Just (_, owner, _) <- [parseImplCheckName (M.fnName fn)], owner /= "$Self"]
         in if length checks < 3 then Just ("expected the check functions, got " ++ show (Map.keys (M.progFunctions program))) else mconcat (map shape checks)
  where
    source = "struct C { k: Int }; struct P<T> { a: T }; trait M { fn m(self: &Self, n: Int) -> Int [{ }] [{ }]; fn z(self: &Self) -> Int [{ }] [{ }]; }; impl M for C { fn m(self: &Self, n: Int) -> Int [{ }] [{ }] { return n; }; fn z(self: &Self) -> Int [{ }] [{ }] { return 0; }; }; impl<T: M> M for P<T> { fn m(self: &Self, n: Int) -> Int [{ }] [{ }] { return M::m(self.a, n); }; fn z(self: &Self) -> Int [{ }] [{ }] { return M::z(self.a); }; }; p = P<C> { a: C { k: 1 } }; return M::m(p, 2) + M::z(p);"
    shape fn = case parseImplCheckName (M.fnName fn) of
        Just (trait, owner, function) ->
            let impl = "<" ++ owner ++ " as " ++ trait ++ ">::" ++ function
                calls = [(callee, args, dest, next) | M.BasicBlock [] (M.Call (M.Const (M.CFn callee)) args dest next) <- [M.fnBlocks fn Map.! M.BlockId 0]]
             in case calls of
                    [(callee, args, M.Local 0, next)]
                        | callee == impl
                        , map operandLocal args == map Just (M.fnParams fn)
                        , Just (M.BasicBlock [] M.Return) <- Map.lookup next (M.fnBlocks fn)
                        , Map.size (M.fnBlocks fn) == 2 -> Nothing
                    _ -> Just (M.fnName fn ++ " is not the call of " ++ impl ++ ": " ++ show (M.fnBlocks fn))
        Nothing -> Nothing
    operandLocal o = case o of
        M.Copy l -> Just l
        M.Move l -> Just l
        _ -> Nothing

-- `M for $Self::m`: a function with bounds on Self (and the trait's types), with the trait's contract, whose body is the call
-- through the bound, which the copy step names by the stub
traitStubShape :: TestResult
traitStubShape = case lowerSource True "trait M<E> { fn m(self: &Self, e: E) -> Int [{ affirm M::k(self) >= 0; }] [{ affirm return >= 1; }]; fn k(self: &Self) -> Int [{ }] [{ affirm return >= 0; }]; }; struct C { }; impl M<Int> for C { fn k(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 0; }; fn m(self: &Self, e: Int) -> Int [{ affirm M::k(self) >= 0; }] [{ affirm return >= 1; }] { return 1; }; }; fn f<T: M<Int>>(x: &T) -> Int [{ affirm M::k(x) >= 0; }] [{ }] { return x.m(1); }; c = C { }; return f(&c);" of
    Error e -> Just e
    Ok program -> case Map.lookup "M for $Self::m" (M.progFunctions program) of
        Nothing -> Just ("no stub: " ++ show (Map.keys (M.progFunctions program)))
        Just stub
            | M.fnTypeParams stub /= ["Self", "E"] -> Just ("type parameters " ++ show (M.fnTypeParams stub))
            | length (M.specRequires (M.fnSpec stub)) /= 1 || length (M.specEnsures (M.fnSpec stub)) /= 1 -> Just ("contract " ++ show (M.fnSpec stub))
            | Map.lookup "M for $Self::k" (M.specEnv (M.fnSpec stub)) /= Just (M.Const (M.CFn "M for $Self::k")) -> Just ("the contract names " ++ show (M.specEnv (M.fnSpec stub)))
            | [c | M.BasicBlock _ (M.Call (M.Const (M.CFn c)) _ _ _) <- Map.elems (M.fnBlocks stub)] /= ["M for $Self::m"] -> Just ("body " ++ show (M.fnBlocks stub))
            | otherwise -> Nothing
