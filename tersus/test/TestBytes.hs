module TestBytes (testBytes) where

import Data.List (isInfixOf)
import Bootstrap (llvmOfOwned)
import Cli (Command (..), runSource)
import Pipeline (ownedSource)
import TestHarness
import Utils

named :: String -> TestResult -> TestResult
named label = fmap ((label ++ ": ") ++)

firstFailure :: [TestResult] -> TestResult
firstFailure results = case [message | Just message <- results] of
    message : _ -> Just message
    [] -> Nothing

-- The type Byte: an Int from 0 to 255 that is a type of its own. toByte(x) asks for a proof of the range, toInt(b) is the Int, and the validator
-- knows the range of every Byte, wherever it came from.
testBytes :: Test
testBytes =
    let runs body expected = testAssertEq (runSource Interpret body) (Ok expected)
        rejected body expected = testAssertErrorContains expected (runSource Check body)
        valid body = testAssertEq (runSource Check body) (Ok "OK")
     in TestList
            "testBytes"
            [ TestList
                "conversions"
                [ testCase "an Int is a Byte, and a Byte an Int" (runs "b = toByte(200); return toInt(b) + 1;" "201")
                , testCase "the ends of the range" (runs "return toInt(toByte(0)) * 1000 + toInt(toByte(255));" "255")
                , testCase "Ints outside the range are refused" (firstFailure
                    [ named "above the range" (rejected "b = toByte(256); return 0;" "Could not prove")
                    , named "below the range" (rejected "b = toByte(0 - 1); return 0;" "Could not prove")
                    , named "not known to be in the range" (rejected "x = readByte(); b = toByte(x); return 0;" "Could not prove")
                    ])
                , testCase "and is accepted where it has been tested" (valid "x = readByte(); if x >= 0 { b = toByte(x); return toInt(b); }; return 0 - 1;")
                , testCase "a value assigned in a branch keeps its range" (valid "x = readByte(); y = 1; if x < 5 { y = 2; }; affirm y >= 1;")
                , testCase "a parameter that is tested" (valid "fn f(x: Int) -> Byte [{ }] [{ }] { if x < 0 { return toByte(0); }; if x > 255 { return toByte(255); }; return toByte(x); }; return toInt(f(300));")
                , testCase "a clamped value" (runs "fn f(x: Int) -> Byte [{ }] [{ }] { if x < 0 { return toByte(0); }; if x > 255 { return toByte(255); }; return toByte(x); }; return toInt(f(300)) * 1000 + toInt(f(0 - 4)) * 10 + toInt(f(7));" "255007")
                ]
            , TestList
                "types"
                [ testCase "an Int is not a Byte" (rejected "fn f(b: Byte) -> Int [{ }] [{ }] { return toInt(b); }; n = 5; return f(n);" "expected Byte, got Int")
                , testCase "nor a Byte an Int" (rejected "b = toByte(5); c = b + 1; return 0;" "expected Int, got Byte")
                , testCase "or compared with an order" (rejected "b = toByte(5); if b < 7 { return 1; }; return 0;" "expected Int, got Byte")
                , testCase "Bytes are equal when they are the same number" (runs "b = toByte(9); c = toByte(4 + 5); if b = c { return 1; }; return 0;" "1")
                , testCase "and are not when they differ" (runs "if toByte(9) = toByte(8) { return 1; }; return 0;" "0")
                , testCase "a Byte in a struct" (runs "struct P { b: Byte }; p = P { b: toByte(9) }; return toInt(p.b);" "9")
                , testCase "a field that is an Int is not a Byte" (rejected "struct P { b: Byte }; n = 9; p = P { b: n }; return 0;" "expected Byte, got Int")
                , testCase "a list of Bytes" (runs "bs = push(push([], toByte(1)), toByte(2)); return toInt(get(bs, 1)) * 10 + size(bs);" "22")
                , testCase "an Int does not go into a list of them" (rejected "bs = push(push([], toByte(1)), 2); return 0;" "Byte")
                , testCase "a list of Bytes is written as the numbers" (runs "return push(push([], toByte(1)), toByte(2));" "[1, 2]")
                , testCase "a function over Bytes" (runs "fn next(b: Byte) -> Byte [{ affirm toInt(b) < 255; }] [{ affirm toInt(return) = toInt(b) + 1; }] { return toByte(toInt(b) + 1); }; return toInt(next(toByte(41)));" "42")
                , testCase "and the caller has to meet its contract" (rejected "fn next(b: Byte) -> Byte [{ affirm toInt(b) < 255; }] [{ }] { return toByte(toInt(b) + 1); }; return toInt(next(toByte(255)));" "Could not prove")
                , testCase "Byte is a type that can be written" (valid "fn f(a: List<Byte>, b: Byte) -> Byte [{ }] [{ }] { return b; }; return 0;")
                ]
            , TestList
                "what the validator knows"
                [ testCase "a Byte is from 0 to 255 without a contract" (valid "fn f(b: Byte) -> Int [{ }] [{ affirm return >= 0; affirm return <= 255; }] { return toInt(b); }; return f(toByte(7));")
                , testCase "also for a field" (valid "struct P { b: Byte }; fn f(p: P) -> Int [{ }] [{ affirm return < 256; }] { return toInt(p.b); }; return f(P { b: toByte(3) });")
                , testCase "an element of a list" (valid "bs = push([], toByte(7)); c = get(bs, 0); affirm toInt(c) >= 0; affirm toInt(c) < 256; return 0;")
                , testCase "the sum of three is at most 765" (valid "fn f(a: Byte, b: Byte, c: Byte) -> Int [{ }] [{ affirm return <= 765; affirm return >= 0; }] { return toInt(a) + toInt(b) + toInt(c); }; return f(toByte(1), toByte(2), toByte(3));")
                , testCase "but not more than that" (rejected "fn f(a: Byte, b: Byte) -> Int [{ }] [{ affirm return < 510; }] { return toInt(a) + toInt(b); }; return f(toByte(1), toByte(2));" "Could not prove")
                , testCase "the value of a conversion is known" (valid "b = toByte(7); affirm toInt(b) = 7; return 0;")
                , testCase "a Byte of a loop" (valid "bs = push(push([], toByte(1)), toByte(2)); i = 0; total = 0; while i < size(bs) [{ affirm i >= 0; affirm i <= size(bs); affirm total >= 0; affirm total <= 255 * i; }] shrinks size(bs) - i { total = total + toInt(get(bs, i)); i = i + 1; }; return total;")
                ]
            , TestList
                "fixed-width word helpers (REQ-005)"
                [ testCase "Byte::from and Byte::toInt match toByte and toInt" (runs "b = Byte::from(255); z = Byte::from(0); affirm Byte::toInt(b) = 255; affirm Byte::toInt(z) = 0; return b.toInt() * 10 + z.toInt();" "2550")
                , testCase "all fixed-width integer boundaries are accepted and round-trip" (runs "a = I8::from(-128); b = I8::from(127); c = I16::from(-32768); d = I16::from(32767); e = I32::from(-2147483648); f = I32::from(2147483647); g = U16::from(0); h = U16::from(65535); i = U32::from(0); j = U32::from(4294967295); affirm I8::toInt(a) = 0 - 128; affirm I8::toInt(b) = 127; affirm U16::toInt(h) = 65535; affirm U32::toInt(j) = 4294967295; return a.toInt() + b.toInt() + c.toInt() + d.toInt() + e.toInt() + f.toInt() + g.toInt() + h.toInt() + i.toInt() + (j.toInt() - 4294967295);" "65532")
                , testCase "out-of-range boundaries are refused for every word type" (firstFailure
                    [ named "Byte below" (rejected "return Byte::from(0 - 1).toInt();" "Could not prove")
                    , named "Byte above" (rejected "return Byte::from(256).toInt();" "Could not prove")
                    , named "I8 below" (rejected "return I8::from(0 - 129).toInt();" "Could not prove")
                    , named "I8 above" (rejected "return I8::from(128).toInt();" "Could not prove")
                    , named "I16 below" (rejected "return I16::from(0 - 32769).toInt();" "Could not prove")
                    , named "I16 above" (rejected "return I16::from(32768).toInt();" "Could not prove")
                    , named "I32 below" (rejected "return I32::from(0 - 2147483649).toInt();" "Could not prove")
                    , named "I32 above" (rejected "return I32::from(2147483648).toInt();" "Could not prove")
                    , named "U16 below" (rejected "return U16::from(0 - 1).toInt();" "Could not prove")
                    , named "U16 above" (rejected "return U16::from(65536).toInt();" "Could not prove")
                    , named "U32 below" (rejected "return U32::from(0 - 1).toInt();" "Could not prove")
                    , named "U32 above" (rejected "return U32::from(4294967296).toInt();" "Could not prove")
                    ])
                , testCase "the validator knows every fixed-width integer's range without a contract" (firstFailure
                    [ named "I8 parameter" (valid "fn f(x: I8) -> Int [{ }] [{ affirm return >= 0 - 128; affirm return < 128; }] { return x.toInt(); }; return f(I8::from(0));")
                    , named "I8 bound not tighter" (rejected "fn f(x: I8) -> Int [{ }] [{ affirm return < 127; }] { return x.toInt(); }; return f(I8::from(0));" "Could not prove")
                    , named "I32 parameter" (valid "fn f(x: I32) -> Int [{ }] [{ affirm return >= 0 - 2147483648; affirm return < 2147483648; }] { return x.toInt(); }; return f(I32::from(0));")
                    , named "U16 field" (valid "struct H { k: U16 }; fn f(h: H) -> Int [{ }] [{ affirm return >= 0; affirm return <= 65535; }] { return h.k.toInt(); }; return f(H { k: U16::from(7) });")
                    , named "U32 list element" (valid "xs = push([], U32::from(9)); x = get(xs, 0); affirm U32::toInt(x) >= 0; affirm U32::toInt(x) < 4294967296; return 0;")
                    ])
                , testCase "direct and indirect calls obey the same ordinary contract" (firstFailure
                    [ named "contracted indirect toByte" (runs "fn apply(f: fn(x: Int) -> Byte [{ affirm x >= 0; affirm x < 256; }] [{ }], v: Int) -> Byte [{ affirm v >= 0; affirm v < 256; }] [{ }] { return f(v); }; return toInt(apply(toByte, 42));" "42")
                    , named "contracted indirect Byte::from" (runs "fn apply(f: fn(x: Int) -> Byte [{ affirm x >= 0; affirm x < 256; }] [{ }], v: Int) -> Byte [{ affirm v >= 0; affirm v < 256; }] [{ }] { return f(v); }; return toInt(apply(Byte::from, 7));" "7")
                    , named "contracted indirect I8::from" (runs "fn apply(f: fn(x: Int) -> I8 [{ affirm x >= 0 - 128; affirm x < 128; }] [{ }], v: Int) -> I8 [{ affirm v >= 0 - 128; affirm v < 128; }] [{ }] { return f(v); }; return apply(I8::from, 0 - 9).toInt();" "-9")
                    , named "indirect widen functions" (runs "f = toInt; g = I8::toInt; h = U32::toInt; return f(toByte(10)) + g(I8::from(0 - 3)) + h(U32::from(5));" "12")
                    , named "uncontracted indirect toByte refused" (rejected "f = toByte; return toInt(f(256));" "Could not prove")
                    , named "uncontracted indirect I8::from refused" (rejected "f = I8::from; return f(128).toInt();" "Could not prove")
                    , named "contracted indirect call still checks caller range" (rejected "fn apply(f: fn(x: Int) -> I8 [{ affirm x >= 0 - 128; affirm x < 128; }] [{ }], v: Int) -> I8 [{ affirm v >= 0 - 128; affirm v < 128; }] [{ }] { return f(v); }; return apply(I8::from, 128).toInt();" "Could not prove")
                    ])
                , testCase "ordinary wrappers with invalid contracts or wrong bodies fail validation" (firstFailure
                    [ named "weak precondition on narrowI8" (rejected "fn bad(x: Int) -> I8 [{ affirm x >= 0 - 129; affirm x < 128; }] [{ }] { return intrinsic::narrowI8(x); }; return bad(0).toInt();" "Could not prove")
                    , named "wrong body against postcondition" (rejected "fn bad(x: Int) -> Byte [{ affirm x >= 0; affirm x < 256; }] [{ affirm return = intrinsic::narrowU8(x); }] { return intrinsic::narrowU8(0); }; return toInt(bad(5));" "Could not prove")
                    ])
                ]
            , TestList
                "explicit intrinsic floor (REQ-006)"
                [ testCase "invalid intrinsic types, arity, value use, and proof ranges fail" (firstFailure
                    [ named "widenU8 rejects I8" (rejected "x = I8::from(1); return intrinsic::widenU8(x);" "expected Byte, got I8")
                    , named "widenI8 rejects Byte" (rejected "b = toByte(1); return intrinsic::widenI8(b);" "expected I8, got Byte")
                    , named "toInt rejects I32 (no per-name signature dispatch)" (rejected "x = I32::from(1); return toInt(x);" "expected Byte, got I32")
                    , named "narrowU8 rejects Bool" (rejected "return toInt(intrinsic::narrowU8(true));" "expected Int, got Bool")
                    , named "narrowI8 wrong arity (0)" (rejected "return intrinsic::narrowI8().toInt();" "takes 1 arguments, got 0")
                    , named "narrowI8 wrong arity (2)" (rejected "return intrinsic::narrowI8(1, 2).toInt();" "takes 1 arguments, got 2")
                    , named "widenU8 wrong arity (0)" (rejected "return intrinsic::widenU8();" "takes 1 arguments, got 0")
                    , named "intrinsic cannot be used as a first-class value" (rejected "f = intrinsic::narrowU8; return 0;" "machine intrinsic")
                    , named "out-of-range narrow intrinsic in proof fails" (rejected "b = toByte(1); affirm intrinsic::narrowU8(256) = b; return 0;" "Could not prove")
                    , named "out-of-range narrow intrinsic at runtime fails" (rejected "x = intrinsic::narrowU16(65536); return x.toInt();" "Could not prove")
                    ])
                , TestCase "byte/word intrinsics lower directly to LLVM with no external helper calls" $
                    case ownedSource "fn round(x: Int) -> Int [{ affirm x >= 0; affirm x < 256; }] [{ affirm return = x; }] { b = toByte(x); w = I16::from(toInt(b)); return w.toInt(); }; return round(42);" of
                        Error err -> pure (Just ("compile failed: " ++ err))
                        Ok owned -> do
                            emitted <- llvmOfOwned owned
                            pure $ case emitted of
                                Error err -> Just ("emit llvm failed: " ++ err)
                                Ok ir ->
                                    let wordFns = filter (\l -> any (`isInfixOf` l) ["fn.std$word$word$toByte", "fn.std$word$word$toInt", "fn.<I16>::from", "fn.<I16>::toInt"]) (lines ir)
                                        badHelpers = filter (\l -> "call " `isInfixOf` l && any (`isInfixOf` l) ["tersus_toByte", "tersus_fromByte", "tersus_narrow", "tersus_widen"]) (lines ir)
                                     in testAssertTrue (not (null wordFns) && null badHelpers)
                ]
            ]
