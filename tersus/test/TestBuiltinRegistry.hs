module TestBuiltinRegistry (testBuiltinRegistry) where

import Data.List (sort)
import System.Exit (ExitCode (..))

import AstData (BuiltinRecord (..), NameSpace (..), SigScheme (..), fixedBuiltins, readBuiltinTable)
import Native (runCommandWithInputFull)
import Seed (cachedFrontendSeed)
import Syntax (FunctBody (..), Value (..))
import TestHarness
import Types (BuiltinFunct (..), Rel (..), ghostBuiltin, readsWorld)
import Utils (Result (..))

wordSpecs :: [(Bool, Integer)]
wordSpecs = [(False, 8), (True, 8), (True, 16), (True, 32), (False, 16), (False, 32)]

expectedBuiltins :: [BuiltinFunct]
expectedBuiltins =
    map snd fixedBuiltins
        ++ [ToWord s bits | (s, bits) <- wordSpecs]
        ++ [FromWord s bits | (s, bits) <- wordSpecs]
        ++ map Rel [Eq, NotEq, Lt, Gt, LtEq, GtEq]

loadBuiltins :: IO (Result [BuiltinRecord] String)
loadBuiltins = do
    seed <- cachedFrontendSeed
    case seed of
        Error e -> pure (Error e)
        Ok f0 -> do
            (code, out, err) <- runCommandWithInputFull f0 ["builtins"] ""
            pure $ case code of
                ExitSuccess | null err -> readBuiltinTable out
                _ -> Error ("frontend builtins mode failed: " ++ show code ++ ": " ++ err)

withBuiltins :: ([BuiltinRecord] -> TestResult) -> IO TestResult
withBuiltins check = do
    res <- loadBuiltins
    pure $ case res of
        Error e -> Just e
        Ok records -> check records

testBuiltinRegistry :: Test
testBuiltinRegistry =
    TestList
        "testBuiltinRegistry"
        [ TestCase "Tersus builtin table covers every non-dynamic builtin exactly once" $
            withBuiltins $ \records ->
                testAssertEq (sort (map brBuiltin records)) (sort expectedBuiltins)
        , TestCase "every builtin value carries its own constructor" $
            withBuiltins $ \records ->
                testAssertTrue (all carries records)
        , TestCase "the standard context exposes the 29 expected StdName bindings" $
            withBuiltins $ \records ->
                let stds = sort [n | r <- records, (StdName, n) <- brSurface r]
                    expected = sort
                        [ "size", "first", "last", "get", "push", "pop", "set"
                        , "+", "-", "*", "/", "%", "array"
                        , "writeByte", "writeError", "readByte", "argCount", "argByte"
                        , "pathByte", "fileLoad", "fileByte", "storeByte", "fileStore"
                        , "=", "!=", "<", ">", "<=", ">="
                        ]
                 in testAssertEq stds expected
        , TestCase "migrated byte/word APIs have no StdName or PointerName entries (REQ-005 deletion audit)" $
            withBuiltins $ \records ->
                let stds = [n | r <- records, (StdName, n) <- brSurface r]
                    ptrs = [n | r <- records, (PointerName, n) <- brSurface r]
                 in testAssertTrue
                        ( all (`notElem` stds) ["toByte", "toInt"]
                            && all (`notElem` ptrs) ["I8::from", "I16::from", "I32::from", "U16::from", "U32::from", "Byte::from"]
                        )
        , TestCase "narrow/widen machine intrinsics cover all six word types via IntrinsicName" $
            withBuiltins $ \records ->
                let intrinsics = [(n, brBuiltin r) | r <- records, (IntrinsicName, n) <- brSurface r]
                    expectedNarrow =
                        [ ("intrinsic::narrowU8", ToWord False 8)
                        , ("intrinsic::narrowI8", ToWord True 8)
                        , ("intrinsic::narrowI16", ToWord True 16)
                        , ("intrinsic::narrowI32", ToWord True 32)
                        , ("intrinsic::narrowU16", ToWord False 16)
                        , ("intrinsic::narrowU32", ToWord False 32)
                        ]
                    expectedWiden =
                        [ ("intrinsic::widenU8", FromWord False 8)
                        , ("intrinsic::widenI8", FromWord True 8)
                        , ("intrinsic::widenI16", FromWord True 16)
                        , ("intrinsic::widenI32", FromWord True 32)
                        , ("intrinsic::widenU16", FromWord False 16)
                        , ("intrinsic::widenU32", FromWord False 32)
                        ]
                 in testAssertTrue
                        ( all (\(n, b) -> lookup n intrinsics == Just b && not (readsWorld b) && not (ghostBuiltin b)) (expectedNarrow ++ expectedWiden)
                            && all (\r -> case brScheme r of SigDynamic -> False; _ -> True) records
                        )
        , TestCase "Phase 6 machine and kernel ABI intrinsics are typed IntrinsicName entries with expected effects" $
            withBuiltins $ \records ->
                let intrinsics = [(n, brBuiltin r) | r <- records, (IntrinsicName, n) <- brSurface r]
                    pureBits =
                        [ ("intrinsic::bitAnd", BitAnd)
                        , ("intrinsic::bitOr", BitOr)
                        , ("intrinsic::bitXor", BitXor)
                        , ("intrinsic::shl", Shl)
                        , ("intrinsic::lshr", Lshr)
                        ]
                    worldSys =
                        [ ("intrinsic::syscall0", Syscall0)
                        , ("intrinsic::syscall1", Syscall1)
                        , ("intrinsic::syscall2", Syscall2)
                        , ("intrinsic::syscall3", Syscall3)
                        , ("intrinsic::syscall4", Syscall4)
                        , ("intrinsic::syscall5", Syscall5)
                        , ("intrinsic::syscall6", Syscall6)
                        , ("intrinsic::runtimeState", RuntimeState)
                        , ("intrinsic::rawLoadInt", RawLoadInt)
                        , ("intrinsic::rawStoreInt", RawStoreInt)
                        , ("intrinsic::rawLoadByte", RawLoadByte)
                        , ("intrinsic::rawStoreByte", RawStoreByte)
                        , ("intrinsic::atomicLoad32", AtomicLoad32)
                        , ("intrinsic::atomicStore32", AtomicStore32)
                        , ("intrinsic::atomicRmw32", AtomicRmw32)
                        , ("intrinsic::atomicCmpXchg32", AtomicCmpXchg32)
                        , ("intrinsic::atomicLoad64", AtomicLoad64)
                        , ("intrinsic::atomicStore64", AtomicStore64)
                        , ("intrinsic::atomicRmw64", AtomicRmw64)
                        , ("intrinsic::atomicCmpXchg64", AtomicCmpXchg64)
                        , ("intrinsic::atomicFence", AtomicFence)
                        , ("intrinsic::spinHint", SpinHint)
                        ]
                 in testAssertTrue
                        ( all (\(n, b) -> lookup n intrinsics == Just b && not (readsWorld b)) pureBits
                            && all (\(n, b) -> lookup n intrinsics == Just b && readsWorld b) worldSys
                        )
        ]
  where
    carries r = case brValue r of
        VFunct _ _ _ (BuiltinFunct b') _ -> b' == brBuiltin r
        _ -> False
