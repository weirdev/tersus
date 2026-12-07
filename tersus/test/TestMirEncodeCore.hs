module TestMirEncodeCore (testMirEncodeCore) where

import Control.Concurrent.MVar (MVar, newMVar)
import qualified Data.ByteString.Char8 as BS
import Data.Char (toLower)
import Data.List (isInfixOf, isPrefixOf)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import System.Exit (ExitCode (..))
import System.IO.Unsafe (unsafePerformIO)

import AstData (BuiltinRecord (..), readBuiltinTable, readParsed)
import Bootstrap (cachedSeed, compilerSnapshotHash, llvmOfOwned)
import Compile (lowerSource)
import DataCodec (quote)
import EmitterProvenance (emitterSourcesMatch)
import FieldPaths (fieldPaths)
import qualified Mir as M
import MirData (readCheckedLowered)
import MirEval (MirValue (..))
import MirHousekeeping (emitterForIdentity, emitterIdentity, eraseGhosts, ownedToolWith, toolProgram, validationEntry)
import MirPass
    ( parseValidationEncodeResponse
    , parseValidationEncodeResponseBytes
    , parseValidationNoteResponse
    , programData
    , runValidationEncodePassBytesWith
    , runValidationEncodePassWith
    , runValidationNotePassWith
    , validationEncodeRequest
    , validationMonoEncodeRequest
    , validationMonoNoteRequest
    , validationNoteRequest
    )
import Native (buildExecutableFast, cachedProgram, runCommandWithInputFull, runWithInputFull, runtimeIdentity)
import Pipeline (compileSource, validatedSource)
import Pretty (renderExpression, renderType, renderVarProof)
import Seed (cachedFrontendSeed)
import SelfHostedMir (Verdict (..), deserializeWireFunction, validateMirSubset, validationView, verdictProved)
import StdLib (builtinFunct)
import qualified Syntax as S
import TestHarness
import TestMirReader (programExecutable)
import TestNative (clangAvailable)
import Types (Type (..))
import qualified Types as T
import Utils
import ValidatorNative (validateCompiled)

testMirEncodeCore :: Test
testMirEncodeCore = TestList "testMirEncodeCore"
    [ TestCase "wire serializer, constant-term allocation, and wire deserializer round-trip cleanly" wireFormatAndDeserialize
    , TestCase "fieldPaths matches Haskell FieldPaths across nested structs, enums, and containers" fieldPathsParity
    , TestCase "static analyses summarize loops, borrows, conversions, and indirect cycles" analysisParity
    , TestCase "tracked borrows prune mixed assignments and transitive dependencies" (trackedBorrowCheck "assignments")
    , TestCase "tracked call results follow only copied arguments of direct identity callees" (trackedBorrowCheck "calls")
    , TestCase "alias escapes preserve lender operands, slot types, and ordered duplicate paths" (aliasEffectsCheck "leaks")
    , TestCase "alias writes and calls conservatively invalidate held values in order" (aliasEffectsCheck "main")
    , TestCase "local liveness follows sparse numeric CFG edges and kills call destinations" (localLivenessParity "cfg")
    , TestCase "local liveness includes Peek, indexed reference and TakeField reads" (localLivenessParity "main")
    , TestCase "held parameters preserve ordered leaves, successful empty results, and refusals" heldParamsCheck
    , TestCase "literal list lengths and local reference leaves match decoded MIR3" localReferenceLeavesCheck
    , TestCase "candidate input refusals and unstable index locals match decoded MIR3" candidateInputsCheck
    , TestCase "world and input readers cover Phase 6 ops, dispatch stubs, and transitive closure" worldReadersCheck
    , TestCase "validation liveness observes ghost uses, loop invariants and return outputs" validationLivenessCheck
    , TestCase "all pointer builtin specs preserve parameter and clause order" builtinSpecParity
    , TestCase "proof rendering and obligation notes match Pretty.hs and note semantics" prettyProofNotesCheck
    , TestCase "program-level encoder produces valid deserializable wire outputs across structs, enums, loops, refs, calls, witnesses, rules, and main" encodeProgramMultiTest
    , TestCase "program-level encoder enforces refusal order and exact messages" encodeProgramRefusalTest
    , TestCase "obligation-note probe reports assertions, casts, first renote, loop invariants, and measures" obligationNoteTest
    , TestCase "validation encode and note request builders and response parsers handle OK, ERR, NOTE, NONE, escapes, and malformed replies" validationPassProtocolParity
    , TestCase "emitter validation-encode and validation-note passes work across non-mono, mono, refusals, notes, worker framing, and compiled/interpreted validation" emitterValidationPassTest
    ]

{-# NOINLINE probeExecutable #-}
probeExecutable :: MVar (Maybe FilePath)
probeExecutable = unsafePerformIO (newMVar Nothing)

withProbe :: (FilePath -> IO TestResult) -> IO TestResult
withProbe run = do
    available <- clangAvailable
    if not available then pure Nothing else do
        built <- memoizedTestExecutable probeExecutable buildProbe
        case built of
            Error e -> pure (Just ("mir-encode-probe: " ++ e))
            Ok exe -> run exe

buildProbe :: IO (Result FilePath String)
buildProbe = do
    same <- emitterSourcesMatch
    if not same then programExecutable entry "mir-encode-probe" else do
        key <- nativeCacheKey ["bootstrap-owned", entry, compilerSnapshotHash, runtimeIdentity]
        case key of
            Error e -> pure (Error e)
            Ok complete -> cachedProgram "test-mir-encode-probe" complete "the test mir-encode-probe" $ \output -> do
                seed <- cachedSeed
                owned <- case seed of Error e -> pure (Error e); Ok emitter -> ownedToolWith emitter entry
                ir <- case owned of Error e -> pure (Error e); Ok program -> llvmOfOwned program
                case ir of Error e -> pure (Error e); Ok text -> buildExecutableFast [] output text
  where
    entry = "lib/mir/mir_encode_probe/mir_encode_probe.tersus"

orElse :: TestResult -> TestResult -> TestResult
orElse Nothing other = other
orElse failure _ = failure

setInt :: Int -> Integer -> M.Statement
setInt d n = M.Assign (M.Local d) (M.Use (M.Const (M.CInt n)))

scalarFixture :: (String -> String) -> M.Program -> Result (String, M.Program) String
scalarFixture modifyWire p = programData p `bindResult` \raw ->
    let input = modifyWire raw
    in mapResult (\decoded -> (input, M.lowProgram decoded)) (readCheckedLowered input)

serializeWireValue :: MirValue -> Either String ShowS
serializeWireValue value = case value of
    MInt n -> Right (showString "i " . shows n . showChar ' ')
    MBool b -> Right (showString (if b then "b 1 " else "b 0 "))
    MList values -> do
        parts <- mapM serializeWireValue values
        Right (showString "l " . shows (length values) . showChar ' ' . foldr (.) id parts)
    MData name fields -> do
        parts <- mapM (serializeWireValue . snd) fields
        Right (showString "d n " . shows (length name) . showChar ' ' . showString name . showChar ' ' . shows (length fields) . showChar ' ' . foldr (.) id parts)
    other -> Left ("unsupported MirValue in test wire serializer: " ++ show other)

serializeWireFunction :: (MirValue, MirValue, Integer) -> Either String String
serializeWireFunction (blocks, initial, entry) = do
    stateText <- serializeWireValue initial
    blocksText <- serializeWireValue blocks
    pure (shows entry . showChar '\n' . stateText . blocksText $ "")

wireFormatAndDeserialize :: IO TestResult
wireFormatAndDeserialize = withProbe $ \exe -> do
    r <- runWithInputFull exe "wire-test\nunused\n"
    let app i f args = MData "ApplicationTerm" [("id", MInt i), ("function", MInt f), ("arguments", MList (map MInt args))]
        ct i k v = MData "ConstantTerm" [("id", MInt i), ("kind", MInt k), ("value", MInt v)]
        expectedCtx = MData "ValidatorContext"
            [ ("equalities", MList [])
            , ("applications", MList
                [ app 1 (-14) [3, 5]
                , app 0 (-14) [3, 4]
                , app 3 (-12) [0, 1]
                , app 2 (-13) [3]
                ])
            , ("constants", MList
                [ ct 5 0 1
                , ct 4 0 0
                , ct 2 0 2
                , ct 1 1 1
                , ct 0 0 10
                ])
            , ("orders", MList [])
            , ("different", MList [])
            , ("variants", MList [])
            , ("fieldFunctions", MList [])
            , ("constructorFunctions", MList [])
            , ("constructorFields", MList [])
            , ("differences", MList [])
            ]
        sampleState = MData "ExecutionState"
            [ ("context", expectedCtx)
            , ("locals", MData "HashMap" [("buckets", MList [MList [MData "Entry" [("key", MInt 1), ("value", MInt (-9223372036854775808))]]]), ("count", MInt 1)])
            , ("templates", MList [])
            , ("floor", MInt (-42))
            ]
        sampleBlocks = MList
            [ MData "ExecutionBlock"
                [ ("id", MInt 0)
                , ("steps", MList
                    [ MData "ExecutionStep::Assign" [("local", MInt 1), ("value", MData "ValueRef::Term" [("term", MInt 0)])]
                    , MData "ExecutionStep::Check" [("relation", MInt 0), ("left", MData "ValueRef::Local" [("local", MInt 1)]), ("right", MData "ValueRef::Term" [("term", MInt 0)])]
                    ])
                , ("end", MData "ExecutionEnd::Done" [])
                ]
            ]
        roundTripCheck = case serializeWireFunction (sampleBlocks, sampleState, -1) of
            Left e -> Just e
            Right wire -> testAssertEq (deserializeWireFunction (BS.pack wire)) (Right (sampleBlocks, sampleState, -1))
        malformedChecks = foldr orElse Nothing
            [ assertLeft (deserializeWireFunction (BS.pack "0"))
            , assertLeft (deserializeWireFunction (BS.pack "0\nd n 7 Unknown 0 l 0 "))
            , assertLeft (deserializeWireFunction (BS.pack "0\nd n 14 ExecutionState 3 i 0 i 0 i 0 l 0 "))
            , assertLeft (deserializeWireFunction (BS.pack "0\nb 2 l 0 "))
            , assertLeft (deserializeWireFunction (BS.pack "0\ni 1 l 0 trailing"))
            ]
    pure $ case serializeWireValue expectedCtx of
        Left e -> Just e
        Right buildWire ->
            let expectedWire = buildWire ""
             in testAssertEq r (ExitSuccess, "3\n" ++ expectedWire ++ "\n", "")
                    `orElse` roundTripCheck
                    `orElse` malformedChecks
  where
    assertLeft (Left _) = Nothing
    assertLeft (Right v) = Just ("expected deserializeWireFunction refusal, got Right " ++ show v)

fieldPathsParity :: IO TestResult
fieldPathsParity = withProbe $ \exe -> do
    let src = unlines
            [ "struct Leaf { a: Int, b: Bool };"
            , "struct Node { left: Leaf, right: Int };"
            , "n = Node { left: Leaf { a: 1, b: true }, right: 2 };"
            , "return n.left.a + n.right;"
            ]
    case validatedSource src of
        Error e -> pure (Just e)
        Ok prog -> case programData prog of
            Error e -> pure (Just e)
            Ok mir3 -> do
                r1 <- runWithInputFull exe ("fieldpaths int named \"Node\" 0\n" ++ mir3)
                r2 <- runWithInputFull exe ("fieldpaths bool named \"Node\" 0\n" ++ mir3)
                let h1 = fieldPaths (M.progStorage prog) True (M.progTypes prog) TInt (TNamed "Node" [])
                    h2 = fieldPaths (M.progStorage prog) True (M.progTypes prog) TBool (TNamed "Node" [])
                    fmt Nothing = "NONE\n"
                    fmt (Just ps) = "OK " ++ show (length ps) ++ "\n"
                        ++ unlines [concat [o ++ "." ++ f ++ ";" | (o, f) <- p] | p <- ps]
                pure $ testAssertEq r1 (ExitSuccess, fmt h1, "")
                    `orElse` testAssertEq r2 (ExitSuccess, fmt h2, "")

analysisParity :: IO TestResult
analysisParity = withProbe $ \exe -> do
    let loopBorrowSrc = unlines
            [ "fn addOne(x: &mut Int) -> Int ~ { *x = *x + 1; return *x; };"
            , "n = 0; i = 0;"
            , "while i < 3 ~ { r = &mut n; addOne(r); i = i + 1; };"
            , "return n;"
            ]
        indirectCycleSrc = unlines
            [ "fn f(g: fn(Int) -> Int, x: Int) -> Int { return g(x); };"
            , "fn h(x: Int) -> Int { return f(h, x); };"
            , "return h(1);"
            ]
    r1 <- case compileSource loopBorrowSrc `bindResult` programData of
        Error e -> pure (Just e)
        Ok mir3 -> do
            res <- runWithInputFull exe ("summary\n" ++ mir3)
            pure $ case res of
                (ExitSuccess, out, "")
                    | "CONVS 0\n" `isInfixOf` out && "FN main " `isInfixOf` out && "loops=1" `isInfixOf` out && "borrows=1" `isInfixOf` out -> Nothing
                other -> Just ("unexpected loop/borrow summary: " ++ show other)
    r2 <- case validatedSource indirectCycleSrc of
        Error e -> pure (if "recursion" `isInfixOf` e then Nothing else Just e)
        Ok prog -> case programData prog of
            Error e -> pure (Just e)
            Ok mir3 -> do
                res <- runWithInputFull exe ("summary\n" ++ mir3)
                pure $ case res of
                    (ExitSuccess, out, "") | "CYCLE " `isInfixOf` out -> Nothing
                    other -> Just ("expected indirect cycle detection, got: " ++ show other)
    pure (r1 `orElse` r2)

trackedBorrowCheck :: String -> IO TestResult
trackedBorrowCheck name = withProbe $ \exe -> case trackedBorrowFixture name of
    Error e -> pure (Just e)
    Ok (input, expected) -> do
        actual <- runWithInputFull exe ("tracked-borrows " ++ name ++ "\n" ++ input)
        pure (testAssertEq actual (ExitSuccess, expected, ""))

trackedBorrowFixture :: String -> Result (String, String) String
trackedBorrowFixture name = scalarFixture id program `bindResult` \(input, decoded) ->
    let expected = Map.fromList [(l d, (l root, path)) | (d, root, path) <- survivors]
        projected = mainFn { M.fnBlocks = Map.singleton (bb 0) (M.BasicBlock
            [M.Assign d (M.Borrow root path False) | (d, (root, path)) <- Map.toAscList expected] M.Return) }
    in mapResult (\wire -> (input, unlines (filter ("assign " `isPrefixOf`) (lines wire))))
        (programData (decoded { M.progFunctions = Map.empty, M.progMain = projected }))
  where
    l = M.Local
    bb = M.BlockId
    copy = M.Copy . l
    move = M.Move . l
    set d = M.Assign (l d)
    pathToItem = [M.RefField "Pair" "items", M.RefIndex (copy 2)]
    loan = M.Borrow (l 1) pathToItem False
    seeded ds = [set d loan | d <- ds]
    localDecl ty = M.LocalDecl ty Nothing
    pair = TNamed "Pair" []
    ref = TRef TInt
    locals = Map.fromList ([(l i, localDecl ref) | i <- [3..30]] ++
        [(l 0, localDecl TInt), (l 1, localDecl pair), (l 2, localDecl TInt),
         (l 21, localDecl (TRef pair)), (l 31, localDecl (TFn [ref] ref))])
    fn n params ty ds blocks = M.Function n params (Just ty) ds (Map.fromList (zip (map bb [0..]) blocks)) [] [] [] [] [] M.emptySpec
    mainFn = fn "main" [] TInt locals [M.BasicBlock [setInt 0 0] M.Return]
    statements = fn "assignments" [l 4] TInt locals
        [ M.BasicBlock
            (seeded [10, 4, 11, 13, 15, 17, 19] ++
                [ set 3 (M.Use (copy 10)), set 20 (M.Use (move 3)), set 8 (M.Borrow (l 10) [] True)
                , set 5 (M.Use (copy 4)), set 6 (M.Use (copy 5))
                , M.Peek (l 11) loan, set 12 (M.Use (copy 11))
                , set 13 (M.CopyOf (copy 10)), set 14 (M.Use (copy 13))
                , set 15 (M.Use (copy 30)), set 16 (M.Use (copy 15))
                , set 17 (M.Borrow (l 2) [] False), set 18 (M.Use (copy 17))
                , set 19 (M.Use (copy 22)), set 22 (M.Use (copy 19))
                ]) M.Return
        ]
    calls = fn "calls" [] TInt locals
        [ M.BasicBlock (seeded [10, 4, 5, 6, 7, 8, 9] ++ [set 21 (M.Borrow (l 1) [] False)]) (direct "identity" (copy 10) 3 1)
        , M.BasicBlock [] (direct "identity" (move 10) 4 2)
        , M.BasicBlock [] (direct "missing" (copy 10) 5 3)
        , M.BasicBlock [] (M.Call (copy 31) [copy 10] (l 6) (bb 4))
        , M.BasicBlock [] (direct "fieldResult" (copy 21) 7 5)
        , M.BasicBlock [] (direct "wrongOrigin" (copy 10) 8 6)
        , M.BasicBlock [] (direct "identity" (copy 4) 9 7)
        , M.BasicBlock [] M.Return
        ]
    direct calleeName arg d b = M.Call (M.Const (M.CFn calleeName)) [M.Const (M.CInt 0), arg] (l d) (bb b)
    callee n ty origins = (fn n [l 7, l 4] ref (Map.fromList
        [(l 0, localDecl ref), (l 7, M.LocalDecl TInt (Just "n")), (l 4, M.LocalDecl ty (Just "r"))])
        [M.BasicBlock [] M.Return]) { M.fnFrom = origins, M.fnSpec = M.emptySpec { M.specFrom = ["r"] } }
    functions = [statements, calls, callee "identity" ref [l 4], callee "fieldResult" (TRef pair) [l 4], callee "wrongOrigin" ref [l 7]]
    program = M.Program (Map.singleton "Pair" (M.StructDecl [("items", TArrayOf TInt (T.SizeConst 2)), ("value", TInt)]))
        (Map.fromList [(M.fnName f, f) | f <- functions]) mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing
    survivors = case name of
        "assignments" -> [(8, 10, [])] ++ [(d, 1, pathToItem) | d <- [3, 10, 19, 20, 22]]
        _ -> (21, 1, []) : [(d, 1, pathToItem) | d <- [3, 10]]

aliasEffectsCheck :: String -> IO TestResult
aliasEffectsCheck name = withProbe $ \exe -> case scalarFixture id aliasEffectsProgram of
    Error e -> pure (Just e)
    Ok (input, _) -> do
        (code, out, err) <- runWithInputFull exe ("alias-effects " ++ name ++ "\n" ++ input)
        let rows = lines out
            checks = if name == "main"
                then ["escaped 7 8 30 40", "unplaced 7 27 29 30", "ref-roots 27 30", "holders 26 27 29",
                      "call 0", "call 2 40 7 27 29 30 8", "call 10", "call 20 7 8 27 29 30 40", "call 30", "call 40 7 8 27 29 30 40", "call 50",
                      "target 31 30 0 0", "reach 31 30 7 8 27 29 40", "reach 7 7 27 29 30"]
                else ["escaped 1 3 4 5", "holders 22 23 25 26", "unplaced 23 24 25 26", "ref-roots 23",
                      "path 1 3 field \"Owner\" \"items\" index copy 2 field \"Leaf\" \"value\"",
                      "stale 1 23 24 25 26", "target 12 1 1 2 field \"Owner\" \"items\" index copy 2"]
            missing = filter (`notElem` rows) checks
        pure $ testAssertEq (code, err) (ExitSuccess, "")
            `orElse` (if null missing then Nothing else Just ("missing alias summary rows: " ++ show missing ++ " in " ++ show rows))

aliasEffectsProgram :: M.Program
aliasEffectsProgram = M.Program types functions mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing
  where
    l = M.Local
    b = M.BlockId
    copy = M.Copy . l
    move = M.Move . l
    int = M.Const . M.CInt
    set = M.Assign . l
    ref = TMutRef TInt
    shared = TRef TInt
    owner = TNamed "Owner" []
    leaf = TNamed "Leaf" []
    arr = TArrayOf leaf (T.SizeConst 2)
    types = Map.fromList [("Owner", M.StructDecl [("items", arr)]), ("Leaf", M.StructDecl [("value", TInt)])]
    locals ds = Map.fromList [(l n, M.LocalDecl ty Nothing) | (n, ty) <- ds]
    fn name params ds blocks = M.Function name (map l params) (Just TInt) ds
        (Map.fromList [(b n, M.BasicBlock ss term) | (n, ss, term) <- blocks]) [] [] [] [] [] M.emptySpec
    field = M.RefField "Owner" "items"
    index = M.RefIndex (copy 2)
    loan dest root steps = set dest (M.Borrow (l root) steps True)
    direct name args next = M.Call (M.Const (M.CFn name)) args (l 0) (b next)
    through root steps = M.AssignRef (l root) steps
    leaks = fn "leaks" [] (locals ([(n, TInt) | n <- [0, 2, 3, 4, 5, 6, 7]] ++
            [(1, owner), (11, TMutRef arr), (12, TMutRef leaf), (22, TBlock ref), (23, TMutRef (TBlock ref)),
             (24, shared), (25, TNamed "UnknownHolder" []), (26, TNamed "List" [T.ArgType TInt])] ++ [(n, ref) | n <- [13..17]]))
        [ (0, [loan 11 1 [field], loan 12 11 [index]] ++ [loan d r [] | (d, r) <- zip [13..17] [3..7]] ++
              [loan 24 12 [M.RefField "Leaf" "value"], set 24 (M.CopyOf (copy 12)),
               set 22 (M.ListOp M.AddrWrite [int 0, int 1, move 13, copy 22]),
               through 23 [M.RefIndex (copy 16)] (M.MakeList [copy 11, move 12]),
               M.Peek (l 22) (M.Borrow (l 6) [M.RefIndex (copy 14)] False),
               through 23 [] (M.Borrow (l 6) [M.RefIndex (move 15)] True),
               set 25 (M.PackClosure (copy 12) "sink"), set 25 (M.MakeData "Leaf" [("value", move 12)]),
               set 25 (M.MakeBox (copy 11)), set 25 (M.Unbox (move 11)), set 25 (M.Unsize (copy 11)),
               set 25 (M.AsVariant (copy 11) "Choice::Yes"), set 22 (M.Use (copy 12)),
               set 0 (M.MakeBox (copy 17)), through 7 [] (M.Use (copy 17)),
               set 25 (M.Deref (copy 17)), set 25 (M.ReadField (copy 17) "Leaf" "value"),
               set 25 (M.BinaryOp M.Add (copy 17) (move 17)), set 25 (M.IsVariant (copy 17) "Choice::Yes"),
               set 25 (M.TakeField (l 17) "Leaf" "value")], direct "sink" [copy 12, move 11] 8)
        , (8, [set 22 (M.MakeList [copy 12, move 11])], M.Return)
        ]
    mainFn = (fn "main" [7] (locals [(0, TInt), (7, ref), (8, TInt), (26, TBlock ref),
            (27, TMutRef (TBlock ref)), (28, TBlock shared), (29, TRef (TBlock ref)),
            (30, ref), (31, ref), (40, owner), (41, TMutRef arr), (42, TMutRef leaf), (44, ref),
            (98, TFn [TBlock ref] TInt)])
        [ (0, [loan 41 40 [field], loan 42 41 [M.RefIndex (int 1)], loan 44 8 [], loan 31 30 []],
              direct "builtin::writes" [copy 42, move 26] 2)
        , (2, [], direct "writes" [copy 41, move 31, copy 44, int 0, copy 26] 10)
        , (10, [], direct "missing" [move 7, copy 26] 20)
        , (20, [], M.Call (copy 98) [move 26] (l 0) (b 30))
        , (30, [], direct "sink" [copy 28] 40)
        , (40, [], direct "sink" [move 29] 50)
        , (50, [], direct "main" [copy 26] 60)
        , (60, [], M.Return)
        ]) { M.fnMutBorrowed = [l 7] }
    writes n = (fn n [1..5]
        (Map.fromList [(l i, M.LocalDecl ref pname) | (i, pname) <- zip [0..] (Nothing : Nothing : map Just ["p", "q", "r", "s"])])
        [(0, [], M.Return)]) { M.fnSpec = M.emptySpec { M.specMutParams = ["s", "q", "p", "r"] } }
    fs = [leaks, writes "writes", writes "builtin::writes", fn "sink" [] (locals [(0, TInt)]) [(0, [], M.Return)]]
    functions = Map.fromList [(M.fnName f, f) | f <- fs]

localLivenessParity :: String -> IO TestResult
localLivenessParity name = withProbe $ \exe -> case localLivenessFixture name of
    Error e -> pure (Just e)
    Ok (input, expected) -> do
        actual <- runWithInputFull exe ("local-liveness " ++ name ++ "\n" ++ input)
        pure (testAssertEq actual (ExitSuccess, expected, ""))

localLivenessFixture :: String -> Result (String, String) String
localLivenessFixture name = scalarFixture id program `bindResult` \(input, _) ->
    case name of
        "cfg" -> Ok (input, expectedCfg)
        "main" -> Ok (input, expectedMain)
        _ -> Error ("unknown liveness fixture: " ++ name)
  where
    expectedCfg = unlines
        [ "out 0 3 4 6 8"
        , "after 0 3 4 6 8"
        , "out 2 3 4 6 8"
        , "after 0 3 4 6 8"
        , "out 10 3 6 8 12"
        , "after 0 3 6 8"
        , "out 11 3 4 6 8"
        , "after 0 3 6 8"
        , "after 1 3 4 6 8"
        , "out 15 4"
        , "out 20"
        , "after 0"
        , "after 1"
        , "out 40 3 6 8 12"
        , "after 0 3 6 8 12"
        , "out 50"
        , "after 0 28"
        , "after 1"
        ]
    expectedMain = unlines
        [ "out 0"
        , "after 0 2 3 7 9 10 11 19 22 25"
        , "after 1 3 5 7 9 10 11 19 22 25"
        , "after 2 3 9 19 22 25"
        , "after 3 9 16 19 22 25"
        , "after 4 17 19 22 25"
        , "after 5 18 22 25"
        , "after 6 20 25"
        , "after 7 21"
        , "after 8 21"
        , "after 9"
        ]
    l = M.Local
    bb = M.BlockId
    copy = M.Copy . l
    move = M.Move . l
    constant = M.Const . M.CInt
    assign = M.Assign . l
    go = M.Goto . bb
    locals = Map.fromList [(l n, M.LocalDecl TInt Nothing) | n <- [0..30]]
    fn n blocks = M.Function n [] (Just TInt) locals (Map.fromList [(bb b, body) | (b, body) <- blocks]) [] [] [] [] [] M.emptySpec
    cfg = fn "cfg"
        [ (0, M.BasicBlock [setInt 30 0] (go 2))
        , (2, M.BasicBlock [setInt 30 0] (M.SwitchBool (copy 3) (bb 10) (bb 15)))
        , (10, M.BasicBlock [setInt 30 0] (M.Call (copy 8) [constant 99, move 6, copy 6] (l 12) (bb 11)))
        , (11, M.BasicBlock [assign 30 (M.Use (copy 12)), setInt 4 0] (go 2))
        , (15, M.BasicBlock [] (go 20))
        , (20, M.BasicBlock [assign 0 (M.Use (copy 4)), M.Drop (l 9)] M.Return)
        , (40, M.BasicBlock [setInt 30 0] (M.Call (M.Const (M.CFn "cfg")) [move 12] (l 12) (bb 11)))
        , (50, M.BasicBlock [setInt 30 0, assign 0 (M.Use (copy 28))] M.Unreachable)
        ]
    mainFn = fn "main" [(0, M.BasicBlock
        [ M.Drop (l 29)
        , M.Peek (l 5) (M.ReadField (copy 2) "Pair" "items")
        , M.AssignRef (l 5) [M.RefField "Pair" "items", M.RefIndex (move 10), M.RefIndex (constant 0)]
            (M.Borrow (l 7) [M.RefIndex (copy 11)] True)
        , assign 16 (M.TakeField (l 3) "Pair" "items")
        , assign 17 (M.MakeData "Pair" [("items", copy 16), ("value", move 9)])
        , assign 18 (M.BinaryOp M.Add (copy 17) (move 19))
        , assign 20 (M.ListOp M.Set [copy 18, constant 0, copy 22])
        , assign 21 (M.MakeList [copy 20, copy 25])
        , M.Ghost (Map.singleton "ghostOnly" (copy 24)) (M.GhostDissolve (l 23))
        , assign 0 (M.Use (copy 21))
        ] M.Return)]
    program = M.Program Map.empty (Map.singleton "cfg" cfg) mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing

formatLiveness :: (Map.Map M.BlockId [Set.Set M.Local], Map.Map M.BlockId (Set.Set M.Local)) -> String
formatLiveness (afters, outs) = unlines (concatMap rows (Map.toAscList outs))
  where
    row prefix index locals = unwords (prefix : show index : [show n | M.Local n <- Set.toAscList locals])
    rows (bid@(M.BlockId n), out) = row "out" n out : zipWith (row "after") [0 :: Int ..] (afters Map.! bid)

validationLivenessCheck :: IO TestResult
validationLivenessCheck = withProbe $ \exe -> case validationLivenessFixtures of
    Error e -> pure (Just e)
    Ok (input, cases) -> do
        failures <- mapM (compareCase exe input) cases
        pure (foldr orElse Nothing failures)
  where
    compareCase exe input (name, expected) = do
        actual <- runWithInputFull exe ("validation-liveness " ++ name ++ "\n" ++ input)
        pure (fmap ((name ++ ": ") ++) (testAssertEq actual (ExitSuccess, expected, "")))

validationLivenessFixtures :: Result (String, [(String, String)]) String
validationLivenessFixtures = scalarFixture id program `bindResult` \(input, _) ->
    Ok (input, [(M.fnName f, formatExpected rows) | (f, rows) <- cases])
  where
    formatExpected rows = formatLiveness
        ( Map.fromList [(bb b, map localSet after) | (b, after, _) <- rows]
        , Map.fromList [(bb b, localSet out) | (b, _, out) <- rows]
        )
    localSet = Set.fromList . map l
    l = M.Local
    bb = M.BlockId
    copy = M.Copy . l
    move = M.Move . l
    int = M.Const . M.CInt
    go = M.Goto . bb
    envCopy pairs = Map.fromList [(name, copy local) | (name, local) <- pairs]
    ghost env = M.Ghost env . M.GhostValidation
    assert = S.ProofAssert . S.ATerm
    rw = S.Rewrite S.EvalAll
    specFn name ret params locals blocks spec = M.Function name (map l params) ret
        (Map.fromList [(l i, M.LocalDecl ty Nothing) | (i, ty) <- locals])
        (Map.fromList [(bb b, body) | (b, body) <- blocks]) [] [] [] [] [] spec
    scalarLocals = [(i, TInt) | i <- [-1..30]]
    mainFn = specFn "main" Nothing [] scalarLocals [(0, M.BasicBlock
        [ setInt 30 0
        , ghost (Map.insert "guard" (M.Const (M.CFn "held")) (envCopy
            [("pred", 2), ("limit", 3), ("nestedFree", 4), ("j", 5), ("i", 20), ("unused", 21), ("bound", 22)]))
            (S.ProofAssert (S.FApp (S.ATerm "pred") [quantified, S.ATerm "missing", S.CTerm (S.VInt 42)]))
        , ghost (envCopy [("used", 6), ("captured", 23)]) (S.Assume (S.ATerm "used"))
        , ghost (Map.insert "input" (move 8) (envCopy [("combine", 7), ("definition", 25), ("captured", 26)]))
            (S.AssignProofVar "definition" (S.F (S.Ascribed (S.Var "combine") (TFn [TInt, TInt] TInt))
                [S.Ascribed (S.Ascribed (S.Var "input") TInt) TInt, S.Val (S.VInt 1)]))
        , ghost (Map.fromList [("unmentioned", copy 9), ("alsoUnmentioned", move 10), ("constant", int 1)]) rw
        , M.Ghost (envCopy [("dissolveIgnored", 27)]) (M.GhostDissolve (l 28))
        , ghost Map.empty (assert "missing")
        , ghost (envCopy [("sentinel", -1)]) (assert "sentinel")
        ] M.Return)] M.emptySpec
    quantified = S.Forall "i" [S.FApp (S.ATerm "guard") [S.ATerm "i", S.ATerm "limit", S.BVar "bound"]]
        (S.FApp (S.ATerm "missingBody")
            [ S.Forall "j" [S.ATerm "i", S.ATerm "nestedFree"] (S.FApp (S.ATerm "i") [S.ATerm "j", S.ATerm "nestedFree"])
            , S.ATerm "j"
            ])
    loops = specFn "loops" (Just TInt) [] ((11, TBool) : filter ((/= 11) . fst) scalarLocals)
        [ (0, M.BasicBlock [setInt 30 0] (go 2))
        , (2, M.BasicBlock [setInt 30 0] (M.SwitchBool (copy 11) (bb 3) (bb 4)))
        , (3, M.BasicBlock [setInt 12 1] (go 2))
        , (4, M.BasicBlock [setInt 0 1, setInt 30 0] M.Return)
        ] M.emptySpec
        { M.specLoops = Map.singleton (bb 2) (M.LoopSpec [assert "invariant"] (Just (S.Counting (S.Var "termination")))
            (envCopy [("invariant", 12), ("termination", 15), ("captured", 16)]) (bb 3))
        , M.specEnv = envCopy [("output", 13), ("entry", 14), ("captured", 24)]
        , M.specRequires = [assert "entry"], M.specEnsures = [assert "output"]
        }
    holder = TNamed "Holder" []
    holderLocals = [(3, holder), (4, holder), (13, TInt), (30, TInt)]
    returnBlock = (0, M.BasicBlock [setInt 30 0] M.Return)
    held = specFn "held" Nothing [3, 4] holderLocals [returnBlock] M.emptySpec
    refused = specFn "refused" Nothing [3, 4] holderLocals
        [returnBlock, (7, M.BasicBlock [M.Assign (l 4) (M.Use (copy 4))] M.Unreachable)]
        M.emptySpec { M.specEnv = envCopy [("output", 13)], M.specEnsures = [assert "output"] }
    constantEnv = Map.singleton "sharedFn" (M.Const (M.CFn "held"))
    constantOnly = specFn "constantOnly" Nothing [] scalarLocals
        [(0, M.BasicBlock [setInt 30 0] (go 2)), (2, M.BasicBlock [] M.Return), (4, M.BasicBlock [] M.Return)] M.emptySpec
        { M.specLoops = Map.fromList [(bb b, M.LoopSpec [assert "sharedFn"] Nothing constantEnv (bb 2)) | b <- [0, 2]]
        , M.specEnv = constantEnv, M.specEnsures = [rw]
        }
    cases =
        [ (mainFn, [(0, [[2,3,4,5,6,7,8,9,10], [6,7,8,9,10], [7,8,9,10], [9,10], [], [], [-1], []], [])])
        , (loops, [(0, [[11,12,13]], [11,12,13]), (2, [[11,12,13], [11,13]], [11,13]),
                   (3, [[11,12,13]], [11,12,13]), (4, [[0,13], [0,13], []], [])])
        , (held, [(0, [[3,4], []], [])])
        , (refused, [(0, [[13], []], []), (7, [[]], [])])
        , (constantOnly, [(0, [[], []], []), (2, [[]], []), (4, [[]], [])])
        ]
    types = Map.singleton "Holder" (M.StructDecl [("slot", TMutRef TInt)])
    program = M.Program types (Map.fromList [(M.fnName f, f) | f <- [loops, held, refused, constantOnly]])
        mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing

heldParamsCheck :: IO TestResult
heldParamsCheck = withProbe $ \exe -> case heldParamsFixtures of
    Error e -> pure (Just e)
    Ok (input, cases) -> do
        failures <- mapM (compareCase exe input) cases
        pure (foldr orElse Nothing failures)
  where
    compareCase exe input (name, expected) = do
        actual <- runWithInputFull exe ("held-params " ++ T.quoteWireName name ++ "\n" ++ input)
        pure (fmap ((name ++ ": ") ++) (testAssertEq actual (ExitSuccess, expected, "")))

heldParamsFixtures :: Result (String, [(String, String)]) String
heldParamsFixtures = scalarFixture id program `bindResult` \(input, _) ->
    Ok (input, [(M.fnName f, format expected) | (f, expected) <- cases])
  where
    format Nothing = "NONE\n"
    format (Just params) = unlines ("OK" :
        [unwords ([show i, show (length path)] ++ concatMap stepTokens path ++ T.typeTokens ty)
        | (M.Local i, leaves) <- params, (path, ty) <- leaves])
    stepTokens (M.RefField owner field) = ["field", T.quoteWireName owner, T.quoteWireName field]
    stepTokens (M.RefIndex op) = ["unexpected index", show op]
    l = M.Local
    bb = M.BlockId
    nameType n = TNamed n []
    mr = TMutRef TInt
    box ty = TNamed "StorageBox" [T.ArgType ty]
    opaque = nameType "Opaque"
    holder = nameType "Holder"
    holderPath = [M.RefField "Holder" "slot"]
    holderResult = Just [(l 3, [(holderPath, mr)])]
    useInt = M.Use (M.Const (M.CInt 1))
    direct = M.Const . M.CFn
    write root path = M.AssignRef (l root) path
    fn n ps mut more = M.Function n (map l ps) (Just TInt) locals
        (Map.fromList [(bb b, body) | (b, body) <- (0, M.BasicBlock [] M.Return) : more]) [] [] [] (map l mut) [] M.emptySpec
    stmts n rows = fn n [3] [] [(7, M.BasicBlock rows M.Unreachable)]
    calls n op dest = fn n [3] [] [(7, M.BasicBlock [] (M.Call op [] (l dest) (bb 0)))]
    locals = Map.fromList [(l i, M.LocalDecl ty Nothing) | (i, ty) <-
        [ (0, TInt), (3, holder), (4, nameType "Shared"), (5, nameType "Outer"), (6, mr)
        , (7, opaque), (8, TArrayOf mr (T.SizeConst 2)), (9, nameType "Pair"), (10, TMutRef (TArrayOf TInt (T.SizeConst 2)))
        , (11, TMutRef holder), (12, TMutRef opaque), (13, nameType "Nonscalar")
        , (14, TNamed "Choice" [T.ArgType TInt]), (15, TFn [] TInt), (16, box mr), (17, box holder)
        ]]
    mainFn = fn "main" [] [] []
    cases =
        [ (mainFn, Just [])
        , (fn "ordered" [14, 5, 3] [] [], Just
            [ (l 14, [([M.RefField "Choice::Pick" "v"], TMutRef (TWord True 16))])
            , (l 5, [(M.RefField "Outer" "inner" : holderPath, mr)])
            , (l 3, [(holderPath, mr)])
            ])
        , (fn "extern empty" [6, 8, 7, 4, 3] [3] [(7, M.BasicBlock [] (M.Call (direct "missing") [] (l 0) (bb 0)))], Just [])
        , (fn "extern holder" [3] [] [], Nothing)
        , (fn "missingParam" [99] [99] [], Nothing)
        , (fn "multipleLeaves" [9] [] [], Nothing)
        , (fn "nonscalarLeaf" [13] [] [], Nothing)
        , (fn "emptyPath" [16] [] [], Nothing)
        , (fn "boxedHolder" [17] [] [], Just [(l 17, [(holderPath, mr)])])
        , (stmts "assigned" [M.Assign (l 3) useInt], Nothing)
        , (stmts "peeked" [M.Peek (l 3) useInt], Nothing)
        , (stmts "plainWrites"
            [ M.Assign (l 0) useInt, write 0 [] useInt
            , write 10 [M.RefIndex (M.Copy (l 0))] (M.Use (M.Move (l 0)))
            , write 98 [] (M.Use (M.Copy (l 99)))
            ], holderResult)
        , (stmts "rootMayHold" [write 11 [M.RefField "Holder" "slot"] useInt], Nothing)
        , (stmts "referenceSource" [write 0 [] (M.Use (M.Copy (l 6)))], Nothing)
        , (stmts "opaqueSource" [write 0 [] (M.Use (M.Move (l 7)))], Nothing)
        , (stmts "nonUseWrite" [write 0 [] (M.CopyOf (M.Copy (l 0)))], Nothing)
        , (calls "safeCall" (direct "plainCallee") 0, holderResult)
        , (calls "byValueCall" (direct "byValueCallee") 0, holderResult)
        , (calls "callDest" (direct "plainCallee") 3, Nothing)
        , (calls "loanCall" (direct "loanCallee") 0, Nothing)
        , (calls "opaqueCall" (direct "opaqueCallee") 0, Nothing)
        , (calls "missingParamCall" (direct "missingParam") 0, Nothing)
        , (calls "missingCall" (direct "missing") 0, Nothing)
        , (calls "entryCall" (direct "main") 0, Nothing)
        , (calls "indirectCall" (M.Copy (l 15)) 0, Nothing)
        ]
    callees = [fn "plainCallee" [10] [10, 99] [], fn "byValueCallee" [3] [] [], fn "loanCallee" [11] [11] [], fn "opaqueCallee" [12] [12] []]
    types = Map.fromList
        [ ("Holder", M.StructDecl [("slot", mr)])
        , ("Shared", M.StructDecl [("shared", TRef TInt)])
        , ("Outer", M.StructDecl [("inner", holder)])
        , ("Pair", M.StructDecl [("a", mr), ("b", TRef TInt)])
        , ("Nonscalar", M.StructDecl [("slot", TMutRef (TArrayOf TInt (T.SizeConst 2)))])
        , ("Choice<Int>", M.EnumDecl [("Pick", [("v", TMutRef (TWord True 16))]), ("Empty", [])])
        ]
    functions = [f | (f, _) <- cases, M.fnName f /= "main"] ++ callees
    program = M.Program types (Map.fromList [(M.fnName f, f) | f <- functions]) mainFn
        Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty (Map.singleton "Box" "StorageBox") Nothing

localReferenceLeavesCheck :: IO TestResult
localReferenceLeavesCheck = withProbe $ \exe -> case localReferenceLeavesFixtures of
    Error e -> pure (Just e)
    Ok (input, cases) -> do
        failures <- mapM (compareCase exe input) cases
        pure (foldr orElse Nothing failures)
  where
    compareCase exe input (request, expected) = do
        actual <- runWithInputFull exe (request ++ "\n" ++ input)
        pure (fmap ((request ++ ": ") ++) (testAssertEq actual (ExitSuccess, expected, "")))

localReferenceLeavesFixtures :: Result (String, [(String, String)]) String
localReferenceLeavesFixtures = scalarFixture reorderBlocks program `bindResult` \(input, _) ->
    let lengths = [("list-length main " ++ row, maybe "NONE\n" ((++ "\n") . show) expected) | (row, expected) <- lengthCases]
        leaves = [("local-reference-leaves main " ++ show i, formatLeaves expected) | (i, expected) <- leafCases]
    in Ok (input, lengths ++ leaves)
  where
    formatLeaves Nothing = "NONE\n"
    formatLeaves (Just leaves) = unlines ("OK" :
        [unwords (show (length steps) : concatMap stepTokens steps ++ T.typeTokens ty) | (steps, ty) <- leaves])
    stepTokens (M.RefField owner field) = ["field", T.quoteWireName owner, T.quoteWireName field]
    stepTokens (M.RefIndex (M.Const (M.CInt i))) = ["index", "const", "int", show i]
    stepTokens (M.RefIndex op) = error ("unexpected reference index: " ++ show op)
    reorderBlocks input = case break (== "block 2") (lines input) of
        (before, two@(_:_)) -> case break (== "block 10") two of
            (body2, ten@(_:_)) -> let (body10, rest) = break (== "end") ten
                                 in unlines (before ++ body10 ++ body2 ++ rest)
            _ -> input
        _ -> input
    l = M.Local
    c = M.Copy . l
    m = M.Move . l
    int = M.CInt
    constant = M.Const . M.CList
    assign = M.Assign . l
    make n = M.MakeList (replicate n (c 30))
    pushList source = M.ListOp M.Push [source, c 30]
    use = M.Use
    copy = M.CopyOf
    mr = TMutRef TInt
    sr = TRef TBool
    named name ty = TNamed name [T.ArgType ty]
    list = named "StorageList"
    choice = named "Choice"
    refList = list (choice TInt)
    path = M.RefField "Choice::Pick" "value"
    at i ty = ([M.RefIndex (M.Const (int i)), path], ty)
    ints n = Just [at i mr | i <- [0 .. n - 1]]
    lengthCases =
        [("const list 2 list 1 int 4 int 5", Just (2 :: Int))
        , ("const list 0", Just 0)
        , ("const array 0", Nothing)
        , ("move 4", Just 3)] ++
        [("copy " ++ show i, expected) | (i, expected) <-
            [(1 :: Int, Just 2), (3, Just 3), (5, Just 2), (6, Just 0), (7, Nothing), (8, Nothing), (9, Nothing)
            , (10, Nothing), (11, Nothing), (12, Nothing), (13, Nothing), (16, Just 2), (17, Nothing)
            , (18, Just 1), (31, Just 1), (99, Nothing)]]
    leafCases =
        [(1 :: Int, ints 2), (2, Just [at 0 sr, at 1 sr]), (3, ints 3), (4, ints 3), (5, ints 2), (6, Just [])
        , (7, ints 2), (8, Nothing), (9, Nothing), (10, Nothing), (11, Nothing), (12, Nothing), (13, Nothing)
        , (14, Just []), (15, Just [([path], mr)]), (16, Just [at 0 mr, at 1 mr, at 0 sr, at 1 sr])
        , (17, Nothing), (18, Nothing), (30, Just [([path], mr)]), (31, Nothing)
        , (32, Just [([M.RefField "List<Int>" "ordinary"], mr)]), (99, Nothing)]
    blocks = Map.fromList [(M.BlockId i, M.BasicBlock rows term) | (i, rows, term) <-
        [(0, [assign 1 (make 2), assign 2 (make 2), assign 3 (pushList (m 1)), assign 4 (copy (c 3))
             , assign 5 (pushList (constant [int 10])), assign 6 (make 0), assign 8 (copy (m 9)), assign 9 (use (c 8))
             , assign 10 (make 1), assign 11 (make 1), assign 13 (M.ListOp M.Pop [c 1]), assign 17 (pushList (c 7))
             , assign 18 (use (constant [int 10])), assign 31 (make 1)], M.Goto (M.BlockId 2))
        , (2, [assign 7 (make 1), assign 16 (use (c 1)), assign 16 (copy (m 2))], M.Goto (M.BlockId 10))
        , (10, [assign 7 (make 2), assign 16 (copy (c 2)), assign 16 (use (c 1))], M.Call (M.Const (M.CFn "produce")) [] (l 11) (M.BlockId 20))
        , (20, [], M.Return)]]
    locals = Map.fromList [(l i, M.LocalDecl ty Nothing) | (i, ty) <-
        ((0, TInt) : [(i, refList) | i <- [1] ++ [3..13] ++ [16..18]]) ++
        [(2, list (choice TBool)), (14, list TInt), (15, TMutRef (choice TInt)), (30, choice TInt)
        , (31, list refList), (32, named "List" TInt)]]
    types = Map.fromList
        [("Choice<Int>", M.EnumDecl [("Pick", [("value", mr)])])
        , ("Choice<Bool>", M.EnumDecl [("Pick", [("value", sr)])])
        , ("List<Int>", M.StructDecl [("ordinary", mr)])]
    mainFn = M.Function "main" [l 10, l 14, l 15] (Just TInt) locals blocks [] [] [] [] [] M.emptySpec
    program = M.Program types Map.empty mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty
        (Map.singleton "List" "StorageList") Nothing

candidateInputsCheck :: IO TestResult
candidateInputsCheck = withProbe $ \exe -> case candidateInputFixtures of
    Error e -> pure (Just e)
    Ok (input, cases) -> foldr orElse Nothing <$> mapM (compareCase exe input) cases
  where
    compareCase exe input (name, expected) = do
        actual <- runWithInputFull exe ("candidate-inputs " ++ T.quoteWireName name ++ "\n" ++ input)
        pure (fmap ((name ++ ": ") ++) (testAssertEq actual (ExitSuccess, expected, "")))

candidateInputFixtures :: Result (String, [(String, String)]) String
candidateInputFixtures = scalarFixture id program `bindResult` \(input, _) ->
    Ok (input, [(M.fnName f, maybe "NONE\n" (\ids -> unwords ("OK" : map show ids) ++ "\n") expected) | (f, expected) <- cases])
  where
    l = M.Local
    b = M.BlockId
    c = M.Copy . l
    m = M.Move . l
    int = M.Const . M.CInt
    listConst = M.Const . M.CList
    set = M.Assign . l
    plain = M.Use (int 0)
    loan = M.Borrow (l 1) [] False
    direct = M.Const . M.CFn
    call called args dest next = M.Call called args (l dest) (b next)
    block n rows term = (b n, M.BasicBlock rows term)
    fn name blocks = M.Function name [] (Just TInt) locals (Map.fromList blocks) [] [] [] [] [] M.emptySpec
    stmts name rows = fn name [block 0 rows M.Return]
    invoke name called args dest = fn name [block 0 [] (call called args dest 4), block 4 [] M.Return]
    callee name params mut from = (stmts name []) { M.fnParams = map l params, M.fnMutBorrowed = map l mut, M.fnFrom = map l from }
    ref = TRef TInt
    holder = TNamed "Holder" []
    listOf t = TNamed "StorageList" [T.ArgType t]
    locals = Map.fromList [(l i, M.LocalDecl ty Nothing) | (i, ty) <-
        [(i, TInt) | i <- [0..15]] ++
        [(20, ref), (21, TRef ref), (22, holder), (23, TMutRef holder), (24, listOf ref), (25, listOf TInt),
         (26, TMutRef (listOf ref)), (27, TFn [holder] TInt), (28, TArrayOf ref (T.SizeConst 2)),
         (29, TVariant "Choice::Pick"), (30, TNamed "Choice" []), (31, TNamed "StorageBox" [T.ArgType ref]),
         (32, listOf ref), (33, listOf ref), (34, ref), (35, ref), (36, ref), (37, ref),
         (38, TArrayOf TInt (T.SizeConst 4)), (39, TMutRef TInt)]]
    known = direct "fromSecond"
    knownUpdate = direct "updateUnknownShape"
    absent = direct "absent"
    mainFn = stmts "main" []
    loopFn = (fn "loopAndDuplicates"
        [ block 0 [set 1 plain, set 3 plain, set 4 plain, M.Peek (l 4) plain] (call absent [] 2 2)
        , block 2 [set 5 plain, M.Peek (l 4) plain, M.Peek (l 8) plain] (M.SwitchBool (M.Const (M.CBool True)) (b 10) (b 20))
        , block 10 [set 6 plain, M.AssignRef (l 9) [] plain] (call absent [] 7 2)
        , block 20 [set 1 plain, set 10 plain, set 20 (M.Borrow (l 38) [M.RefIndex (c 6)] False),
            set 34 (M.Borrow (l 38) [M.RefIndex (c 4)] False)] (call absent [] 2 30)
        , block 30 [] (call absent [] 3 40)
        , block 40 [set 11 plain] (M.Goto (b 40))
        , block 90 [set 12 plain] M.Unreachable
        , block 99 [set 13 plain, set 13 plain] M.Unreachable
        ]) { M.fnSpec = M.emptySpec { M.specLoops = Map.fromList
            [(b 2, M.LoopSpec [] Nothing Map.empty (b 10)), (b 90, M.LoopSpec [] Nothing Map.empty (b 90))] } }
    cases :: [(M.Function, Maybe [Int])]
    cases =
        [ (mainFn, Just [])
        , (loopFn, Just [1,2,3,5,6,12,13])
        , (stmts "supportedReferenceAssignments"
            [ set 20 loan, set 22 (M.MakeData "Holder" [("slot", c 20)]), set 24 (M.MakeList [])
            , set 32 (M.ListOp M.Push [listConst [], m 20]), set 33 (M.ListOp M.Push [c 32, c 20])
            , set 34 (M.ListOp M.First [c 32]), set 35 (M.ListOp M.Get [m 33, int 1])
            , set 36 (M.Use (m 35)), set 37 (M.CopyOf (c 36)), set 37 (M.ReadField (c 22) "Holder" "slot")
            , set 29 (M.AsVariant (m 30) "Choice::Pick"), set 22 (M.Deref (c 23))
            , set 31 (M.MakeBox (c 20)), set 37 (M.Unbox (m 31))
            ], Just [22,37])
        , (stmts "mutableBorrow" [set 39 (M.Borrow (l 1) [] True)], Just [])
        , (stmts "noReferenceLeafIsNotRefusal" [set 20 (M.ListOp M.First [c 25])], Just [])
        , (stmts "unavailableDestinationLeaves" [set 28 (M.MakeList [c 20])], Nothing)
        , (stmts "nestedReferenceDestination" [set 21 loan], Nothing)
        , (stmts "referencePeek" [M.Peek (l 20) loan], Nothing)
        , (stmts "holderPeek" [M.Peek (l 22) (M.Use (c 22))], Nothing)
        , (stmts "constantReferenceCopy" [set 20 (M.CopyOf (int 0))], Nothing)
        , (stmts "referenceDeref" [set 20 (M.Deref (c 21))], Nothing)
        , (stmts "referenceGetDynamic" [set 24 (M.MakeList [c 20]), set 34 (M.ListOp M.Get [c 24, c 1])], Nothing)
        , (stmts "referenceGetNonInteger" [set 24 (M.MakeList [c 20]), set 34 (M.ListOp M.Get [c 24, M.Const (M.CBool True)])], Nothing)
        , (stmts "referenceGetWrongArity" [set 34 (M.ListOp M.Get [c 25, int 0, int 1])], Nothing)
        , (stmts "firstWithUnknownLeaves" [set 34 (M.ListOp M.First [c 24])], Nothing)
        , (stmts "firstWithConstantSource" [set 34 (M.ListOp M.First [listConst []])], Nothing)
        , (stmts "pushWithAmbiguousLength"
            [set 25 (M.MakeList []), set 25 (M.MakeList [int 0]), set 22 (M.ListOp M.Push [c 25, c 20])], Nothing)
        , (stmts "pushWithConstantValue" [set 22 (M.ListOp M.Push [listConst [], int 0])], Nothing)
        , (invoke "fromUsesParameterPosition" known [int 0, m 1] 20, Just [])
        , (invoke "fromArgumentMissing" known [c 1] 20, Nothing)
        , (invoke "fromArgumentConstant" known [c 1, int 0] 20, Nothing)
        , (invoke "fromUnknownParameter" (direct "strayFrom") [c 1] 20, Nothing)
        , (invoke "fromEmpty" (direct "noFrom") [c 1] 20, Nothing)
        , (invoke "referenceListCallHasNoLocalShape" known [int 0, c 1] 24, Nothing)
        , (invoke "unknownCallReturnsReference" absent [c 1] 20, Nothing)
        , (invoke "indirectCallReturnsReference" (c 27) [c 1] 20, Nothing)
        , (invoke "unknownCallBorrowsScalar" absent [m 20] 0, Just [])
        , (invoke "entryIsNotStaticCallee" (direct "main") [c 22] 0, Nothing)
        , (invoke "indirectCallWithHolder" (c 27) [m 22] 0, Nothing)
        , (invoke "knownCallWithHolderByValue" (direct "byValue") [m 22] 0, Just [])
        , (invoke "updateShapeDescribed" (direct "updateHolder") [c 23] 0, Just [])
        , (invoke "updateShapeUnknownForScalarResult" knownUpdate [c 26] 0, Nothing)
        , (invoke "updateShapeUnknownEvenWithConstantArgument" knownUpdate [int 1] 0, Nothing)
        , (invoke "updateShapeUnknownForReferenceResult" knownUpdate [c 26] 20, Nothing)
        , (invoke "updateOnlyPairsSuppliedArgs" knownUpdate [] 0, Just [])
        , (invoke "updateWithMissingParameterType" (direct "missingUpdateType") [c 26] 0, Just [])
        ]
    callees =
        [ callee "fromSecond" [1,2] [] [2], callee "strayFrom" [1] [] [2], callee "noFrom" [1] [] []
        , callee "byValue" [22] [] [], callee "updateHolder" [23] [23] []
        , callee "updateUnknownShape" [26] [26] [26], callee "missingUpdateType" [98] [98] []
        ]
    types = Map.fromList [("Holder", M.StructDecl [("slot", ref)]), ("Choice", M.EnumDecl [("Pick", [("slot", ref)])])]
    functions = Map.fromList [(M.fnName f, f) | f <- callees ++ map fst (drop 1 cases)]
    program = M.Program types functions mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty
        (Map.fromList [("List", "StorageList"), ("Box", "StorageBox")]) Nothing

worldReadersCheck :: IO TestResult
worldReadersCheck = withProbe $ \exe -> case worldReadersFixtures of
    Error e -> pure (Just e)
    Ok (input, expected) -> do
        actual <- runWithInputFull exe ("world-readers\n" ++ input)
        pure (testAssertEq actual (ExitSuccess, expected, ""))

worldReadersFixtures :: Result (String, String) String
worldReadersFixtures = scalarFixture id program `bindResult` \(input, _) ->
    let rows = ["world " ++ quote n | n <- expectedWorld] ++ ["input " ++ quote n | n <- expectedInput]
     in Ok (input, unlines rows)
  where
    l = M.Local
    b = M.BlockId
    c = M.Copy . l
    m = M.Move . l
    int = M.Const . M.CInt
    set = M.Assign . l
    block n rows term = (b n, M.BasicBlock rows term)
    fnSpecWith env = M.emptySpec { M.specEnv = Map.fromList env }
    mkFn name blocks spec = M.Function name [] (Just TInt) locals (Map.fromList blocks) [] [] [] [] [] spec
    one name rows = mkFn name [block 0 rows M.Return] M.emptySpec
    locals = Map.fromList
        [ (l 0, M.LocalDecl TInt Nothing)
        , (l 1, M.LocalDecl (TMutRef TInt) Nothing)
        , (l 2, M.LocalDecl (TFn [] TInt) Nothing)
        ]
    inputOpSpecs =
        [ ("op_readByte", M.ReadByte, 0)
        , ("op_argCount", M.ArgCount, 0)
        , ("op_argByte", M.ArgByte, 0)
        , ("op_pathByte", M.PathByte, 1)
        , ("op_fileLoad", M.FileLoad, 1)
        , ("op_fileByte", M.FileByte, 1)
        , ("op_storeByte", M.StoreByte, 2)
        , ("op_fileStore", M.FileStore, 2)
        , ("op_syscall0", M.Syscall0, 0)
        , ("op_syscall1", M.Syscall1, 0)
        , ("op_syscall2", M.Syscall2, 0)
        , ("op_syscall3", M.Syscall3, 1)
        , ("op_syscall4", M.Syscall4, 1)
        , ("op_syscall5", M.Syscall5, 1)
        , ("op_syscall6", M.Syscall6, 2)
        , ("op_runtimeState", M.RuntimeState, 0)
        , ("op_rawLoadInt", M.RawLoadInt, 0)
        , ("op_rawStoreInt", M.RawStoreInt, 1)
        , ("op_rawLoadByte", M.RawLoadByte, 2)
        , ("op_rawStoreByte", M.RawStoreByte, 2)
        ]
    allocOpSpecs =
        [ ("op_addrAlloc", M.AddrAlloc, 0)
        , ("op_addrResize", M.AddrResize, 1)
        , ("op_blockAssume", M.BlockAssume, 2)
        , ("op_blockAssumeShared", M.BlockAssumeShared, 0)
        ]
    opStmt :: Int -> M.ListOp -> M.Statement
    opStmt 0 op = set 0 (M.ListOp op [])
    opStmt 1 op = M.Peek (l 0) (M.ListOp op [])
    opStmt _ op = M.AssignRef (l 1) [] (M.ListOp op [])
    opFn (name, op, kind) = one name [opStmt kind op]
    closedWith ts = fnSpecWith (("$dispatch", int 0) : [("$dispatch " ++ t, M.Const (M.CFn t)) | t <- ts])
    mainFn = one "main" [set 0 (M.ListOp M.ReadByte [])]
    allFns =
        map opFn inputOpSpecs
        ++ map opFn allocOpSpecs
        ++ [ one "pure_leaf" [set 0 (M.ListOp M.Length []), set 0 (M.ListOp M.BitAnd [int 1, int 2]), set 0 (M.ListOp M.BlockNew [])]
           , mkFn "indirect_copy" [block 0 [] (M.Call (c 2) [] (l 0) (b 1)), block 1 [] M.Return] M.emptySpec
           , mkFn "indirect_move" [block 0 [] (M.Call (m 2) [] (l 0) (b 1)), block 1 [] M.Return] M.emptySpec
           , mkFn "Fn$0 for $Self::call" [block 0 [] M.Return] (closedWith [])
           , mkFn "FnMut$1 for $Self::call_mut" [block 0 [] M.Return] (closedWith [])
           , mkFn "FnOnce$2 for $Self::call_once" [block 0 [] M.Return] (closedWith [])
           , mkFn "Fn for $Self::plain" [block 0 [] M.Return] (closedWith ["pure_leaf"])
           , mkFn "Fn$0 for Concrete::call" [block 0 [] M.Return] M.emptySpec
           , mkFn "Show for $Self::open_stub" [block 0 [] M.Return] M.emptySpec
           , mkFn "Show for $Self::closed_empty" [block 0 [] M.Return] (closedWith [])
           , mkFn "Show for $Self::missing_target" [block 0 [] M.Return] (closedWith ["ghost_missing"])
           , mkFn "Show for $Self::pure_target" [block 0 [] M.Return] (closedWith ["pure_leaf"])
           , mkFn "Show for $Self::alloc_target" [block 0 [] M.Return] (closedWith ["op_addrAlloc"])
           , mkFn "Show for $Self::input_target" [block 0 [] M.Return] (closedWith ["op_syscall6"])
           , mkFn "ordinary_with_dispatch_target" [block 0 [] M.Return] (fnSpecWith [("$dispatch op_readByte", M.Const (M.CFn "op_readByte"))])
           , mkFn "call_direct_input" [block 0 [] (M.Call (M.Const (M.CFn "op_readByte")) [] (l 0) (b 1)), block 1 [] M.Return] M.emptySpec
           , mkFn "call_arg_alloc" [block 0 [] (M.Call (M.Const (M.CFn "pure_leaf")) [M.Const (M.CFn "op_addrAlloc")] (l 0) (b 1)), block 1 [] M.Return] M.emptySpec
           , mkFn "switch_input" [block 0 [] (M.SwitchBool (M.Const (M.CFn "op_rawLoadByte")) (b 1) (b 1)), block 1 [] M.Return] M.emptySpec
           , one "nested_const_input" [set 0 (M.Use (M.Const (M.CList [M.CArray [M.CData "Wrap" [("f", M.CFn "op_runtimeState")]]])))]
           , one "borrow_index_input" [set 0 (M.Borrow (l 0) [M.RefIndex (M.Const (M.CFn "op_syscall0"))] False)]
           , one "borrowmut_index_alloc" [set 0 (M.Borrow (l 0) [M.RefIndex (M.Const (M.CFn "op_addrResize"))] True)]
           , one "assignref_path_ignored" [M.AssignRef (l 1) [M.RefIndex (M.Const (M.CFn "op_readByte"))] (M.Use (int 0))]
           , one "packclosure_thunk_ignored" [set 0 (M.PackClosure (c 0) "op_readByte")]
           , one "assignref_rv_input" [M.AssignRef (l 1) [] (M.MakeData "Wrap" [("f", M.Const (M.CFn "op_rawStoreByte"))])]
           , one "peek_rv_alloc" [M.Peek (l 0) (M.BinaryOp M.Add (int 1) (M.Const (M.CFn "op_blockAssumeShared")))]
           , one "chain_c" [set 0 (M.Use (M.Const (M.CFn "op_rawLoadInt")))]
           , one "chain_b" [set 0 (M.Use (M.Const (M.CFn "chain_c")))]
           , one "chain_a" [set 0 (M.Use (M.Const (M.CFn "chain_b")))]
           , one "cycle_a" [set 0 (M.Use (M.Const (M.CFn "cycle_b")))]
           , one "cycle_b" [set 0 (M.Use (M.Const (M.CFn "cycle_a")))]
           , one "quoted\"fn" [set 0 (M.Use (M.Const (M.CFn "op_argCount")))]
           , one "caf\233\&_fn" [set 0 (M.Use (M.Const (M.CFn "op_blockAssume")))]
           ]
    expectedInputSet = Set.fromList $
        [name | (name, _, _) <- inputOpSpecs]
        ++ [ "indirect_copy", "indirect_move"
           , "Fn$0 for $Self::call", "FnMut$1 for $Self::call_mut", "FnOnce$2 for $Self::call_once"
           , "Show for $Self::open_stub", "Show for $Self::missing_target", "Show for $Self::input_target"
           , "ordinary_with_dispatch_target", "call_direct_input", "switch_input"
           , "nested_const_input", "borrow_index_input", "assignref_rv_input"
           , "chain_c", "chain_b", "chain_a", "quoted\"fn"
           ]
    expectedWorldSet = Set.union expectedInputSet $ Set.fromList $
        [name | (name, _, _) <- allocOpSpecs]
        ++ [ "Show for $Self::alloc_target", "call_arg_alloc", "borrowmut_index_alloc"
           , "peek_rv_alloc", "caf\233\&_fn"
           ]
    expectedInput = Set.toAscList expectedInputSet
    expectedWorld = Set.toAscList expectedWorldSet
    functions = Map.fromList [(M.fnName f, f) | f <- allFns]
    program = M.Program Map.empty functions mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing

builtinSpecParity :: IO TestResult
builtinSpecParity = withProbe $ \exe -> do
    seed <- cachedFrontendSeed
    case seed of
        Error e -> pure (Just ("frontend seed: " ++ e))
        Ok f0 -> do
            (bcode, bout, berr) <- runCommandWithInputFull f0 ["builtins"] ""
            if bcode /= ExitSuccess || not (null berr)
                then pure (Just ("frontend builtins mode failed: " ++ show bcode ++ ": " ++ berr))
                else case readBuiltinTable bout of
                    Error e -> pure (Just ("readBuiltinTable: " ++ e))
                    Ok records ->
                        let tableMap = Map.fromList [(brBuiltin r, brValue r) | r <- records]
                         in foldr orElse Nothing <$> mapM (check exe tableMap) builtins
  where
    builtins =
        [ T.AddrNull, T.AddrOffset, T.AddrCast, T.AddrToInt, T.AddrFromInt, T.AddrAlloc, T.AddrGet, T.AddrWrite
        , T.AddrTake, T.AddrDropValue, T.AddrDropRange, T.AddrResize, T.AddrFree
        , T.BlockNew, T.BlockTaken, T.BlockResized, T.BlockSplitLo, T.BlockSplitHi, T.BlockJoin
        , T.BlockAssume, T.BlockAssumeShared, T.BlockCast
        , T.UninitEmpty, T.UninitNew, T.UninitGet, T.UninitTake, T.UninitDiscard
        ]
    wireName (c : cs) = toLower c : cs
    wireName [] = []
    check exe tableMap builtin = do
        let key = wireName (show builtin)
        (code, out, err) <- runWithInputFull exe ("builtin-spec " ++ key ++ "\nunused\n")
        if code /= ExitSuccess || not (null err)
            then pure (Just (key ++ ": " ++ show code ++ ": " ++ err))
            else case Map.lookup builtin tableMap of
                Just (S.VFunct params ins outs _ extra) -> pure $ case readParsed out of
                    Error e -> Just (key ++ ": " ++ e)
                    Ok actual -> fmap ((key ++ ": ") ++) $
                        testAssertEq actual [S.ProofDef key params ins (outs ++ map S.ProofAssert extra) []]
                _ -> pure (Just (key ++ ": Tersus builtin table returned no function value"))

prettyProofNotesCheck :: IO TestResult
prettyProofNotesCheck = withProbe $ \exe -> case prettyProofNotesFixture of
    Error e -> pure (Just e)
    Ok (input, expectedProofs, expectedNotes) -> do
        r1 <- runWithInputFull exe ("render-proofs\n" ++ input)
        r2 <- runWithInputFull exe ("notes-test\n" ++ input)
        pure $ testAssertEq r1 (ExitSuccess, expectedProofs, "")
            `orElse` testAssertEq r2 (ExitSuccess, expectedNotes, "")

prettyProofNotesFixture :: Result (String, String, String) String
prettyProofNotesFixture = scalarFixture id program `bindResult` \(input, decoded) ->
    case serializeWireValue unnotedBlocks of
        Left e -> Error e
        Right buildBlocks ->
            let expectedProofs = unlines (renderProgramProofs decoded)
                firstProofText = case firstEntryAssert decoded of
                    Just p -> renderVarProof p
                    Nothing -> "fallback"
                expectedNotes = unlines
                    ( renderProgramTypesAndExprs decoded
                        ++ [ "note b0s0 FOUND first note"
                           , "note b0s1 FOUND renamed note"
                           , "note b0s2 FOUND op:ExecutionStep::Check"
                           , "note b0s3 FOUND " ++ firstProofText
                           , "note b0s4 NONE"
                           , "note b0neg FOUND op:ExecutionEnd::Done"
                           , "note b1inv FOUND the invariant i <= n of the loop at block 1"
                           , "note b1meas FOUND that the measure of the loop at block 1 (its shrinks) is not negative and smaller after each iteration"
                           , "note b1fall FOUND post-check step"
                           , "note b1unnoted FOUND op:ExecutionStep::Check"
                           , "note noblock NONE"
                           , "note nofn NONE"
                           , "stripped " ++ buildBlocks ""
                           , "nonData i 42 "
                           ]
                    )
             in Ok (input, expectedProofs, expectedNotes)
  where
    l = M.Local
    bb = M.BlockId
    at = S.ATerm
    bv = S.BVar
    ct = S.CTerm
    bi b = ct (builtinFunct b)
    app b xs = S.FApp (bi b) xs
    bin b x y = app b [x, y]
    un b x = app b [x]
    rel r x y = bin (T.Rel r) x y
    pInt n = ct (S.VInt n)
    pBool b = ct (S.VBool b)
    eBi b = S.Val (builtinFunct b)
    eApp b xs = S.F (eBi b) xs
    nativeFnVal = S.VFunct ["u", "v"] [] [] (S.NativeFunct (T.Signature [TInt, TInt] TInt [] [] [] []) Nothing []) []

    precedenceProofs =
        [ rel T.Eq (bin T.Plus (bin T.Plus (at "a") (at "b")) (at "c")) (bin T.Plus (at "a") (bin T.Plus (at "b") (at "c")))
        , rel T.NotEq (bin T.Minus (bin T.Minus (at "a") (at "b")) (at "c")) (bin T.Minus (at "a") (bin T.Minus (at "b") (at "c")))
        , rel T.Lt (bin T.Times (bin T.Times (at "a") (at "b")) (at "c")) (bin T.Times (at "a") (bin T.Times (at "b") (at "c")))
        , rel T.LtEq (bin T.Div (bin T.Div (at "a") (at "b")) (at "c")) (bin T.Div (at "a") (bin T.Div (at "b") (at "c")))
        , rel T.Gt (bin T.Mod (bin T.Mod (at "a") (at "b")) (at "c")) (bin T.Mod (at "a") (bin T.Mod (at "b") (at "c")))
        , rel T.GtEq (bin T.Times (bin T.Plus (at "a") (at "b")) (bin T.Minus (at "c") (at "d"))) (bin T.Plus (at "a") (bin T.Times (at "b") (at "c")))
        , rel T.Eq (bin T.Minus (pInt 0) (bin T.Minus (at "a") (at "b"))) (bin T.Minus (pInt 0) (at "a"))
        , rel T.Eq (rel T.Eq (at "a") (at "b")) (rel T.NotEq (at "c") (at "d"))
        , bin T.And (bin T.Or (at "p") (at "q")) (bin T.Or (at "r") (at "s"))
        , bin T.Or (bin T.And (at "p") (at "q")) (at "r")
        , rel T.Eq (bin T.And (at "p") (at "q")) (bin T.Or (at "r") (at "s"))
        , un T.Not (un T.Not (at "flag"))
        , un T.Not (bin T.Plus (at "a") (at "b"))
        , un T.Not (bin T.And (at "p") (at "q"))
        , un T.Not (un (T.Field Nothing "ok") (at "rec"))
        , un T.Not (un (T.Is "Choice::Empty") (at "c"))
        , un T.Not (S.Forall "k" [] (rel T.Eq (bv "k") (bv "k")))
        ]

    termProofs =
        [ S.Forall "j"
            [rel T.GtEq (bv "j") (bin T.Plus (at "a") (pInt 1)), rel T.Lt (bv "j") (bin T.Times (at "b") (pInt 2))]
            (rel T.Eq (bin T.Get (at "xs") (bv "j")) (pInt 0))
        , S.Forall "i" [rel T.GtEq (bv "i") (pInt 0)] (rel T.Lt (bv "i") (un T.Size (at "xs")))
        , S.Forall "k" [] (rel T.GtEq (bv "k") (bv "k"))
        , rel T.Eq
            (S.Forall "i" [rel T.GtEq (bv "i") (pInt 0), rel T.Lt (bv "i") (at "n")] (rel T.GtEq (bv "i") (pInt 0)))
            (pBool True)
        , rel T.Eq (un T.First (bin T.Push (un T.Pop (at "xs")) (un T.Last (at "xs"))))
            (bin T.Get (app T.Set [at "xs", pInt 0, bin T.NewArray (pInt 3) (pInt 7)]) (pInt 0))
        , rel T.Eq (un T.ArrayFrom (ct (S.VList [S.VInt 1, S.VInt 2]))) (un T.BytesFrom (ct (S.VList [S.VInt 65, S.VInt 66])))
        , un (T.Is "Choice::Wrap") (bin T.Plus (at "a") (at "b"))
        , rel T.Eq (un (T.Is "Choice::Empty") (at "c")) (pBool False)
        , rel T.Eq (un (T.Project "Choice::Wrap" "val") (un (T.Cast "Choice::Wrap") (at "c"))) (un (T.Field (Just "Pair") "left") (bin T.Plus (at "x") (at "y")))
        , rel T.Eq (app (T.Ctor "Choice::Empty" [] []) []) (app (T.Ctor "Pair" [] ["left", "right"]) [pInt 1, pInt 2])
        , rel T.Eq (app (T.Ctor "Pair" [] ["left", "right"]) [pInt 1]) (S.FApp (ct (S.VFnRef "helper")) [at "a", at "b"])
        , rel T.Eq (S.FApp (ct nativeFnVal) [pInt 1, pInt 2]) (ct nativeFnVal)
        , rel T.Eq (ct (S.VData "Unit" [])) (ct (S.VData "Pt" [("x", S.VInt (-9223372036854775808)), ("y", S.VInt 999999999999999999999999)]))
        , rel T.Eq (ct (S.VList [])) (ct (S.VList [S.VInt 0, S.VBool True, S.VBool False]))
        , rel T.Eq (at "$hi i") (at "$lo i")
        , rel T.Eq (at "$hi $index line 4") (at "$lo $index line 4")
        , rel T.Eq (at "$list line 7") (at "$index line 7")
        , rel T.Eq (at "$local 12 x") (at "$local 1 $local 2 nested")
        , rel T.Eq (at "$local nospace") (bv "$local 9 rawBinder")
        ]

    builtinProofs =
        [ rel T.Eq (bin T.Get (un T.BlockFilled (at "blk")) (at "i")) (pBool True)
        , rel T.Eq (bin T.Get (un T.BlockContents (at "blk")) (at "i")) (pInt 9)
        , rel T.Eq (un T.BlockFilled (at "blk")) (un T.BlockContents (at "blk"))
        , rel T.Eq (un (T.ToWord False 8) (at "x")) (un (T.FromWord False 8) (at "b"))
        , rel T.Eq (un (T.ToWord True 8) (un (T.ToWord True 16) (un (T.ToWord True 32) (at "x"))))
            (un (T.FromWord True 8) (un (T.FromWord False 16) (un (T.FromWord False 32) (at "y"))))
        , rel T.Eq (bin T.BitAnd (bin T.BitOr (at "a") (at "b")) (bin T.BitXor (bin T.Shl (at "a") (pInt 2)) (bin T.Lshr (at "b") (pInt 1)))) (pInt 0)
        , rel T.Eq (app T.AddrNull []) (bin T.AddrOffset (un T.AddrFromInt (un T.AddrToInt (un T.AddrCast (at "p")))) (pInt 1))
        , rel T.Eq (un T.AddrAlloc (pInt 4)) (un T.AllocPair (pInt 4))
        , rel T.Eq (bin T.AddrGet (at "p") (at "b")) (app T.AddrWrite [at "p", at "b", pInt 1])
        , rel T.Eq (bin T.AddrTake (at "p") (at "b")) (bin T.TakePair (at "p") (at "b"))
        , rel T.Eq (bin T.AddrDropValue (at "p") (at "b")) (app T.AddrDropRange [at "p", at "b", pInt 0, pInt 1])
        , rel T.Eq (app T.AddrResize [at "p", at "b", pInt 8]) (app T.ResizePair [at "p", at "b", pInt 8])
        , rel T.Eq (bin T.AddrFree (at "p") (at "b")) (bin T.SplitPair (at "b") (pInt 2))
        , rel T.Eq (un T.BlockNew (pInt 4)) (bin T.BlockTaken (at "b") (pInt 0))
        , rel T.Eq (bin T.BlockResized (at "b") (pInt 8)) (bin T.BlockJoin (bin T.BlockSplitLo (at "b") (pInt 2)) (bin T.BlockSplitHi (at "b") (pInt 2)))
        , rel T.Eq (bin T.BlockAssume (at "p") (pInt 4)) (bin T.BlockAssumeShared (at "p") (pInt 4))
        , rel T.Eq (un T.BlockCast (at "b")) (un T.BlockBase (at "b"))
        , rel T.Eq (un T.BlockCap (at "b")) (un T.BlockOrigin (at "b"))
        , rel T.Eq (un T.BlockStart (at "b")) (bin T.Plus (un T.BlockExtent (at "b")) (un T.BlockCount (at "b")))
        , rel T.Eq (app T.UninitEmpty []) (un T.UninitNew (pInt 5))
        , rel T.Eq (un T.UninitGet (at "u")) (un T.UninitTake (at "u"))
        , rel T.Eq (un T.UninitDiscard (at "u")) (bin T.Plus (un T.UninitFilled (at "u")) (un T.UninitAt (at "u")))
        , rel T.Eq (app T.Replace [at "xs", pInt 0, pInt 1]) (bin T.Within (at "a") (at "b"))
        , rel T.Eq (un T.ArrayFromList (at "xs")) (bin T.NewBoxedArray (pInt 2) (pInt 0))
        , rel T.Eq (app T.NewEmptyArray []) (un T.Unsize (un T.NewBox (un T.UnBox (at "bx"))))
        , rel T.Eq (un T.CloneOf (at "x")) (un T.OldOf (un T.DerefOf (un T.BorrowOf (un T.BorrowMutOf (at "x")))))
        , rel T.Eq (un T.WriteByte (at "b")) (bin T.Plus (un T.WriteError (at "b")) (app T.ReadByte []))
        , rel T.Eq (app T.ArgCount []) (bin T.ArgByte (pInt 0) (pInt 0))
        , rel T.Eq (un T.PathByte (at "b")) (bin T.Plus (app T.FileLoad []) (un T.FileByte (pInt 0)))
        , rel T.Eq (un T.StoreByte (at "b")) (app T.FileStore [])
        , rel T.Eq (app T.Syscall0 [pInt 1]) (app T.Syscall1 [pInt 1, pInt 2])
        , rel T.Eq (app T.Syscall2 [pInt 1, pInt 2, pInt 3]) (app T.Syscall3 [pInt 1, pInt 2, pInt 3, pInt 4])
        , rel T.Eq (app T.Syscall4 [pInt 1, pInt 2, pInt 3, pInt 4, pInt 5]) (app T.Syscall5 [pInt 1, pInt 2, pInt 3, pInt 4, pInt 5, pInt 6])
        , rel T.Eq (app T.Syscall6 [pInt 1, pInt 2, pInt 3, pInt 4, pInt 5, pInt 6, pInt 7]) (app T.RuntimeState [])
        , rel T.Eq (un T.RawLoadInt (at "p")) (bin T.RawStoreInt (at "p") (pInt 1))
        , rel T.Eq (un T.RawLoadByte (at "p")) (bin T.RawStoreByte (at "p") (at "b"))
        ]

    defineExprs =
        [ ("d_proof", eApp T.Plus [S.Var "a", eApp T.Times [S.Var "b", S.Var "c"]])
        , ("d_asc_proof", S.Ascribed (S.Var "$local 3 x") TInt)
        , ("d_if", S.IfExpr (S.Var "flag") (S.Val (S.VInt 1)) (S.Val (S.VInt 2)))
        , ("d_block", S.BlockExpr [] (S.Var "a"))
        , ("d_asc_if", S.Ascribed (S.IfExpr (S.Var "flag") (S.Val (S.VInt 1)) (S.Val (S.VInt 2))) (T.SyntaxList (TParam "T")))
        , ("d_f_bi", eApp T.Plus [S.IfExpr (S.Var "flag") (S.Val (S.VInt 1)) (S.Val (S.VInt 2)), S.Val (S.VInt 3)])
        , ("d_f_fn", S.F (S.Var "helper") [S.IfExpr (S.Var "flag") (S.Val (S.VInt 1)) (S.Val (S.VInt 2))])
        ]

    sampleTypes =
        [ TInt, TByte, TBool
        , TWord True 8, TWord True 16, TWord True 32, TWord False 16, TWord False 32
        , T.SyntaxList (TParam "T")
        , T.SyntaxBox (TVar 0)
        , TAddr TInt, TBlock TByte, TUninit TBool
        , TArrayOf TInt (T.SizeConst 4), TArrayOf TInt T.SizeAny, TArrayOf TInt (T.SizeParam "n"), TArrayOf TInt (T.SizeVar 3)
        , TRef TInt, TMutRef TInt
        , TParam "T"
        , TForall ["n"] ["T", "U"] (TFn [TParam "T"] (TParam "U"))
        , TFn [TInt, TBool] TByte
        , TFnContract [TInt, TBool] TInt (T.FnContract ["x", ""] [] [])
        , TBoxedClosure False (TFn [TInt] TInt)
        , TBoxedClosure True (TFn [TInt] TInt)
        , TNamed "Wrap" [T.ArgType (TParam "T"), T.ArgSize (T.SizeConst 2)]
        , TNamed "Holder" [T.ArgType (TBoxedClosure False (TFn [TInt] TInt)), T.ArgType (TParam "T"), T.ArgSize (T.SizeParam "k")]
        , TNamed "lower" []
        , TVariant "Choice::Wrap"
        , TVar 5
        ]

    helperSpec = M.emptySpec
        { M.specRequires = [S.ProofAssert (head precedenceProofs), S.Assume (rel T.Gt (at "x") (pInt 0))]
        , M.specEnsures = [S.ProofAssert (rel T.GtEq (at "return") (at "$local 4 x"))]
        , M.specLoops = Map.singleton (bb 1) (M.LoopSpec [S.ProofAssert (head termProofs), S.Assume (rel T.LtEq (at "$lo i") (at "$hi i"))] Nothing Map.empty (bb 1))
        }
    helperFn = M.Function "helper" [l 1] (Just TInt)
        (Map.fromList [(l i, M.LocalDecl ty Nothing) | (i, ty) <- zip [0..] sampleTypes])
        (Map.fromList
            [ (bb 0, M.BasicBlock ([M.Ghost Map.empty (M.GhostValidation (S.ProofAssert p)) | p <- precedenceProofs] ++ [M.Ghost Map.empty (M.GhostValidation (S.AssignProofVar n e)) | (n, e) <- defineExprs]) (M.Goto (bb 1)))
            , (bb 1, M.BasicBlock [setInt 0 0] M.Return)
            ])
        [] [] [] [] [] helperSpec

    ruleStmt = M.Ghost Map.empty (M.GhostProof "prettyRule" ["a", "b"]
        [S.ProofAssert (rel T.GtEq (at "a") (pInt 0))]
        [S.ProofAssert (rel T.GtEq (bin T.Plus (at "a") (at "b")) (pInt 0))]
        [S.Assume (rel T.GtEq (at "b") (pInt 0)), S.ProofAssert (bin T.And (bin T.Or (at "p") (at "q")) (at "r"))])

    mainFn = M.Function "main" [] (Just TInt) (Map.singleton (l 0) (M.LocalDecl TInt Nothing))
        (Map.singleton (bb 0) (M.BasicBlock
            ([M.Ghost Map.empty (M.GhostValidation (S.ProofAssert p)) | p <- termProofs ++ builtinProofs]
                ++ [M.Ghost Map.empty (M.GhostValidation (S.Assume (rel T.NotEq (at "$local 7 y") (pInt 0)))), ruleStmt, setInt 0 0])
            M.Return))
        [] [] [] [] [] M.emptySpec

    program = M.Program Map.empty (Map.singleton "helper" helperFn) mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing

    renderVal prefix v = case v of
        S.ProofAssert p -> [prefix ++ " affirm " ++ renderVarProof p]
        S.Assume p -> [prefix ++ " assume " ++ renderVarProof p]
        _ -> []
    renderFnProofs fn =
        let name = M.fnName fn
            sp = M.fnSpec fn
         in concatMap (renderVal ("fn " ++ name ++ " requires")) (M.specRequires sp)
            ++ concatMap (renderVal ("fn " ++ name ++ " ensures")) (M.specEnsures sp)
            ++ concat [concatMap (renderVal ("fn " ++ name ++ " loop " ++ show hid)) (M.loopInvariant ls) | (M.BlockId hid, ls) <- Map.toAscList (M.specLoops sp)]
            ++ concat [renderBlockProofs name bid stmts | (M.BlockId bid, M.BasicBlock stmts _) <- Map.toAscList (M.fnBlocks fn)]
    renderBlockProofs name bid = concatMap $ \s -> case s of
        M.Ghost _ (M.GhostValidation v) -> renderVal ("fn " ++ name ++ " block " ++ show bid) v
        M.Ghost _ (M.GhostProof rname _ ins outs body) ->
            concatMap (renderVal ("rule " ++ rname ++ " in")) ins
                ++ concatMap (renderVal ("rule " ++ rname ++ " body")) body
                ++ concatMap (renderVal ("rule " ++ rname ++ " out")) outs
        _ -> []
    renderProgramProofs p = concatMap renderFnProofs (Map.elems (M.progFunctions p) ++ [M.progMain p])

    firstEntryAssert p = case [pr | (_, M.BasicBlock stmts _) <- Map.toAscList (M.fnBlocks (M.progMain p)), M.Ghost _ (M.GhostValidation (S.ProofAssert pr)) <- stmts] of
        (pr : _) -> Just pr
        [] -> Nothing

    renderFnTypesAndExprs fn =
        let name = M.fnName fn
         in ["type " ++ name ++ " " ++ show lid ++ " " ++ renderType (M.localType decl) | (M.Local lid, decl) <- Map.toAscList (M.fnLocals fn)]
            ++ ["expr " ++ name ++ " block " ++ show bid ++ " " ++ vname ++ " = " ++ renderExpression expr
                | (M.BlockId bid, M.BasicBlock stmts _) <- Map.toAscList (M.fnBlocks fn)
                , M.Ghost _ (M.GhostValidation (S.AssignProofVar vname expr)) <- stmts]
    renderProgramTypesAndExprs p = concatMap renderFnTypesAndExprs (Map.elems (M.progFunctions p) ++ [M.progMain p])

    mCheck r a b = MData "ExecutionStep::Check"
        [ ("relation", MInt r)
        , ("left", MData "ValueRef::Local" [("local", MInt a)])
        , ("right", MData "ValueRef::Local" [("local", MInt b)])
        ]
    unnotedBlocks = MList
        [ MData "ExecutionBlock"
            [ ("id", MInt 0)
            , ("steps", MList [mCheck 0 1 2, mCheck 1 1 2, mCheck 2 1 2, mCheck 3 1 2])
            , ("end", MData "ExecutionEnd::Done" [])
            ]
        , MData "ExecutionBlock"
            [ ("id", MInt 1)
            , ("steps", MList [mCheck 0 0 0, mCheck 0 0 0, mCheck 0 1 2, mCheck 0 0 0])
            , ("end", MData "ExecutionEnd::Loop"
                [ ("exit", MInt 2)
                , ("body", MInt 1)
                , ("region", MList [MInt 1])
                , ("checks", MList [mCheck 3 1 2, mCheck 2 1 2])
                ])
            ]
        ]

deserializeEntries :: [(String, BS.ByteString)] -> Result [(String, (MirValue, MirValue, Integer))] String
deserializeEntries = go []
  where
    go acc [] = Ok (reverse acc)
    go acc ((name, bytes) : rest) = case deserializeWireFunction bytes of
        Left e -> Error (name ++ ": " ++ e)
        Right val -> go ((name, val) : acc) rest

encodeProgramMultiTest :: IO TestResult
encodeProgramMultiTest = withProbe $ \exe -> do
    r1 <- case validatedSource multiSrc of
        Error e -> pure (Just e)
        Ok prog -> case programData prog of
            Error e -> pure (Just e)
            Ok input -> do
                (code, out, err) <- runWithInputFull exe ("encode-program\n" ++ input)
                pure $ testAssertEq (code, err) (ExitSuccess, "") `orElse` case parseValidationEncodeResponseBytes (BS.pack out) of
                    Error e -> Just ("unreadable encode-program output: " ++ e)
                    Ok (Left refusal) -> Just ("unexpected refusal on multiSrc: " ++ refusal)
                    Ok (Right entries) ->
                        let names = map fst entries
                            required = ["addOne", "applyFn", "bump", "sumTo", "unwrapChoice", "function conversion addOne #1", "rule incGt", "main"]
                            missing = filter (`notElem` names) required
                            decodedCheck = case deserializeEntries entries of
                                Error e -> Just ("deserialize failed on multiSrc: " ++ e)
                                Ok _ -> Nothing
                            interpretedCheck = case toolProgram validationEntry `bindResult` eraseGhosts of
                                Error e -> Just ("checker build failed: " ++ e)
                                Ok checker -> testAssertEq (mapResult verdictProved (validateMirSubset checker prog)) (Ok (Just True))
                         in (if null missing then Nothing else Just ("multiSrc missing expected entries: " ++ show missing ++ " in " ++ show names))
                                `orElse` decodedCheck
                                `orElse` testAssertEq (validateCompiled prog) (Ok ())
                                `orElse` interpretedCheck
    r2 <- case programData physProg of
        Error e -> pure (Just e)
        Ok input -> do
            (code, out, err) <- runWithInputFull exe ("encode-program-physical\n" ++ input)
            pure $ testAssertEq (code, err) (ExitSuccess, "") `orElse` case parseValidationEncodeResponseBytes (BS.pack out) of
                Error e -> Just ("unreadable encode-program-physical output: " ++ e)
                Ok (Left refusal) -> Just ("unexpected refusal on physProg: " ++ refusal)
                Ok (Right entries) ->
                    testAssertEq (map fst entries) ["idGeneric", "main"]
                        `orElse` (case deserializeEntries entries of Error e -> Just e; Ok _ -> Nothing)
    pure (r1 `orElse` r2)
  where
    l = M.Local
    bb = M.BlockId
    int = M.Const . M.CInt
    set d = M.Assign (l d)
    physFn = M.Function "idGeneric" [l 1, l 2] (Just TInt)
        (Map.fromList [(l 0, M.LocalDecl TInt Nothing), (l 1, M.LocalDecl (TParam "T") (Just "x")), (l 2, M.LocalDecl TInt (Just "n"))])
        (Map.singleton (bb 0) (M.BasicBlock [set 0 (M.Use (M.Copy (l 2)))] M.Return))
        [] ["T"] [] [] [] M.emptySpec
    physMain = M.Function "main" [] (Just TInt) (Map.singleton (l 0) (M.LocalDecl TInt Nothing))
        (Map.singleton (bb 0) (M.BasicBlock
            [ M.Ghost Map.empty (M.GhostFunction "idGeneric" "idGeneric" False)
            , set 0 (M.Use (int 7))
            ] M.Return))
        [] [] [] [] [] M.emptySpec
    physProg = M.Program Map.empty (Map.singleton "idGeneric" physFn) physMain Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing
    multiSrc = unlines
        [ "struct Pos { v: Int } invariant [{ affirm v >= 0; }];"
        , "enum Choice { Num { n: Int }, Empty };"
        , "proof incGt(a) [{ affirm a >= 0; }] [{ affirm a + 1 > 0; }] { affirm a + 1 > 0; };"
        , "fn addOne(x: Int) -> Int [{ affirm x >= 0; }] [{ affirm return = x + 1; }] { return x + 1; };"
        , "fn bump(x: &mut Int) -> Int [{ affirm *x >= 0; }] [{ affirm *x = old(*x) + 1; }] { *x = *x + 1; return *x; };"
        , "fn applyFn(f: fn(x: Int) -> Int [{ affirm x >= 0; }] [{ affirm return >= x; }], v: Int) -> Int [{ affirm v >= 0; }] [{ affirm return >= v; }] { return f(v); };"
        , "fn sumTo(n: Int) -> Int [{ affirm n >= 0; }] {"
        , "    s = 0; i = 0;"
        , "    while i < n [{ affirm i >= 0; affirm i <= n; }] shrinks n - i { s = s + i; i = i + 1; };"
        , "    return s;"
        , "};"
        , "fn unwrapChoice(c: Choice) -> Int {"
        , "    if c is Choice::Num { return (c as Choice::Num).n; };"
        , "    return 0;"
        , "};"
        , "p = Pos { v: 2 };"
        , "x = p.v;"
        , "bump(&mut x);"
        , "a = applyFn(addOne, x);"
        , "b = sumTo(a);"
        , "c = unwrapChoice(Choice::Num { n: b });"
        , "return c;"
        ]

encodeProgramRefusalTest :: IO TestResult
encodeProgramRefusalTest = withProbe $ \exe -> do
    results <- mapM (checkCase exe) cases
    pure (foldr orElse Nothing results)
  where
    l = M.Local
    bb = M.BlockId
    int = M.Const . M.CInt
    set d = M.Assign (l d)
    okMain stmts = M.Function "main" [] (Just TInt) (Map.singleton (l 0) (M.LocalDecl TInt Nothing))
        (Map.singleton (bb 0) (M.BasicBlock (stmts ++ [set 0 (M.Use (int 0))]) M.Return))
        [] [] [] [] [] M.emptySpec
    mkProg fns mainFn = M.Program Map.empty (Map.fromList fns) mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing
    leafFn name = M.Function name [] (Just TInt) (Map.singleton (l 0) (M.LocalDecl TInt Nothing))
        (Map.singleton (bb 0) (M.BasicBlock [set 0 (M.Use (int 1))] M.Return))
        [] [] [] [] [] M.emptySpec
    mainWithParams = mkProg [] (M.Function "main" [l 1] (Just TInt)
        (Map.fromList [(l 0, M.LocalDecl TInt Nothing), (l 1, M.LocalDecl TInt (Just "x"))])
        (Map.singleton (bb 0) (M.BasicBlock [set 0 (M.Use (int 0))] M.Return))
        [] [] [] [] [] M.emptySpec)
    mainWithContract = mkProg [] (M.Function "main" [] (Just TInt) (Map.singleton (l 0) (M.LocalDecl TInt Nothing))
        (Map.singleton (bb 0) (M.BasicBlock [set 0 (M.Use (int 0))] M.Return))
        [] [] [] [] [] (M.emptySpec { M.specRequires = [S.ProofAssert (S.FApp (S.CTerm (builtinFunct (T.Rel T.Eq))) [S.CTerm (S.VInt 0), S.CTerm (S.VInt 0)])] }))
    dupNameProg = mkProg [("f#1", leafFn "f#1"), ("f#2", leafFn "f#2")]
        (okMain [M.Ghost Map.empty (M.GhostFunction "f#1" "f" False), M.Ghost Map.empty (M.GhostFunction "f#2" "f" False)])
    builtinNameProg = mkProg [("size", leafFn "size")]
        (okMain [M.Ghost Map.empty (M.GhostFunction "size" "size" False)])
    missingDefProg = mkProg [("orphan", leafFn "orphan")] (okMain [])
    missingCalleeFn = M.Function "caller" [] (Just TInt) (Map.singleton (l 0) (M.LocalDecl TInt Nothing))
        (Map.fromList
            [ (bb 0, M.BasicBlock [] (M.Call (M.Const (M.CFn "nope")) [] (l 0) (bb 1)))
            , (bb 1, M.BasicBlock [] M.Return)
            ])
        [] [] [] [] [] M.emptySpec
    missingCalleeProg = mkProg [("caller", missingCalleeFn)]
        (okMain [M.Ghost Map.empty (M.GhostFunction "caller" "caller" False)])
    divThunkFn = M.Function "divThunk" [l 1, l 2] (Just TInt)
        (Map.fromList [(l 0, M.LocalDecl TInt Nothing), (l 1, M.LocalDecl TInt (Just "cap")), (l 2, M.LocalDecl TInt (Just "x"))])
        (Map.singleton (bb 0) (M.BasicBlock [set 0 (M.Use (M.Copy (l 2)))] M.Return))
        [] [] [l 1] [] [] (M.emptySpec { M.specTermination = Just S.MayDiverge })
    boxedDivProg = mkProg [("divThunk", divThunkFn)]
        (M.Function "main" [] (Just TInt)
            (Map.fromList
                [ (l 0, M.LocalDecl TInt Nothing)
                , (l 1, M.LocalDecl TInt Nothing)
                , (l 2, M.LocalDecl (TBoxedClosure False (TFn [TInt] TInt)) Nothing)
                ])
            (Map.singleton (bb 0) (M.BasicBlock
                [ M.Ghost Map.empty (M.GhostFunction "divThunk" "divThunk" False)
                , set 1 (M.Use (int 0))
                , set 2 (M.PackClosure (M.Move (l 1)) "divThunk")
                , set 0 (M.Use (int 0))
                ] M.Return))
            [] [] [] [] [] M.emptySpec)
    physLogicalProg = M.Program Map.empty Map.empty
        (M.Function "main" [] (Just TInt)
            (Map.fromList [(l 0, M.LocalDecl TInt Nothing), (l 1, M.LocalDecl (TNamed "List" [T.ArgType TInt]) Nothing)])
            (Map.singleton (bb 0) (M.BasicBlock [set 0 (M.ListOp M.Length [M.Copy (l 1)])] M.Return))
            [] [] [] [] [] M.emptySpec)
        Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty (Map.fromList [("List", "List"), ("Box", "Box")]) Nothing
    cycleSrc = unlines
        [ "fn f(g: fn(Int) -> Int, x: Int) -> Int { return g(x); };"
        , "fn h(x: Int) -> Int { return f(h, x); };"
        , "return h(1);"
        ]
    cases =
        [ ("mainWithParams", False, Right mainWithParams, True, "a main function with parameters")
        , ("mainWithContract", False, Right mainWithContract, True, "a contract on the program itself")
        , ("dupName", False, Right dupNameProg, True, "two functions with one name")
        , ("builtinName", False, Right builtinNameProg, True, "a function named like a builtin")
        , ("missingDef", False, Right missingDefProg, True, "a function with no definition")
        , ("missingCallee", False, Right missingCalleeProg, True, "a definition of a function that is not there")
        , ("boxedDiverging", False, Right boxedDivProg, True, "a boxed closure cannot use a potentially diverging callable")
        , ("physLogical", True, Right physLogicalProg, True, "an operation in main")
        , ("indirectCycle", False, Left cycleSrc, False, "potential recursion through a function value in ")
        ]
    checkCase exe (label, physical, srcOrProg, exact, expectedMsg) = do
        let progRes = case srcOrProg of
                Right p -> Ok p
                Left src -> lowerSource False src
        case progRes of
            Error e -> pure (Just (label ++ ": compile failed: " ++ e))
            Ok prog -> case programData prog of
                Error e -> pure (Just (label ++ ": programData failed: " ++ e))
                Ok input -> do
                    let cmd = if physical then "encode-program-physical" else "encode-program"
                    (code, out, err) <- runWithInputFull exe (cmd ++ "\n" ++ input)
                    pure $ testAssertEq (code, err) (ExitSuccess, "") `orElse`
                        if exact
                            then testAssertEq out ("ERR: " ++ expectedMsg ++ "\n")
                            else if ("ERR: " ++ expectedMsg) `isPrefixOf` out
                                then Nothing
                                else Just (label ++ ": unexpected refusal output: " ++ show out)

obligationNoteTest :: IO TestResult
obligationNoteTest = withProbe $ \exe -> case compileSource noteSrc of
    Error e -> pure (Just e)
    Ok prog -> case programData prog of
        Error e -> pure (Just e)
        Ok input -> do
            (code, out, err) <- runWithInputFull exe ("encode-program\n" ++ input)
            case testAssertEq (code, err) (ExitSuccess, "") of
                Just failure -> pure (Just failure)
                Nothing -> case parseValidationEncodeResponseBytes (BS.pack out) `bindResult` either (Error . ("refused: " ++)) deserializeEntries of
                    Error e -> pure (Just ("encode/decode failed on noteSrc: " ++ e))
                    Ok entries -> do
                        let probes =
                                [ (fnName, bid, stp)
                                | (fnName, (MList blks, _, _)) <- entries
                                , MData _ bfields <- blks
                                , Just (MInt bidI) <- [lookup "id" bfields]
                                , let bid = fromIntegral bidI :: Int
                                      stepCount = case lookup "steps" bfields of Just (MList ss) -> length ss; _ -> 0
                                      checkCount = case lookup "end" bfields of
                                          Just (MData "ExecutionEnd::Loop" lfs) -> case lookup "checks" lfs of Just (MList cs) -> length cs; _ -> 0
                                          _ -> 0
                                      limit = max stepCount checkCount
                                , stp <- [0 .. limit]
                                ]
                        probed <- mapM (\(fnName, bid, stp) -> runWithInputFull exe ("obligation-note " ++ quote fnName ++ " " ++ show bid ++ " " ++ show stp ++ "\n" ++ input)) probes
                        let foundTexts = [drop 6 (takeWhile (/= '\n') o) | (ExitSuccess, o, "") <- probed, "FOUND " `isPrefixOf` o]
                            requiredSubs =
                                [ "x > 0"
                                , "value is Choice::Num"
                                , "size(list) > 0"
                                , "index >= 0"
                                , "index < size(list)"
                                , "the invariant i >= 0 of the loop at block "
                                , "that the measure of the loop at block "
                                ]
                            missingSubs = filter (\sub -> not (any (sub `isInfixOf`) foundTexts)) requiredSubs
                            extraNoneProbes = [("main", 999 :: Int, 0 :: Int), ("noSuchFn", 0, 0)]
                        noneResults <- mapM (\(fnName, bid, stp) -> do
                            res <- runWithInputFull exe ("obligation-note " ++ quote fnName ++ " " ++ show bid ++ " " ++ show stp ++ "\n" ++ input)
                            pure (testAssertEq res (ExitSuccess, "NONE\n", ""))) extraNoneProbes
                        endRes <- runWithInputFull exe ("obligation-note \"main\" 0 -1\n" ++ input)
                        let endCheck = case endRes of
                                (ExitSuccess, out, "") | "FOUND op:ExecutionEnd::" `isPrefixOf` out -> Nothing
                                other -> Just ("expected op:ExecutionEnd:: note for step -1, got " ++ show other)
                        pure $ (if null missingSubs then Nothing else Just ("obligationNoteTest missing expected note kinds: " ++ show missingSubs ++ " in " ++ show foundTexts))
                            `orElse` endCheck
                            `orElse` foldr orElse Nothing noneResults
  where
    noteSrc = unlines
        [ "enum Choice { Num { n: Int }, Empty };"
        , "fn checkAll(c: Choice, xs: &List<Int>, n: Int) -> Int [{ affirm size(xs) > 0; affirm n >= 0; }] {"
        , "    x = 5;"
        , "    affirm x > 0;"
        , "    h = first(xs);"
        , "    g = get(xs, 0);"
        , "    s = 0; i = 0;"
        , "    while i < n [{ affirm i >= 0; affirm i <= n; }] shrinks n - i { s = s + i; i = i + 1; };"
        , "    if c is Choice::Num { return (c as Choice::Num).n + h + g + s; };"
        , "    return h + g + s;"
        , "};"
        , "xs = [1, 2];"
        , "return checkAll(Choice::Num { n: 3 }, &xs, 2);"
        ]

validationPassProtocolParity :: IO TestResult
validationPassProtocolParity = pure $
    testAssertEq (validationEncodeRequest False sample) ("pass validation-encode\nprogram 2\n" ++ sample)
        `orElse` testAssertEq (validationEncodeRequest True sample) ("pass validation-encode physical\nprogram 2\n" ++ sample)
        `orElse` testAssertTrue (("pass validation-mono-encode\nprogram 2\n" ++ sample) `isPrefixOf` validationMonoEncodeRequest False sample)
        `orElse` testAssertTrue (("pass validation-mono-encode physical\nprogram 2\n" ++ sample) `isPrefixOf` validationMonoEncodeRequest True sample)
        `orElse` testAssertEq (validationNoteRequest False "fn \"a\"\30\n" 3 (-1) sample)
            ("pass validation-note \"fn \\x22a\\x22\\x1E\\x0A\" 3 -1\nprogram 2\n" ++ sample)
        `orElse` testAssertEq (validationNoteRequest True "main" 0 2 sample)
            ("pass validation-note physical \"main\" 0 2\nprogram 2\n" ++ sample)
        `orElse` testAssertTrue (("pass validation-mono-note \"f<2>\" 1 0\nprogram 2\n" ++ sample) `isPrefixOf` validationMonoNoteRequest False "f<2>" 1 0 sample)
        `orElse` testAssertTrue (("pass validation-mono-note physical \"f<2>\" 1 0\nprogram 2\n" ++ sample) `isPrefixOf` validationMonoNoteRequest True "f<2>" 1 0 sample)
        `orElse` testAssertEq (parseValidationEncodeResponse "OK 0\n") (Ok (Right []))
        `orElse` testAssertEq
            (parseValidationEncodeResponse "OK 2\nENTRY \"f\" 3\nabc\nENTRY \"g\\x1E\\x0A\\xC3\\xA9\" 5\n0\ni 1\n")
            (Ok (Right [("f", "abc"), ("g\30\n\233", "0\ni 1")]))
        `orElse` testAssertEq
            (parseValidationEncodeResponse "ERR \"a main function with parameters\"\n")
            (Ok (Left "a main function with parameters"))
        `orElse` testAssertEq
            (parseValidationEncodeResponse "ERR \"bad\\x1E\\x0A\\x22quote\\x22\\xC3\\xA9\"\n")
            (Ok (Left "bad\30\n\"quote\"\233"))
        `orElse` assertErr (parseValidationEncodeResponse "OK -1\n")
        `orElse` assertErr (parseValidationEncodeResponse "OK 0\ntrailing\n")
        `orElse` assertErr (parseValidationEncodeResponse "OK 1\nENTRY \"f\" -1\n\n")
        `orElse` assertErr (parseValidationEncodeResponse "OK 1\nENTRY \"f\" 5\nabc\n")
        `orElse` assertErr (parseValidationEncodeResponse "ERR unquoted\n")
        `orElse` assertErr (parseValidationEncodeResponse "ERR \"a\"\nextra\n")
        `orElse` testAssertEq (parseValidationNoteResponse "NONE\n") (Ok Nothing)
        `orElse` testAssertEq (parseValidationNoteResponse "NOTE \"x > 0\"\n") (Ok (Just "x > 0"))
        `orElse` testAssertEq
            (parseValidationNoteResponse "NOTE \"bad\\x1E\\x0A\\x22note\\x22\\xC3\\xA9\"\n")
            (Ok (Just "bad\30\n\"note\"\233"))
        `orElse` assertErr (parseValidationNoteResponse "NOTE unquoted\n")
        `orElse` assertErr (parseValidationNoteResponse "NOTE \"x > 0\"\nextra\n")
        `orElse` assertErr (parseValidationNoteResponse "BAD\n")
  where
    sample = "tersus-mir 3\ndata 0\n"
    assertErr (Error _) = Nothing
    assertErr (Ok v) = Just ("expected parse failure, got Ok " ++ show v)

emitterValidationPassTest :: IO TestResult
emitterValidationPassTest = do
    available <- clangAvailable
    if not available then pure Nothing else do
        selected <- emitterIdentity
        case selected of
            Error e -> pure (Just ("emitterIdentity: " ++ e))
            Ok producer -> do
                let emitter = emitterForIdentity producer
                r1 <- checkEncodeNonMono emitter False nonMonoSrc
                r2 <- checkEncodePhysical emitter
                r3 <- checkEncodeMono emitter monoSrc
                r4 <- checkRefusalControlBytes emitter
                r5 <- checkNoteNonMono emitter
                r6 <- checkNoteMono emitter
                r7 <- checkCompiledVsInterpreted
                pure (foldr orElse Nothing [r1, r2, r3, r4, r5, r6, r7])
  where
    l = M.Local
    bb = M.BlockId
    int = M.Const . M.CInt
    set d = M.Assign (l d)
    nonMonoSrc = unlines
        [ "struct Pos { v: Int } invariant [{ affirm v >= 0; }];"
        , "fn addOne(x: Int) -> Int [{ affirm x >= 0; }] [{ affirm return = x + 1; }] { return x + 1; };"
        , "p = Pos { v: 2 };"
        , "return addOne(p.v);"
        ]
    monoSrc = unlines
        [ "fn count<n>(a: Array<Int, n>) -> Int [{ }] [{ affirm return = n; }] { affirm size(a) = n; return n; };"
        , "return count(#[1, 2]);"
        ]
    noteSrc = unlines
        [ "fn checkPos(x: Int) -> Int [{ affirm x > 0; }] { affirm x > 0; return x; };"
        , "return checkPos(1);"
        ]
    monoNoteSrc = unlines
        [ "fn countPos<n>(a: Array<Int, n>, x: Int) -> Int [{ affirm x > 0; }] [{ affirm return >= n; }] {"
        , "    affirm size(a) = n;"
        , "    affirm x > 0;"
        , "    return n + x;"
        , "};"
        , "return countPos(#[1, 2], 3);"
        ]
    checkEncodeNonMono emitter physical src = case compileSource src of
        Error e -> pure (Just e)
        Ok prog -> case programData prog of
            Error e -> pure (Just e)
            Ok mirText -> do
                actual <- runValidationEncodePassBytesWith emitter (validationEncodeRequest physical mirText)
                pure $ case actual of
                    Error e -> Just e
                    Ok (Left refusal) -> Just ("unexpected refusal: " ++ refusal)
                    Ok (Right entries) ->
                        testAssertTrue ("addOne" `elem` map fst entries && "main" `elem` map fst entries)
                            `orElse` (case deserializeEntries entries of Error e -> Just e; Ok _ -> Nothing)
    checkEncodePhysical emitter = case programData physProg of
        Error e -> pure (Just e)
        Ok mirText -> do
            actual <- runValidationEncodePassBytesWith emitter (validationEncodeRequest True mirText)
            pure $ case actual of
                Error e -> Just e
                Ok (Left refusal) -> Just ("unexpected physical refusal: " ++ refusal)
                Ok (Right entries) ->
                    testAssertEq (map fst entries) ["idGeneric", "main"]
                        `orElse` (case deserializeEntries entries of Error e -> Just e; Ok _ -> Nothing)
      where
        physFn = M.Function "idGeneric" [l 1, l 2] (Just TInt)
            (Map.fromList [(l 0, M.LocalDecl TInt Nothing), (l 1, M.LocalDecl (TParam "T") (Just "x")), (l 2, M.LocalDecl TInt (Just "n"))])
            (Map.singleton (bb 0) (M.BasicBlock [set 0 (M.Use (M.Copy (l 2)))] M.Return))
            [] ["T"] [] [] [] M.emptySpec
        physMain = M.Function "main" [] (Just TInt) (Map.singleton (l 0) (M.LocalDecl TInt Nothing))
            (Map.singleton (bb 0) (M.BasicBlock
                [ M.Ghost Map.empty (M.GhostFunction "idGeneric" "idGeneric" False)
                , set 0 (M.Use (int 7))
                ] M.Return))
            [] [] [] [] [] M.emptySpec
        physProg = M.Program Map.empty (Map.singleton "idGeneric" physFn) physMain Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing
    checkEncodeMono emitter src = case lowerSource False src of
        Error e -> pure (Just e)
        Ok raw -> do
            rLogical <- checkOne False raw
            rPhysical <- checkOne True raw
            pure (rLogical `orElse` rPhysical)
      where
        checkOne physical raw = case validationView physical raw of
            Left e -> pure (Just ("validationView failed: " ++ e))
            Right view -> case programData view of
                Error e -> pure (Just e)
                Ok mirText -> do
                    actual <- runValidationEncodePassBytesWith emitter (validationMonoEncodeRequest physical mirText)
                    pure $ case actual of
                        Error e -> Just e
                        Ok (Left refusal) -> Just ("unexpected mono refusal: " ++ refusal)
                        Ok (Right entries) ->
                            testAssertTrue ("count<2>" `elem` map fst entries)
                                `orElse` (case deserializeEntries entries of Error e -> Just e; Ok _ -> Nothing)
    checkRefusalControlBytes emitter = case programData badProg of
        Error e -> pure (Just e)
        Ok mirText -> do
            actual <- runValidationEncodePassWith emitter (validationEncodeRequest False mirText)
            pure (testAssertEq actual (Ok (Left ("an operation in " ++ badName))))
      where
        badName = "bad\30\nfn"
        badFn = M.Function badName [l 1] (Just TInt)
            (Map.fromList [(l 0, M.LocalDecl TInt Nothing), (l 1, M.LocalDecl TInt (Just "x"))])
            (Map.singleton (bb 0) (M.BasicBlock [set 0 (M.Use (M.Move (l 1)))] M.Return))
            [] [] [] [] [] M.emptySpec
        badMain = M.Function "main" [] (Just TInt) (Map.singleton (l 0) (M.LocalDecl TInt Nothing))
            (Map.singleton (bb 0) (M.BasicBlock
                [ M.Ghost Map.empty (M.GhostFunction badName badName False)
                , set 0 (M.Use (int 0))
                ] M.Return))
            [] [] [] [] [] M.emptySpec
        badProg = M.Program Map.empty (Map.singleton badName badFn) badMain Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing
    probesOf entries =
        [ (fnName, bid, stp)
        | (fnName, (MList blks, _, _)) <- entries
        , MData _ bfields <- blks
        , Just (MInt bidI) <- [lookup "id" bfields]
        , let bid = fromIntegral bidI
              stepCount = case lookup "steps" bfields of Just (MList ss) -> length ss; _ -> 0
        , stp <- [0 .. stepCount]
        ]
    checkNoteNonMono emitter = case compileSource noteSrc of
        Error e -> pure (Just e)
        Ok prog -> case programData prog of
            Error e -> pure (Just e)
            Ok mirText -> do
                encoded <- runValidationEncodePassBytesWith emitter (validationEncodeRequest False mirText)
                case encoded `bindResult` either (Error . ("refused: " ++)) deserializeEntries of
                    Error e -> pure (Just e)
                    Ok entries -> do
                        notes <- mapM (\(fnName, bid, stp) -> runValidationNotePassWith emitter (validationNoteRequest False fnName bid stp mirText)) (probesOf entries)
                        let found = [t | Ok (Just t) <- notes]
                        miss <- runValidationNotePassWith emitter (validationNoteRequest False "main" 999 0 mirText)
                        pure $ testAssertTrue (any ("x > 0" `isInfixOf`) found)
                            `orElse` testAssertEq miss (Ok Nothing)
    checkNoteMono emitter = case lowerSource False monoNoteSrc of
        Error e -> pure (Just e)
        Ok raw -> case validationView False raw of
            Left e -> pure (Just ("validationView failed: " ++ e))
            Right view -> case programData view of
                Error e -> pure (Just e)
                Ok mirText -> do
                    encoded <- runValidationEncodePassBytesWith emitter (validationMonoEncodeRequest False mirText)
                    case encoded `bindResult` either (Error . ("refused: " ++)) deserializeEntries of
                        Error e -> pure (Just e)
                        Ok entries -> do
                            let targetProbes = [(fnName, bid, stp) | (fnName, bid, stp) <- probesOf entries, fnName == "countPos<2>"]
                            notes <- mapM (\(fnName, bid, stp) -> runValidationNotePassWith emitter (validationMonoNoteRequest False fnName bid stp mirText)) targetProbes
                            let found = [t | Ok (Just t) <- notes]
                            miss <- runValidationNotePassWith emitter (validationMonoNoteRequest False "countPos<2>" 999 0 mirText)
                            pure $ testAssertTrue (any ("x > 0" `isInfixOf`) found)
                                `orElse` testAssertEq miss (Ok Nothing)
    checkCompiledVsInterpreted = case toolProgram validationEntry `bindResult` eraseGhosts of
        Error e -> pure (Just ("checker build failed: " ++ e))
        Ok checker ->
            let validProg = lowerSource True "proof incPos(a) [{ affirm a >= 0; }] [{ affirm a + 1 > 0; }] { affirm a + 1 > 0; }; x = 2; rewrite incPos x; affirm x + 1 > 0; return x;"
                badProg = lowerSource True "fn bad(x: Int) -> Int [{ }] [{ affirm return = x; }] { return x + 1; }; return bad(1);"
             in pure $ case (validProg, badProg) of
                    (Ok okMir, Ok badMir) ->
                        testAssertEq (validateCompiled okMir) (Ok ())
                            `orElse` testAssertEq (mapResult verdictProved (validateMirSubset checker okMir)) (Ok (Just True))
                            `orElse` (case (validateCompiled badMir, validateMirSubset checker badMir) of
                                (Error e, Ok (Unproved _)) | "Could not prove: return = x" `isInfixOf` e -> Nothing
                                other -> Just ("unexpected compiled/interpreted mismatch on badProg: " ++ show (fst other, mapResult verdictProved (snd other))))
                    (Error e, _) -> Just e
                    (_, Error e) -> Just e
