module TestMirEncodeCore (testMirEncodeCore) where

import Control.Concurrent.MVar (MVar, newMVar)
import Data.Char (toLower)
import Data.List (isInfixOf, isPrefixOf, sortOn)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import System.Exit (ExitCode (..))
import System.IO.Unsafe (unsafePerformIO)

import AstData (readParsed)
import Bootstrap (cachedSeed, compilerSnapshotHash, llvmOfOwned)
import Compile (lowerSource)
import DataCodec (quote)
import EmitterProvenance (emitterSourcesMatch)
import FieldPaths (fieldPaths)
import qualified Mir as M
import MirData (readCheckedLowered)
import MirEval (MirValue (..))
import MirHousekeeping (emitterForIdentity, emitterIdentity, ownedToolWith)
import MirMono (monomorphizeForValidation)
import MirMoves (liveness)
import MirPass
    ( parseValidationEncodeResponse
    , parseValidationNoteResponse
    , programData
    , runValidationEncodePassWith
    , runValidationNotePassWith
    , validationEncodeRequest
    , validationMonoEncodeRequest
    , validationMonoNoteRequest
    , validationNoteRequest
    )
import Native (buildExecutableFast, cachedProgram, runWithInputFull, runtimeIdentity)
import Pipeline (compileSource, validatedSource)
import Pretty (renderExpression, renderType, renderVarProof)
import SelfHostedMir (aliasEffectsForTest, candidateInputsForTest, candidateResultForTest, candidateRoundForTest, candidateStatementsForTest, encodePrepared, heldParamsForTest, invariantParentsForTest, literalListLength, localReferenceLeavesForTest, obligationNotePrepared, retainValidationTemplates, trackedBorrowsForTest, validationLivenessForTest, validationView, worldReadersForTest)
import StdLib (builtinFunct)
import qualified Syntax as S
import TestHarness
import TestMirReader (programExecutable)
import TestNative (clangAvailable)
import Types (Type (..))
import qualified Types as T
import Utils
import ValidatorNative (prepareEncodedTexts)

testMirEncodeCore :: Test
testMirEncodeCore = TestList "testMirEncodeCore"
    [ TestCase "wire serializer and constant-term allocation match ValidatorNative.serializeValue byte-for-byte" wireParity
    , TestCase "fieldPaths matches Haskell FieldPaths across nested structs, enums, and containers" fieldPathsParity
    , TestCase "static analyses summarize loops, borrows, conversions, and indirect cycles" analysisParity
    , TestCase "tracked borrows prune mixed assignments and transitive dependencies" (trackedBorrowParity "assignments")
    , TestCase "tracked call results follow only copied arguments of direct identity callees" (trackedBorrowParity "calls")
    , TestCase "alias escapes preserve lender operands, slot types, and ordered duplicate paths" (aliasEffectsParity "leaks")
    , TestCase "alias writes and calls conservatively invalidate held values in Haskell order" (aliasEffectsParity "main")
    , TestCase "local liveness follows sparse numeric CFG edges and kills call destinations" (localLivenessParity "cfg")
    , TestCase "local liveness includes Peek, indexed reference and TakeField reads" (localLivenessParity "main")
    , TestCase "held parameters preserve ordered leaves, successful empty results, and refusals" heldParamsParity
    , TestCase "literal list lengths and local reference leaves match decoded MIR3" localReferenceLeavesParity
    , TestCase "candidate input refusals and unstable index locals match decoded MIR3" candidateInputsParity
    , TestCase "candidate seeds and the ordered statement sweep match decoded MIR3" candidateStatementsParity
    , TestCase "candidate calls use the full statement sweep and numeric call order" candidateRoundParity
    , TestCase "candidate closure, Haskell ordering, and modelled refusals match decoded MIR3" candidateResultParity
    , TestCase "invariant parents match decoded MIR3 across tuples, invariants, calls, and fixed-point closure" invariantParentsParity
    , TestCase "world and input readers match decoded MIR3 across Phase 6 ops, dispatch stubs, and transitive closure" worldReadersParity
    , TestCase "validation liveness observes ghost uses, loop invariants and return outputs" validationLivenessParity
    , TestCase "arithmetic proof rule matches the Haskell encoder byte-for-byte" proofRuleParity
    , TestCase "rule inputs, definitions, body and outputs match the Haskell encoder byte-for-byte" ruleClausesParity
    , TestCase "list and array literals, size and get match the Haskell proof encoder byte-for-byte" sequenceProofParity
    , TestCase "checked forall uses the same scoped symbolic steps as Haskell" checkedForallParity
    , TestCase "assumed forall captures free locals and emits the same template as Haskell" assumedForallParity
    , TestCase "assumed forall emits constant sequence facts before registering its template" sequenceForallParity
    , TestCase "an unrepresentable forall template leaves no steps or term allocations" templateRollbackParity
    , TestCase "sequence operations in proofs preserve Haskell checks and term allocation" sequenceOperationsParity
    , TestCase "variant assumptions, casts and checked forall bodies match Haskell" variantProofParity
    , TestCase "all pointer builtin specs preserve parameter and clause order" builtinSpecParity
    , TestCase "permission accessors emit applications and array size facts in Haskell order" accessorProofParity
    , TestCase "scalar blocks serialize in numeric order with shared literal IDs" scalarBlockOrderParity
    , TestCase "boolean branches and non-main returns match Haskell" scalarBranchParity
    , TestCase "scalar arithmetic preserves division and remainder checks before applications" scalarArithmeticParity
    , TestCase "scalar comparisons preserve operand snapshots before a branch" scalarComparisonParity
    , TestCase "address ops snapshot overwritten arguments before emitting contracts" addressOperandParity
    , TestCase "uninit operations keep constructor tags and contract steps" uninitStatementParity
    , TestCase "block allocation, write/drop frame steps, read, take, cast, and assumeShared match Haskell" blockLifecycleParity
    , TestCase "block split, join, resize, and dropRange match Haskell" blockSplitJoinResizeParity
    , TestCase "bitwise and shift statements and proofs match Haskell" bitwiseShiftParity
    , TestCase "phase 6 raw memory, syscall, and IO listops match Haskell" systemIoListOpParity
    , TestCase "byte and fixed-width narrow/fromByte operations and word type facts match Haskell" wordNarrowParity
    , TestCase "block assertions use the statement's current proof environment" blockAssertionParity
    , TestCase "block proof definitions retain their value when source locals change" blockDefinitionParity
    , TestCase "scalar contracts preserve entry assumptions and checks on each return" scalarContractParity
    , TestCase "block literal facts preserve first-use and nested sequence order" literalBlockParity
    , TestCase "builtin rewrites preserve proof steps in blocks and rules" builtinRewriteParity
    , TestCase "user rewrites in scalar blocks and contracts match Haskell byte-for-byte" userRewriteBlockParity
    , TestCase "user rewrites inside proof rules match Haskell across inputs and bodies" userRewriteRuleParity
    , TestCase "user rewrites refuse forall arguments and arity mismatches" userRewriteRefusalParity
    , TestCase "scalar calls snapshot arguments before checking and applying contracts" scalarCallParity
    , TestCase "struct construction with invariants, field reads, and struct parameters match Haskell" structCompositeParity
    , TestCase "enum construction, 2-variant and 3-variant cascading switches, and as casts match Haskell" enumSwitchParity
    , TestCase "list, array, and box sequence operations match Haskell byte-for-byte" sequenceOpsParity
    , TestCase "size-parameterized arrays, NewArray, FromList, and leaf calls match Haskell" sizeParamArrayParity
    , TestCase "composite encoder refuses MakeList and mismatched NewArray size parameter" compositeRefusalParity
    , TestCase "scalar counting loops match Haskell for mode 0, mode 1, and word ranges" loopCountingParity
    , TestCase "general counting variants, invariant definitions, and compound loop conditions match Haskell" loopCompoundVariantParity
    , TestCase "diverging loops and loop-header call conditions match Haskell" loopDivergeAndCallCondParity
    , TestCase "loops with forall invariants emit sequence facts, templates, and scoped checks like Haskell" loopForallInvariantParity
    , TestCase "scalar encoder refuses a move or a dead unreachable block without output" scalarBlockRefusalParity
    , TestCase "recursive calls, parameter reassignment, and exported contract definitions match Haskell" recursiveCallsReassignExportsParity
    , TestCase "builtin and contract-carrying indirect calls and conversion witnesses match Haskell" indirectBuiltinWitnessParity
    , TestCase "proof-term function calls and lambda forall instantiations match Haskell" proofCallsAndLambdaInstParity
    , TestCase "proof rendering and obligation notes match Pretty.hs and SelfHostedMir byte-for-byte" prettyProofNotesParity
    , TestCase "local borrows, reborrows, indexed and invariant struct writes match Haskell byte-for-byte" referenceLocalBorrowParity
    , TestCase "mutable and held parameters with old() and caller updates match Haskell byte-for-byte" referenceMutParamParity
    , TestCase "joined mutable references and alternativeWrites invariant checks match Haskell byte-for-byte" referenceJoinedParity
    , TestCase "from-returning calls and loops with rebound views and heldOnly locals match Haskell byte-for-byte" referenceFromAndLoopParity
    , TestCase "program-level encoder matches encodePrepared across structs, enums, loops, refs, calls, witnesses, rules, and main" encodeProgramMultiParity
    , TestCase "program-level encoder matches encodePrepared refusal order and exact messages" encodeProgramRefusalParity
    , TestCase "obligation-note probe matches obligationNotePrepared across assertions, casts, first renote, loop invariants, and measures" obligationNoteParity
    , TestCase "validation encode and note request builders and response parsers handle OK, ERR, NOTE, NONE, escapes, and malformed replies" validationPassProtocolParity
    , TestCase "emitter validation-encode and validation-note passes match Haskell across non-mono, mono, refusals, notes, and worker framing" emitterValidationPassParity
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

wireParity :: IO TestResult
wireParity = withProbe $ \exe -> do
    r <- runWithInputFull exe "wire-test\nunused\n"
    -- Mirrors SelfHostedMir.literal (CList [CInt 10, CBool True]) + contextOf:
    -- 0: CInt 10, 1: CBool True, 2: CInt 2 (len), 3: list term, 4: CInt 0 (idx 0), 5: CInt 1 (idx 1)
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
    pure $ case prepareEncodedTexts (Right [("ctx", (MList [], expectedCtx, 0))]) of
        Error e -> Just e
        Ok [(_, serialized)] ->
            -- prepareEncodedTexts prepends "0\n" and appends "l 0 " for empty blocks
            let expectedWire = drop 2 (take (length serialized - 4) serialized)
             in testAssertEq r (ExitSuccess, "3\n" ++ expectedWire ++ "\n", "")
        Ok other -> Just ("unexpected serialized list: " ++ show other)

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

trackedBorrowParity :: String -> IO TestResult
trackedBorrowParity name = withProbe $ \exe -> case trackedBorrowFixture name of
    Error e -> pure (Just e)
    Ok (input, expected) -> do
        actual <- runWithInputFull exe ("tracked-borrows " ++ name ++ "\n" ++ input)
        pure (testAssertEq actual (ExitSuccess, expected, ""))

trackedBorrowFixture :: String -> Result (String, String) String
trackedBorrowFixture name = scalarFixture id program `bindResult` \(input, decoded) ->
    let actual = trackedBorrowsForTest decoded (M.progFunctions decoded Map.! name)
        expected = Map.fromList [(l d, (l root, path)) | (d, root, path) <- survivors]
        projected = mainFn { M.fnBlocks = Map.singleton (bb 0) (M.BasicBlock
            [M.Assign d (M.Borrow root path False) | (d, (root, path)) <- Map.toAscList actual] M.Return) }
    in if actual /= expected
        then Error ("Unexpected Haskell tracked borrows: " ++ show actual ++ "; expected " ++ show expected)
        else mapResult (\wire -> (input, unlines (filter ("assign " `isPrefixOf`) (lines wire))))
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
    direct callee arg d b = M.Call (M.Const (M.CFn callee)) [M.Const (M.CInt 0), arg] (l d) (bb b)
    callee n ty origins = (fn n [l 7, l 4] ref (Map.fromList
        [(l 0, localDecl ref), (l 7, M.LocalDecl TInt (Just "n")), (l 4, M.LocalDecl ty (Just "r"))])
        [M.BasicBlock [] M.Return]) { M.fnFrom = origins, M.fnSpec = M.emptySpec { M.specFrom = ["r"] } }
    functions = [statements, calls, callee "identity" ref [l 4], callee "fieldResult" (TRef pair) [l 4], callee "wrongOrigin" ref [l 7]]
    program = M.Program (Map.singleton "Pair" (M.StructDecl [("items", TArrayOf TInt (T.SizeConst 2)), ("value", TInt)]))
        (Map.fromList [(M.fnName f, f) | f <- functions]) mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing
    survivors = case name of
        "assignments" -> [(8, 10, [])] ++ [(d, 1, pathToItem) | d <- [3, 10, 19, 20, 22]]
        _ -> (21, 1, []) : [(d, 1, pathToItem) | d <- [3, 10]]

aliasEffectsParity :: String -> IO TestResult
aliasEffectsParity name = withProbe $ \exe -> case aliasEffectsFixture name of
    Error e -> pure (Just e)
    Ok (input, expected) -> do
        actual <- runWithInputFull exe ("alias-effects " ++ name ++ "\n" ++ input)
        pure (testAssertEq actual (ExitSuccess, expected, ""))

aliasEffectsFixture :: String -> Result (String, String) String
aliasEffectsFixture name = scalarFixture id aliasEffectsProgram `bindResult` \(input, decoded) ->
    let fn = if name == "main" then M.progMain decoded else M.progFunctions decoded Map.! name
        (escaped, paths, unplaced, refRoots, holders, calls, writes) = aliasEffectsForTest decoded fn
        local (M.Local n) = show n
        row prefix ls = unwords (prefix : map local ls)
        path ps = unwords (show (length ps) : map step ps)
        step (M.RefField owner field) = unwords ["field", quote owner, quote field]
        step (M.RefIndex (M.Copy l)) = "index copy " ++ local l
        step (M.RefIndex (M.Move l)) = "index move " ++ local l
        step (M.RefIndex (M.Const (M.CInt n))) = "index const int " ++ show n
        step other = error ("Unexpected index in alias fixture: " ++ show other)
        rows = [row "escaped" (Set.toAscList escaped), row "unplaced" (Set.toAscList unplaced),
                row "ref-roots" (Set.toAscList refRoots), row "holders" (Set.toAscList holders)]
            ++ ["path " ++ local l ++ " " ++ path ps | (l, pss) <- Map.toAscList paths, ps <- pss]
            ++ [row ("call " ++ show b) ls | (M.BlockId b, ls) <- Map.toAscList calls]
            ++ concat [[unwords ["target", local l, local top, if placed then "1" else "0", path ps],
                        row ("stale " ++ local l) stale, row ("reach " ++ local l) reach]
                      | (l, (top, ps, placed), stale, reach) <- writes]
        checks = if name == "main"
            then ["escaped 7 8 30 40", "unplaced 7 27 29 30", "ref-roots 27 30", "holders 26 27 29",
                  "call 0", "call 2 40 7 27 29 30 8", "call 10", "call 20 7 8 27 29 30 40", "call 30", "call 40 7 8 27 29 30 40", "call 50",
                  "target 31 30 0 0", "reach 31 30 7 8 27 29 40", "reach 7 7 27 29 30"]
            else ["escaped 1 3 4 5", "holders 22 23 25 26", "unplaced 23 24 25 26", "ref-roots 23",
                  "path 1 3 field \"Owner\" \"items\" index copy 2 field \"Leaf\" \"value\"",
                  "stale 1 23 24 25 26", "target 12 1 1 2 field \"Owner\" \"items\" index copy 2"]
    in case filter (`notElem` rows) checks of
        [] -> Ok (input, unlines rows)
        missing -> Error ("Unexpected Haskell alias summary: missing " ++ show missing ++ " in " ++ show rows)

aliasEffectsProgram :: M.Program
aliasEffectsProgram = M.Program types functions mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing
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
localLivenessFixture name = scalarFixture id program `bindResult` \(input, decoded) ->
    let fn = if name == "main" then M.progMain decoded else M.progFunctions decoded Map.! name
        (afters, outs) = liveness fn
    in Ok (input, formatLiveness (afters, outs))
  where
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
    program = M.Program Map.empty (Map.singleton "cfg" cfg) mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing

formatLiveness :: (Map.Map M.BlockId [Set.Set M.Local], Map.Map M.BlockId (Set.Set M.Local)) -> String
formatLiveness (afters, outs) = unlines (concatMap rows (Map.toAscList outs))
  where
    row prefix index locals = unwords (prefix : show index : [show n | M.Local n <- Set.toAscList locals])
    rows (bid@(M.BlockId n), out) = row "out" n out : zipWith (row "after") [0 :: Int ..] (afters Map.! bid)

validationLivenessParity :: IO TestResult
validationLivenessParity = withProbe $ \exe -> case validationLivenessFixtures of
    Error e -> pure (Just e)
    Ok (input, cases) -> do
        failures <- mapM (compareCase exe input) cases
        pure (foldr orElse Nothing failures)
  where
    compareCase exe input (name, expected) = do
        actual <- runWithInputFull exe ("validation-liveness " ++ name ++ "\n" ++ input)
        pure (fmap ((name ++ ": ") ++) (testAssertEq actual (ExitSuccess, expected, "")))

validationLivenessFixtures :: Result (String, [(String, String)]) String
validationLivenessFixtures = scalarFixture id program `bindResult` \(input, decoded) ->
    mapResult ((,) input) (flatResultMap (checkOracle decoded) cases)
  where
    checkOracle decoded (f, rows) =
        let name = M.fnName f
            target = if name == "main" then M.progMain decoded else M.progFunctions decoded Map.! name
            actual = validationLivenessForTest decoded target
            expected = (Map.fromList [(bb b, map localSet after) | (b, after, _) <- rows],
                        Map.fromList [(bb b, localSet out) | (b, _, out) <- rows])
        in if actual == expected then Ok (name, formatLiveness actual)
           else Error (name ++ ": Haskell validation liveness:\n" ++ formatLiveness actual ++ "Wanted:\n" ++ formatLiveness expected)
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
        mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing

heldParamsParity :: IO TestResult
heldParamsParity = withProbe $ \exe -> case heldParamsFixtures of
    Error e -> pure (Just e)
    Ok (input, cases) -> do
        failures <- mapM (compareCase exe input) cases
        pure (foldr orElse Nothing failures)
  where
    compareCase exe input (name, expected) = do
        actual <- runWithInputFull exe ("held-params " ++ T.quoteWireName name ++ "\n" ++ input)
        pure (fmap ((name ++ ": ") ++) (testAssertEq actual (ExitSuccess, expected, "")))

heldParamsFixtures :: Result (String, [(String, String)]) String
heldParamsFixtures = scalarFixture id program `bindResult` \(input, decoded) ->
    mapResult ((,) input) (flatResultMap (checkOracle decoded) cases)
  where
    checkOracle decoded (f, expected) =
        let name = M.fnName f
            target = if name == "main" then M.progMain decoded else M.progFunctions decoded Map.! name
            actual = heldParamsForTest decoded target
        in if actual == expected then Ok (name, format actual)
           else Error (name ++ ": Haskell heldParams returned " ++ show actual ++ "; wanted " ++ show expected)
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
        Map.empty Map.empty Map.empty Map.empty Map.empty (Map.singleton "Box" "StorageBox") Nothing

localReferenceLeavesParity :: IO TestResult
localReferenceLeavesParity = withProbe $ \exe -> case localReferenceLeavesFixtures of
    Error e -> pure (Just e)
    Ok (input, cases) -> do
        failures <- mapM (compareCase exe input) cases
        pure (foldr orElse Nothing failures)
  where
    compareCase exe input (request, expected) = do
        actual <- runWithInputFull exe (request ++ "\n" ++ input)
        pure (fmap ((request ++ ": ") ++) (testAssertEq actual (ExitSuccess, expected, "")))

localReferenceLeavesFixtures :: Result (String, [(String, String)]) String
localReferenceLeavesFixtures = scalarFixture reorderBlocks program `bindResult` \(input, decoded) ->
    let fn = M.progMain decoded
        lengths = [check ("list-length main " ++ row) (literalListLength fn op) expected (maybe "NONE\n" ((++ "\n") . show))
                  | (row, op, expected) <- lengthCases]
        leaves = [check ("local-reference-leaves main " ++ show i) (localReferenceLeavesForTest decoded fn (l i)) expected formatLeaves
                 | (i, expected) <- leafCases]
    in mapResult ((,) input) (flatResultMap id (lengths ++ leaves))
  where
    check request actual expected format
        | actual == expected = Ok (request, format actual)
        | otherwise = Error (request ++ ": Haskell returned " ++ show actual ++ "; wanted " ++ show expected)
    formatLeaves Nothing = "NONE\n"
    formatLeaves (Just leaves) = unlines ("OK" :
        [unwords (show (length path) : concatMap stepTokens path ++ T.typeTokens ty) | (path, ty) <- leaves])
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
        [("const list 2 list 1 int 4 int 5", constant [M.CList [int 4], int 5], Just 2)
        , ("const list 0", constant [], Just 0)
        , ("const array 0", M.Const (M.CArray []), Nothing)
        , ("move 4", m 4, Just 3)] ++
        [("copy " ++ show i, c i, expected) | (i, expected) <-
            [(1, Just 2), (3, Just 3), (5, Just 2), (6, Just 0), (7, Nothing), (8, Nothing), (9, Nothing)
            , (10, Nothing), (11, Nothing), (12, Nothing), (13, Nothing), (16, Just 2), (17, Nothing)
            , (18, Just 1), (31, Just 1), (99, Nothing)]]
    leafCases =
        [(1, ints 2), (2, Just [at 0 sr, at 1 sr]), (3, ints 3), (4, ints 3), (5, ints 2), (6, Just [])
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
    program = M.Program types Map.empty mainFn Map.empty Map.empty Map.empty Map.empty Map.empty
        (Map.singleton "List" "StorageList") Nothing

candidateInputsParity :: IO TestResult
candidateInputsParity = withProbe $ \exe -> case candidateInputFixtures of
    Error e -> pure (Just e)
    Ok (input, cases) -> foldr orElse Nothing <$> mapM (compareCase exe input) cases
  where
    compareCase exe input (name, expected) = do
        actual <- runWithInputFull exe ("candidate-inputs " ++ T.quoteWireName name ++ "\n" ++ input)
        pure (fmap ((name ++ ": ") ++) (testAssertEq actual (ExitSuccess, expected, "")))

candidateInputFixtures :: Result (String, [(String, String)]) String
candidateInputFixtures = scalarFixture id program `bindResult` \(input, decoded) ->
    mapResult ((,) input) (flatResultMap (checkOracle decoded) cases)
  where
    checkOracle decoded (f, expected) =
        let name = M.fnName f
            target = if name == "main" then M.progMain decoded else M.progFunctions decoded Map.! name
            actual = fmap (map (\(M.Local i) -> i) . Set.toAscList) (candidateInputsForTest decoded target)
            format = maybe "NONE\n" (\ids -> unwords ("OK" : map show ids) ++ "\n")
         in if actual == expected then Ok (name, format actual)
            else Error (name ++ ": Haskell candidate inputs returned " ++ show actual ++ "; wanted " ++ show expected)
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
    program = M.Program types functions mainFn Map.empty Map.empty Map.empty Map.empty Map.empty
        (Map.fromList [("List", "StorageList"), ("Box", "StorageBox")]) Nothing

candidateStatementsParity, candidateRoundParity :: IO TestResult
candidateStatementsParity = candidatePassParity "candidate-statements" candidateStatementFixtures
candidateRoundParity = candidatePassParity "candidate-round" candidateRoundFixtures

candidatePassParity :: String -> Result (String, [(String, String)]) String -> IO TestResult
candidatePassParity mode fixtures = withProbe $ \exe -> case fixtures of
    Error e -> pure (Just e)
    Ok (input, cases) -> foldr orElse Nothing <$> mapM (compareCase exe input) cases
  where
    compareCase exe input (name, expected) = do
        actual <- runWithInputFull exe (mode ++ " " ++ T.quoteWireName name ++ "\n" ++ input)
        pure (fmap ((name ++ ": ") ++) (testAssertEq actual (ExitSuccess, expected, "")))

candidateRows :: Maybe (Map.Map M.Local [(M.Local, Maybe [M.RefStep])], [((M.Local, [M.RefStep]), [(M.Local, Maybe [M.RefStep])])]) -> [String]
candidateRows Nothing = ["NONE"]
candidateRows (Just (targets, members)) = "OK" :
    [unwords ["target", local dest, points ps] | (dest, ps) <- Map.toAscList targets]
    ++ [unwords ["member", local owner, path steps, points ps] | ((owner, steps), ps) <- members]
  where
    local (M.Local n) = show n
    path steps = unwords (show (length steps) : map step steps)
    step (M.RefField owner field) = unwords ["field", quote owner, quote field]
    step (M.RefIndex (M.Copy x)) = "index copy " ++ local x
    step (M.RefIndex (M.Move x)) = "index move " ++ local x
    step (M.RefIndex (M.Const (M.CInt n))) = "index const int " ++ show n
    step other = error ("Unexpected reference index in candidate fixture: " ++ show other)
    points ps = unwords (show (length ps) : [local root ++ " " ++ maybe "?" path steps | (root, steps) <- ps])

reorderCandidateBlocks :: String -> String
reorderCandidateBlocks input = case break (== "block 2") (lines input) of
    (before, two@(_:_)) -> case break (== "block 10") two of
        (body2, ten@(_:_)) -> let (body10, rest) = break (== "block 20") ten
                             in unlines (before ++ body10 ++ body2 ++ rest)
        _ -> input
    _ -> input

candidateStatementFixtures :: Result (String, [(String, String)]) String
candidateStatementFixtures = scalarFixture reorderCandidateBlocks program `bindResult` \(input, decoded) ->
    mapResult ((,) input) (flatResultMap (checkOracle decoded) cases)
  where
    checkOracle decoded (f, accepted, mustContain) =
        let name = M.fnName f
            target = if name == "main" then M.progMain decoded else M.progFunctions decoded Map.! name
            rows = candidateRows (candidateStatementsForTest decoded target)
         in if (head rows == "OK") == accepted && all (`elem` rows) mustContain
            then Ok (name, unlines rows)
            else Error (name ++ ": unexpected Haskell statement sweep " ++ show rows)
    l = M.Local
    b = M.BlockId
    c = M.Copy . l
    m = M.Move . l
    int = M.Const . M.CInt
    set = M.Assign . l
    field = M.RefField
    loan dest root steps = set dest (M.Borrow (l root) steps False)
    updateLoan dest root steps = set dest (M.Borrow (l root) steps True)
    block n rows term = (b n, M.BasicBlock rows term)
    fn name params blocks = M.Function name (map l params) (Just TInt) locals
        (Map.fromList blocks) [] [] [] [] [] M.emptySpec
    stmts name params rows = fn name params [block 0 rows M.Return]
    shared = TRef TInt
    update = TMutRef TInt
    named name = TNamed name []
    holder = named "Holder"
    privateHolder = named "Private"
    list ty = TNamed "StorageList" [T.ArgType ty]
    box ty = TNamed "StorageBox" [T.ArgType ty]
    variant = TVariant "Choice::Hold"
    locals = Map.fromList [(l n, M.LocalDecl ty Nothing) | (n, ty) <-
        [(n, TInt) | n <- [0, 2, 3, 10]] ++ [(4, TArrayOf TInt (T.SizeConst 8)), (12, privateHolder),
        (15, holder), (20, shared), (21, TRef holder), (22, update), (23, TMutRef holder), (24, TMutRef holder),
        (25, holder), (26, holder), (27, named "Outer"), (28, variant), (29, named "Choice"),
        (30, update), (37, box shared), (38, box holder), (39, list shared), (40, list shared),
        (41, list holder), (42, list holder), (43, holder), (44, list shared), (45, holder)]
        ++ [(n, shared) | n <- [31..36] ++ [46..55]]]
    mainFn = stmts "main" [] []
    joined = fn "joined" []
        [ block 0 [loan 31 10 [], loan 32 2 []] (M.SwitchBool (M.Const (M.CBool True)) (b 2) (b 10))
        , block 2 [set 33 (M.Use (c 31))] (M.Goto (b 20))
        , block 10 [set 33 (M.CopyOf (m 32))] (M.Goto (b 20))
        , block 20 [set 34 (M.Use (c 33)), set 3 (M.Use (int 0)), set 3 (M.Use (int 1)),
            loan 35 4 [M.RefIndex (c 3)], loan 36 4 [M.RefIndex (m 3)]] M.Return
        ]
    seeds = stmts "seeds" [12, 15, 20, 21]
        [set 30 (M.ReadField (c 12) "Private" "slot"), set 31 (M.ReadField (c 15) "Holder" "slot"),
         loan 32 20 [], loan 33 2 [], set 34 (M.ReadField (c 21) "Holder" "slot"),
         set 35 (M.Use (c 31)), set 35 (M.Use (c 33))]
    containers = stmts "containers" []
        [ loan 31 2 [], loan 32 10 [], updateLoan 22 3 []
        , set 25 (M.MakeData "Holder" [("slot", c 31)]), set 26 (M.Deref (c 23))
        , set 27 (M.MakeData "Outer" [("inner", m 25)]), set 43 (M.ReadField (c 27) "Outer" "inner")
        , set 29 (M.MakeData "Choice::Hold" [("slot", c 32)]), set 28 (M.AsVariant (m 29) "Choice::Hold")
        , set 33 (M.ReadField (c 28) "Choice::Hold" "slot")
        , set 37 (M.MakeBox (c 31)), set 34 (M.Unbox (m 37)), set 38 (M.MakeBox (c 25)), set 45 (M.Unbox (m 38))
        , set 39 (M.MakeList [c 31, m 32]), set 40 (M.ListOp M.Push [m 39, c 31])
        , set 35 (M.ListOp M.First [c 40]), set 36 (M.ListOp M.Get [c 40, int 1])
        , set 41 (M.MakeList [c 25]), set 42 (M.ListOp M.Push [c 41, c 43])
        , set 26 (M.ListOp M.Get [c 42, int 1]), set 46 (M.ReadField (c 26) "Holder" "slot")
        , set 44 (M.ListOp M.Push [M.Const (M.CList []), c 31]), set 47 (M.ListOp M.Get [c 44, int 0])
        , updateLoan 23 25 [], updateLoan 24 27 [field "Outer" "inner"], updateLoan 24 25 []
        , M.AssignRef (l 24) [] (M.Use (c 25))
        , M.AssignRef (l 23) [field "Holder" "slot"] (M.Use (m 32))
        , set 48 (M.ReadField (c 23) "Holder" "slot"), set 49 (M.ReadField (c 24) "Holder" "slot")
        , set 50 (M.ReadField (c 15) "Holder" "slot")
        ]
    snapshot = stmts "snapshot" []
        [ loan 31 2 [], set 25 (M.MakeData "Holder" [("slot", c 31)])
        , updateLoan 24 25 [field "Holder" "slot"], updateLoan 24 25 []
        , M.AssignRef (l 24) [field "Holder" "slot"] (M.Use (c 25))
        ]
    cases =
        [ (mainFn, True, [])
        , (joined, True, ["target 34 2 2 0 10 0", "target 35 1 4 1 index copy 3", "target 36 1 4 1 index move 3"])
        , (seeds, True, ["target 30 1 12 1 field \"Private\" \"slot\"", "target 31 1 15 ?", "target 32 1 20 ?",
              "target 33 1 2 0", "target 34 1 21 ?", "target 35 2 2 0 15 ?"])
        , (containers, True, ["target 22 1 3 0", "target 33 1 10 0", "target 34 1 2 0", "target 35 1 2 0",
              "target 36 1 10 0", "target 46 1 2 0", "target 47 1 2 0", "target 48 2 10 0 2 0",
              "target 49 3 10 0 2 0 2 0", "target 50 0"])
        , (snapshot, True, ["member 25 3 field \"Holder\" \"slot\" field \"Holder\" \"slot\" field \"Holder\" \"slot\" 1 2 0"])
        , (stmts "unsupportedPeek" [] [M.Peek (l 31) (M.Borrow (l 2) [] False)], False, [])
        , (stmts "unseedableList" [39] [], False, [])
        , (stmts "heldReassigned" [12] [set 12 (M.MakeData "Private" [("slot", c 22)])], False, [])
        ]
    types = Map.fromList
        [("Holder", M.StructDecl [("slot", shared)]), ("Private", M.StructDecl [("slot", update)]),
         ("Outer", M.StructDecl [("inner", holder)]), ("Choice", M.EnumDecl [("Hold", [("slot", shared)])])]
    functions = Map.fromList [(M.fnName f, f) | (f, _, _) <- drop 1 cases]
    program = M.Program types functions mainFn Map.empty Map.empty Map.empty Map.empty Map.empty
        (Map.fromList [("List", "StorageList"), ("Box", "StorageBox")]) Nothing

candidateRoundFixtures :: Result (String, [(String, String)]) String
candidateRoundFixtures = scalarFixture reorderCandidateBlocks program `bindResult` \(input, decoded) ->
    mapResult ((,) input) (flatResultMap (checkOracle decoded) cases)
  where
    checkOracle decoded (f, expected) =
        let name = M.fnName f
            target = if name == "main" then M.progMain decoded else M.progFunctions decoded Map.! name
            rows = candidateRows (candidateRoundForTest decoded target)
            matches = case expected of
                Nothing -> rows == ["NONE"]
                Just [] -> rows == ["OK"]
                Just wanted -> head rows == "OK" && all (`elem` rows) wanted
         in if matches then Ok (name, unlines rows) else Error (name ++ ": unexpected Haskell candidate round " ++ show rows)
    l = M.Local
    b = M.BlockId
    c = M.Copy . l
    m = M.Move . l
    int = M.Const . M.CInt
    set = M.Assign . l
    field = M.RefField
    loan dest root steps mutable = set dest (M.Borrow (l root) steps mutable)
    block n rows term = (b n, M.BasicBlock rows term)
    direct = M.Const . M.CFn
    invoke callee args dest next = M.Call (direct callee) args (l dest) (b next)
    fn name params ret blocks = M.Function name (map l params) (Just ret) locals
        (Map.fromList blocks) [] [] [] [] [] M.emptySpec
    once name params rows called args dest = fn name params TInt
        [block 0 rows (M.Call called args (l dest) (b 1)), block 1 [] M.Return]
    callee name params result from updates = (fn name params result [block 0 [] M.Return])
        { M.fnFrom = map l from, M.fnMutBorrowed = map l updates }
    shared = TRef TInt
    named name = TNamed name []
    node = named "Node"
    holder = named "Holder"
    locals = Map.fromList [(l n, M.LocalDecl ty Nothing) | (n, ty) <-
        [(0, TInt), (1, node), (2, named "Outer"), (3, TInt), (4, TInt), (5, TRef TBool), (6, TBool), (7, TBool),
         (8, holder), (9, holder), (10, TArrayOf node (T.SizeConst 2)), (11, named "Family"),
         (12, TMutRef holder), (13, TMutRef holder), (14, TRef TBool), (15, named "Ambiguous"),
         (16, named "Sealed"), (17, TRef holder), (18, TRef holder), (19, holder), (20, named "Opaque"),
         (25, TFn [shared] TInt), (26, TFn [shared] shared), (30, TRef node), (31, TRef node)]
        ++ [(n, shared) | n <- [40..46]]]
    mainFn = fn "main" [] TInt [block 0 [] M.Return]
    ordered = fn "ordered" [] TInt
        [ block 0 [] (M.Goto (b 2))
        , block 2 [] (invoke "identity" [int 0, m 40] 41 10)
        , block 10 [] (invoke "identity" [int 0, c 41] 42 20)
        , block 20 [set 43 (M.Use (c 41)), loan 40 1 [field "Node" "value"] False] M.Return
        ]
    family =
        [ loan 5 6 [] False, loan 14 7 [] False
        , set 8 (M.MakeData "Holder" [("slot", c 5)]), set 9 (M.MakeData "Holder" [("slot", c 14)])
        , set 11 (M.MakeData "Family" [("left", c 8), ("right", c 9)])
        , loan 12 11 [field "Family" "left"] True, loan 13 11 [field "Family" "right"] True
        ]
    snapshot = fn "snapshot" [] TInt
        [ block 0 family (invoke "mutProject" [c 12, c 13, c 3] 40 1)
        , block 1 [] (invoke "projectHolder" [c 12] 41 2)
        , block 2 [] M.Return
        ]
    unknownUpdate = once "unknownUpdateRoot" [12] [] (direct "mutProject") [c 12, int 0, c 3] 40
    cases =
        [ (mainFn, Just [])
        , (ordered, Just ["target 41 1 1 1 field \"Node\" \"value\"", "target 42 1 1 1 field \"Node\" \"value\"", "target 43 0"])
        , (once "uniqueNestedAndDeduped" [] [loan 30 2 [field "Outer" "inner"] False] (direct "projectPair") [c 30, c 30] 40,
             Just ["target 40 1 2 2 field \"Outer\" \"inner\" field \"Node\" \"value\""])
        , (once "unknownAmongKnown" [31] [loan 30 2 [field "Outer" "inner"] False] (direct "projectPair") [c 30, c 31] 40,
             Just ["target 40 2 2 ? 31 ?"])
        , (once "indexedRoot" [] [loan 30 10 [M.RefIndex (int 0)] False] (direct "projectPair") [c 30, c 30] 40,
             Just ["target 40 2 10 ? 10 ?"])
        , (once "ambiguousFields" [] [] (direct "projectAmbiguous") [c 15] 40, Just ["target 40 1 15 ?"])
        , (once "incompleteFieldPaths" [] [] (direct "projectSealed") [c 16] 40, Just ["target 40 1 16 ?"])
        , (once "mixedFromKeepsScalarIdentity" [] [loan 40 1 [field "Node" "value"] False] (direct "mixed") [c 40, c 1] 41,
             Just ["target 41 2 1 1 field \"Node\" \"value\" 1 ?"])
        , (snapshot, Just
            [ "target 40 1 11 2 field \"Family\" \"left\" field \"Holder\" \"value\""
            , "target 41 6 11 ? 11 ? 6 ? 7 ? 3 ? 6 ?"
            , "member 11 2 field \"Family\" \"left\" field \"Holder\" \"slot\" 5 11 ? 6 ? 7 ? 3 ? 6 0"
            , "member 11 2 field \"Family\" \"right\" field \"Holder\" \"slot\" 5 11 ? 6 ? 7 ? 3 ? 7 0"
            ])
        , (once "aggregateResult" [] family (direct "carry") [c 12] 9,
             Just ["member 9 1 field \"Holder\" \"slot\" 3 11 ? 6 ? 7 0"])
        , (unknownUpdate, Just ["target 40 1 12 ?", "member 12 1 field \"Holder\" \"slot\" 1 12 ?"])
        , (once "missingDirectScalar" [] [] (direct "notFound") [c 40] 0, Just [])
        , (once "indirectScalar" [] [] (c 25) [c 40] 0, Just [])
        , (once "missingDirectReference" [] [] (direct "notFound") [c 40] 41, Nothing)
        , (once "indirectReference" [] [] (c 26) [c 40] 41, Nothing)
        , (once "indirectHolder" [] [] (c 25) [c 8] 0, Nothing)
        ]
    types = Map.fromList [(name, M.StructDecl fields) | (name, fields) <-
        [("Node", [("value", TInt)]), ("Outer", [("inner", node)]), ("Holder", [("value", TInt), ("slot", TRef TBool)]),
         ("Family", [("left", holder), ("right", holder)]), ("Ambiguous", [("a", TInt), ("b", TInt)]),
         ("Sealed", [("value", TInt), ("others", TArrayOf TInt (T.SizeConst 2))])]]
    callees =
        [ callee "identity" [4, 40] shared [40] []
        , callee "projectPair" [30, 31] shared [30, 31] []
        , callee "projectAmbiguous" [15] shared [15] []
        , callee "projectSealed" [16] shared [16] []
        , callee "mixed" [40, 1] shared [40, 1] []
        , callee "mutProject" [12, 13, 4] shared [12] [12, 13]
        , callee "projectHolder" [17] shared [17] []
        , callee "carry" [17] holder [17] []
        ]
    functions = Map.fromList [(M.fnName f, f) | f <- callees ++ map fst (drop 1 cases)]
    program = M.Program types functions mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing

candidateResultParity :: IO TestResult
candidateResultParity = candidatePassParity "candidate-result" candidateResultFixtures

candidateResultFixtures :: Result (String, [(String, String)]) String
candidateResultFixtures = scalarFixture id program `bindResult` \(input, decoded) ->
    mapResult ((,) input) (flatResultMap (check decoded) cases)
  where
    check decoded (f, expectedModelled, expectedRows) =
        let name = M.fnName f
            target = if name == "main" then M.progMain decoded else M.progFunctions decoded Map.! name
            (modelled, result) = candidateResultForTest decoded target
            rows = case result of
                Nothing -> ["NONE"]
                Just (targets, members) -> "OK" :
                    [unwords ("target" : show n : map show ps) | (M.Local n, ps) <- Map.toAscList targets]
                    ++ [unwords ("member" : show key : map show ps) | (key, ps) <- members]
            agrees = case expectedRows of
                Nothing -> rows == ["NONE"]
                Just [] -> rows == ["OK"]
                Just wanted -> head rows == "OK" && all (`elem` rows) wanted
            status = if modelled then "MODELLED 1" else "MODELLED 0"
         in if agrees && expectedModelled == modelled then Ok (name, unlines (status : rows))
            else Error (name ++ ": Haskell candidate result " ++ show (status, take 16 rows))
    l = M.Local
    b = M.BlockId
    c = M.Copy . l
    int = M.Const . M.CInt
    set = M.Assign . l
    plain = M.Use (int 0)
    field = M.RefField
    loan dest root steps = set dest (M.Borrow (l root) steps False)
    block n rows term = (b n, M.BasicBlock rows term)
    call name args dest next = M.Call (M.Const (M.CFn name)) args (l dest) (b next)
    fn name params blocks = M.Function name (map l params) (Just TInt) locals
        (Map.fromList blocks) [] [] [] [] [] M.emptySpec
    one name params rows = fn name params [block 0 rows M.Return]
    invoke name params rows callee args = fn name params [block 0 rows (call callee args 0 1), block 1 [] M.Return]
    point root path = (l root, path) :: (M.Local, Maybe [M.RefStep])
    target dest ps = unwords ("target" : show (dest :: Int) : map show ps)
    member owner path ps = unwords ("member" : show (l owner, path) : map show ps)
    ref = TRef TInt
    mut = TMutRef TInt
    named name = TNamed name []
    locals = Map.fromList [(l n, M.LocalDecl ty Nothing) | (n, ty) <-
        [(n, TInt) | n <- [-10, -2, 0, 1, 2, 3, 5, 10]] ++
        [(4, TArrayOf TInt (T.SizeConst 2)), (6, named "Private"), (7, mut), (8, mut),
         (9, named "Holder"), (11, named "Holder"), (12, TMutRef (named "Private")),
         (-4, named "Holder"), (-11, named "Holder")]
        ++ [(n, ref) | n <- [20..35] ++ [100..200]]]
    mainFn = one "main" [] []
    reverseChain name edges = one name []
        ([set n (M.Use (c (n + 1))) | n <- [100..99 + edges]] ++ [loan (100 + edges) 1 []])
    orderRoots = [l (-10), l (-2), l 10, l 2]
    knownTargets = [(root, Just ([] :: [M.RefStep])) | root <- orderRoots]
    names = ["z", "a", "\233\&2", "\14\&H", "quot\"e", "a\\b", "\DEL", "\n"]
    paths = map (\name -> [field "Weird" name]) names
    weirdConst = M.CData "caf\233\&9" [("x\"", M.CList [M.CInt (-23), M.CBool False]), ("y", M.CArray [M.CFn "escaped\\fn", M.CInt (10 ^ (25 :: Int))])]
    constPath = [M.RefIndex (M.Const weirdConst), M.RefIndex (M.Move (l (-2))), M.RefIndex (int (-10))]
    quotedPaths = constPath : paths
    unstable = [set 3 plain, set 3 plain]
    stablePath = [M.RefIndex (c 5)]
    unstablePath = [M.RefIndex (c 3)]
    pathAt n = replicate n (M.RefIndex (int 0))
    slot = [field "Private" "slot"]
    privateRead = set 7 (M.ReadField (c 6) "Private" "slot")
    write root suffix = M.AssignRef (l root) suffix plain
    scalarUpdate = (one "scalarUpdate" [8] []) { M.fnMutBorrowed = [l 8] }
    cases =
        [ (mainFn, True, Just [])
        , (reverseChain "needsLaterRounds" 3, True, Just [target 100 [point 1 (Just [])]])
        , (reverseChain "exactRoundCap" 99, True, Just [target 100 [point 1 (Just [])]])
        , (reverseChain "exceedsRoundCap" 100, True, Nothing)
        , (one "joinedKnownOrdered" [] [loan 20 root [] | root <- [2, 10, -2, -10]], True, Just [target 20 knownTargets])
        , (one "quotedAndCompoundShowKeys" [] [loan 20 1 path | path <- quotedPaths], True,
             Just [target 20 (sortOn show [point 1 (Just path) | path <- quotedPaths])])
        , (one "orderedMembers" [11, -4, 9, -11] [], True,
             Just [member n [field "Holder" "slot"] [point n Nothing] | n <- [-11, -4, 11, 9]])
        , (one "joinedUnknown" [] (unstable ++ [loan 20 4 unstablePath, loan 20 4 stablePath]), False,
             Just [target 20 [point 4 (Just stablePath), point 4 Nothing]])
        , (one "joinedMissing" [] [loan 20 1 [], loan 20 2 [], set 0 (M.Use (c 20))], False,
             Just [target 20 [point 1 (Just []), point 2 (Just [])]])
        , (one "joinedWithCandidateRefusal" [] [loan 20 1 [], loan 20 2 [], set 21 (M.Use (c 22))], False, Nothing)
        , (one "emptyExpectedMember" [] [set 9 (M.MakeData "Holder" [("slot", c 20)])], True, Nothing)
        , (one "omittedExpectedMember" [] [set 9 (M.MakeData "Holder" [])], True, Nothing)
        , (one "stablePeekIsNotAssignment" [] [set 5 plain, M.Peek (l 5) plain, loan 20 4 stablePath], True,
             Just [target 20 [point 4 (Just stablePath)]])
        , (one "degradeAndDedup" [] (unstable ++ [loan 20 4 unstablePath, loan 20 4 [M.RefIndex (M.Move (l 3))]]), False,
             Just [target 20 [point 4 Nothing]])
        , (one "length16" [] [loan 20 4 (pathAt 16)], True, Just [target 20 [point 4 (Just (pathAt 16))]])
        , (one "length17" [] [loan 20 4 (pathAt 17)], True, Nothing)
        , (one "degradeBeforeLengthCheck" [] (unstable ++ [loan 20 4 (replicate 17 (head unstablePath))]), True,
             Just [target 20 [point 4 Nothing]])
        , (one "privateLeafWrite" [6] [privateRead, write 7 []], True, Just [target 7 [point 6 (Just slot)]])
        , (one "otherPrivateWrite" [6] [loan 7 6 [field "Private" "other"], write 7 []], True, Nothing)
        , (one "wrongSuffixOnPrivate" [6] [privateRead, write 7 [field "Private" "other"]], True, Nothing)
        , (invoke "privateLeafUpdate" [6] [privateRead] "scalarUpdate" [c 7], True, Just [target 7 [point 6 (Just slot)]])
        , (invoke "otherPrivateUpdate" [6] [loan 7 6 [field "Private" "other"]] "scalarUpdate" [c 7], True, Nothing)
        , (invoke "constantUpdateRefusesEvenWithoutHeld" [] [] "scalarUpdate" [int 0], True, Nothing)
        , (invoke "uncoveredPrivateCall" [6] [] "notFound" [] , True, Nothing)
        ]
    types = Map.fromList [("Holder", M.StructDecl [("slot", ref)]), ("Private", M.StructDecl [("slot", mut), ("other", TInt)])]
    functions = Map.fromList [(M.fnName f, f) | f <- scalarUpdate : [f | (f, _, _) <- drop 1 cases]]
    program = M.Program types functions mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing

invariantParentsParity :: IO TestResult
invariantParentsParity = candidatePassParity "invariant-parents" invariantParentsFixtures

invariantParentsFixtures :: Result (String, [(String, String)]) String
invariantParentsFixtures = scalarFixture id program `bindResult` \(input, decoded) ->
    mapResult ((,) input) (flatResultMap (check decoded) cases)
  where
    check decoded (f, expectedRows) =
        let name = M.fnName f
            target = if name == "main" then M.progMain decoded else M.progFunctions decoded Map.! name
            rows =
                [ unwords ("parent" : show dest : [show p | M.Local p <- Set.toAscList ps])
                | (M.Local dest, ps) <- Map.toAscList (invariantParentsForTest decoded target)
                ]
         in if rows == expectedRows
                then Ok (name, unlines rows)
                else Error (name ++ ": unexpected Haskell invariant parents " ++ show rows ++ " /= " ++ show expectedRows)
    l = M.Local
    b = M.BlockId
    c = M.Copy . l
    m = M.Move . l
    int = M.Const . M.CInt
    set = M.Assign . l
    block n rows term = (b n, M.BasicBlock rows term)
    direct = M.Const . M.CFn
    call name args dest next = M.Call (direct name) args (l dest) (b next)
    fn name params blocks = M.Function name (map l params) (Just TInt) locals
        (Map.fromList blocks) [] [] [] [] [] M.emptySpec
    one name params rows = fn name params [block 0 rows M.Return]
    callee name params from = (fn name params [block 0 [] M.Return]) { M.fnFrom = map l from }
    ref = TRef TInt
    mut = TMutRef TInt
    named name = TNamed name []
    holder = named "Holder"
    tupleTy base a b' = TNamed base [T.ArgType a, T.ArgType b']
    tupleRef = tupleTy "Tuple2" ref (TBlock ref)
    tupleMut = tupleTy "Tuple2" mut (TBlock mut)
    tupleBaseInv = tupleTy "Tuple3" ref (TBlock ref)
    tupleEmptyInv = tupleTy "Tuple4" ref (TBlock ref)
    tupleMismatch = tupleTy "Tuple2" ref (TBlock mut)
    tupleNonRef = tupleTy "Tuple2" holder (TBlock holder)
    tupleInstName base a b' = T.instanceName base [T.ArgType a, T.ArgType b']
    locals = Map.fromList
        [ (l (-5), M.LocalDecl holder Nothing)
        , (l 0, M.LocalDecl TInt Nothing)
        , (l 1, M.LocalDecl TInt Nothing)
        , (l 2, M.LocalDecl holder Nothing)
        , (l 3, M.LocalDecl (TRef holder) Nothing)
        , (l 4, M.LocalDecl ref Nothing)
        , (l 5, M.LocalDecl mut Nothing)
        , (l 6, M.LocalDecl ref Nothing)
        , (l 7, M.LocalDecl ref Nothing)
        , (l 8, M.LocalDecl holder Nothing)
        , (l 9, M.LocalDecl holder Nothing)
        , (l 10, M.LocalDecl holder Nothing)
        , (l 11, M.LocalDecl (TNamed "StorageBox" [T.ArgType holder]) Nothing)
        , (l 12, M.LocalDecl holder Nothing)
        , (l 13, M.LocalDecl (TRef holder) Nothing)
        , (l 14, M.LocalDecl holder Nothing)
        , (l 15, M.LocalDecl (TNamed "Choice" []) Nothing)
        , (l 16, M.LocalDecl (TVariant "Choice::Hold") Nothing)
        , (l 17, M.LocalDecl ref Nothing)
        , (l 18, M.LocalDecl ref Nothing)
        , (l 19, M.LocalDecl (TNamed "StorageList" [T.ArgType ref]) Nothing)
        , (l 20, M.LocalDecl ref Nothing)
        , (l 21, M.LocalDecl ref Nothing)
        , (l 22, M.LocalDecl (TFn [holder] ref) Nothing)
        , (l 23, M.LocalDecl ref Nothing)
        , (l 30, M.LocalDecl tupleRef (Just "$tuple 0"))
        , (l 31, M.LocalDecl tupleMut (Just "$tuple 1"))
        , (l 32, M.LocalDecl tupleBaseInv (Just "$tuple 2"))
        , (l 33, M.LocalDecl tupleEmptyInv (Just "$tuple 3"))
        , (l 34, M.LocalDecl tupleRef (Just "pair"))
        , (l 35, M.LocalDecl tupleRef Nothing)
        , (l 36, M.LocalDecl tupleMismatch (Just "$tuple 4"))
        , (l 37, M.LocalDecl tupleNonRef (Just "$tuple 5"))
        , (l 40, M.LocalDecl ref Nothing)
        , (l 41, M.LocalDecl mut Nothing)
        , (l 42, M.LocalDecl ref Nothing)
        , (l 43, M.LocalDecl ref Nothing)
        , (l 44, M.LocalDecl ref Nothing)
        , (l 45, M.LocalDecl ref Nothing)
        , (l 46, M.LocalDecl ref Nothing)
        , (l 47, M.LocalDecl holder Nothing)
        , (l 48, M.LocalDecl mut Nothing)
        ]
    mainFn = one "main" [] []
    borrowAndField = one "borrowAndField" [1, 2]
        [ set 4 (M.Borrow (l 1) [] False)
        , set 5 (M.Borrow (l 1) [] True)
        , set 3 (M.Borrow (l 2) [] False)
        , set 6 (M.ReadField (c 2) "Holder" "slot")
        , set 7 (M.ReadField (c 3) "Holder" "slot")
        , set 0 (M.ReadField (c 2) "Holder" "other")
        ]
    passThroughAndData = one "passThroughAndData" [-5, 2]
        [ set 4 (M.ReadField (c (-5)) "Holder" "slot")
        , set 6 (M.ReadField (c 2) "Holder" "slot")
        , set 8 (M.MakeData "Holder" [("slot", c 4), ("other", int 1)])
        , set 9 (M.MakeData "Holder" [("slot", c 6)])
        , set 10 (M.Use (c 8))
        , set 12 (M.CopyOf (c 10))
        , set 11 (M.MakeBox (m 12))
        , set 14 (M.Unbox (m 11))
        , set 13 (M.Borrow (l 14) [] False)
        , set 9 (M.Deref (c 13))
        , set 15 (M.MakeData "Choice::Hold" [("slot", c 4), ("extra", c 6)])
        , set 16 (M.AsVariant (m 15) "Choice::Hold")
        , set 17 (M.ReadField (c 16) "Choice::Hold" "slot")
        , set 19 (M.MakeList [c 4])
        , set 18 (M.ListOp M.First [c 19])
        , M.Peek (l 20) (M.Use (c 4))
        ]
    callsAndClosure = fn "callsAndClosure" [-5, 2, 22]
        [ block 0 [set 6 (M.Use (c 4))] (M.Goto (b 20))
        , block 2 [] (call "emptyFrom" [c 2] 17 3)
        , block 3 [] (call "notFound" [c 2] 18 4)
        , block 4 [] (M.Call (c 22) [c 2] (l 20) (b 5))
        , block 5 [] M.Return
        , block 10 [set 4 (M.Use (c 21))] (M.Goto (b 2))
        , block 20 [] (call "pickSecond" [c (-5), c 2, int 7] 21 10)
        ]
    takenTuples = one "takenTuples" [-5, 2]
        [ set 4 (M.ReadField (c (-5)) "Holder" "slot")
        , set 5 (M.Borrow (l 2) [] True)
        , set 30 (M.MakeData (tupleInstName "Tuple2" ref (TBlock ref)) [("0", c 4)])
        , set 31 (M.MakeData (tupleInstName "Tuple2" mut (TBlock mut)) [("0", c 5)])
        , set 32 (M.MakeData (tupleInstName "Tuple3" ref (TBlock ref)) [("0", c 4)])
        , set 33 (M.MakeData (tupleInstName "Tuple4" ref (TBlock ref)) [("0", c 4)])
        , set 34 (M.MakeData (tupleInstName "Tuple2" ref (TBlock ref)) [("0", c 4)])
        , set 35 (M.MakeData (tupleInstName "Tuple2" ref (TBlock ref)) [("0", c 4)])
        , set 36 (M.MakeData (tupleInstName "Tuple2" ref (TBlock mut)) [("0", c 4)])
        , set 37 (M.MakeData (tupleInstName "Tuple2" holder (TBlock holder)) [("0", c 2)])
        , set 40 (M.ReadField (c 30) (tupleInstName "Tuple2" ref (TBlock ref)) "0")
        , set 41 (M.ReadField (c 31) (tupleInstName "Tuple2" mut (TBlock mut)) "0")
        , set 42 (M.ReadField (c 32) (tupleInstName "Tuple3" ref (TBlock ref)) "0")
        , set 43 (M.ReadField (c 33) (tupleInstName "Tuple4" ref (TBlock ref)) "0")
        , set 44 (M.ReadField (c 34) (tupleInstName "Tuple2" ref (TBlock ref)) "0")
        , set 45 (M.ReadField (c 35) (tupleInstName "Tuple2" ref (TBlock ref)) "0")
        , set 46 (M.ReadField (c 36) (tupleInstName "Tuple2" ref (TBlock mut)) "0")
        , set 47 (M.ReadField (c 37) (tupleInstName "Tuple2" holder (TBlock holder)) "0")
        , set 48 (M.ReadField (c 30) (tupleInstName "Tuple2" ref (TBlock ref)) "0")
        ]
    cases =
        [ (mainFn, [])
        , (borrowAndField,
            [ "parent 3 2"
            , "parent 4"
            , "parent 5"
            , "parent 6 2"
            , "parent 7 2 3"
            ])
        , (passThroughAndData,
            [ "parent 4 -5"
            , "parent 6 2"
            , "parent 8 -5"
            , "parent 9 -5 2 14"
            , "parent 10 -5"
            , "parent 11 -5"
            , "parent 12 -5"
            , "parent 13 -5 14"
            , "parent 14 -5"
            , "parent 15 -5 2"
            , "parent 16 -5 2"
            , "parent 17 -5 2 16"
            ])
        , (callsAndClosure,
            [ "parent 4 2"
            , "parent 6 2"
            , "parent 17"
            , "parent 21 2"
            ])
        , (takenTuples,
            [ "parent 4 -5"
            , "parent 5 2"
            , "parent 30 -5"
            , "parent 31 2"
            , "parent 32 -5"
            , "parent 33 -5"
            , "parent 34 -5"
            , "parent 35 -5"
            , "parent 36 -5"
            , "parent 37"
            , "parent 40 -5"
            , "parent 41 2 31"
            , "parent 42 -5 32"
            , "parent 43 -5"
            , "parent 44 -5 34"
            , "parent 45 -5 35"
            , "parent 46 -5 36"
            , "parent 47 37"
            , "parent 48 -5 30"
            ])
        ]
    callees =
        [ callee "pickSecond" [-5, 2, 1] [2, 1]
        , callee "emptyFrom" [2] []
        ]
    types = Map.fromList
        [ ("Holder", M.StructDecl [("slot", ref), ("other", TInt)])
        , ("Choice", M.EnumDecl [("Hold", [("slot", ref), ("extra", ref)])])
        , (tupleInstName "Tuple2" ref (TBlock ref), M.StructDecl [("0", ref), ("1", TBlock ref)])
        , (tupleInstName "Tuple2" mut (TBlock mut), M.StructDecl [("0", mut), ("1", TBlock mut)])
        , (tupleInstName "Tuple3" ref (TBlock ref), M.StructDecl [("0", ref), ("1", TBlock ref)])
        , (tupleInstName "Tuple4" ref (TBlock ref), M.StructDecl [("0", ref), ("1", TBlock ref)])
        , (tupleInstName "Tuple2" ref (TBlock mut), M.StructDecl [("0", ref), ("1", TBlock mut)])
        , (tupleInstName "Tuple2" holder (TBlock holder), M.StructDecl [("0", holder), ("1", TBlock holder)])
        ]
    truth = S.ProofAssert (S.CTerm (S.VBool True))
    invariants = Map.fromList
        [ (tupleInstName "Tuple2" mut (TBlock mut), [truth])
        , ("Tuple3", [truth])
        , ("Tuple4", [])
        ]
    functions = Map.fromList [(M.fnName f, f) | f <- callees ++ map fst (drop 1 cases)]
    program = M.Program types functions mainFn Map.empty invariants Map.empty Map.empty Map.empty
        (Map.fromList [("List", "StorageList"), ("Box", "StorageBox")]) Nothing

worldReadersParity :: IO TestResult
worldReadersParity = withProbe $ \exe -> case worldReadersFixtures of
    Error e -> pure (Just e)
    Ok (input, expected) -> do
        actual <- runWithInputFull exe ("world-readers\n" ++ input)
        pure (testAssertEq actual (ExitSuccess, expected, ""))

worldReadersFixtures :: Result (String, String) String
worldReadersFixtures = scalarFixture id program `bindResult` \(input, decoded) ->
    let (world, inputOnly) = worldReadersForTest decoded
        actualWorld = Set.toAscList world
        actualInput = Set.toAscList inputOnly
        rows = ["world " ++ quote n | n <- actualWorld] ++ ["input " ++ quote n | n <- actualInput]
     in if actualWorld == expectedWorld && actualInput == expectedInput
            then Ok (input, unlines rows)
            else Error ("unexpected Haskell world readers:\nworld=" ++ show actualWorld ++ "\nexpectedWorld=" ++ show expectedWorld ++ "\ninput=" ++ show actualInput ++ "\nexpectedInput=" ++ show expectedInput)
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
    program = M.Program Map.empty functions mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing

proofRuleParity :: IO TestResult
proofRuleParity = withProbe $ \exe -> compareProofRule exe "arithmetic" $ unlines
    [ "proof arithmetic(x) [{ }] [{ }] {"
    , "    affirm x + 3 > x;"
    , "    affirm (8 / 2) * 2 = 8;"
    , "    affirm x - 1 <= x;"
    , "};"
    , "return 0;"
    ]

ruleClausesParity :: IO TestResult
ruleClausesParity = withProbe $ \exe -> compareProofRule exe "nextIsPositive" $ unlines
    [ "proof nextIsPositive(x) [{ affirm x >= 0; define next = x + 1; }] [{ affirm after > 0; }] {"
    , "    define after = next * 2;"
    , "    affirm after > x;"
    , "};"
    , "return 0;"
    ]

sequenceProofParity :: IO TestResult
sequenceProofParity = withProbe $ \exe -> compareProofRule exe "sequenceTerms" $ unlines
    [ "proof sequenceTerms(i) [{ affirm i = 1; }] [{ }] {"
    , "    affirm size(#[4, 5, 6]) = 3;"
    , "    affirm get([10, 20], i) = 20;"
    , "};"
    , "return 0;"
    ]

checkedForallParity :: IO TestResult
checkedForallParity = withProbe $ \exe -> compareProofRule exe "rangeTerms" $ unlines
    [ "proof rangeTerms(n) [{ affirm n >= 0; }] [{ }] {"
    , "    affirm forall j in 0..n: j + 1 > j;"
    , "};"
    , "return 0;"
    ]

assumedForallParity :: IO TestResult
assumedForallParity = withProbe $ \exe -> compareProofRule exe "rangeTemplate" $ unlines
    [ "proof rangeTemplate(n, lo) [{ affirm forall j in lo..n: j + n > lo; }] [{ }] { };"
    , "return 0;"
    ]

sequenceForallParity :: IO TestResult
sequenceForallParity = withProbe $ \exe -> compareProofRuleWith exe "sequenceRanges" ["i -32 ", "i -31 ", "ExecutionStep::AssumeForall"] $ unlines
    [ "proof sequenceRanges(xs, lo, hi, offset) [{"
    , "    affirm forall j in lo..hi: get(xs, j) = 7;"
    , "    affirm forall j in lo..hi: get(xs, offset + j) != 3;"
    , "}] [{ }] { };"
    , "return 0;"
    ]

templateRollbackParity :: IO TestResult
templateRollbackParity = withProbe $ \exe -> compareProofRuleWith exe "templateRollback" ["ExecutionStep::AssumeForall"] $ unlines
    [ "proof templateRollback(n) [{"
    , "    affirm forall j in 0..n: j + 1 > j;"
    , "    affirm forall j in 7..n: j / n > 123;"
    , "    affirm forall j in 0..n: j + 2 > j;"
    , "    affirm forall j in 0..n: j = j;"
    , "}] [{ }] { };"
    , "return 0;"
    ]

sequenceOperationsParity :: IO TestResult
sequenceOperationsParity = withProbe $ \exe -> compareProofRule exe "sequenceUpdates" $ unlines
    [ "proof sequenceUpdates(i) [{ affirm i = 1; }] [{ }] {"
    , "    affirm first([3, 7]) + last([3, 7]) = 10;"
    , "    affirm size(push([3, 7], 9)) = 3;"
    , "    affirm size(pop([3, 7])) = 1;"
    , "    affirm get(set([3, 7], i, 9), i) = 9;"
    , "};"
    , "return 0;"
    ]

variantProofParity :: IO TestResult
variantProofParity = withProbe $ \exe -> compareProofRuleWith exe "variantTerms" ["ExecutionStep::AssumeVariant", "ExecutionStep::RequireVariant", "ExecutionStep::Scoped", "ExecutionStep::ApplyFresh", "ExecutionStep::Assign"] $ unlines
    [ "enum Choice { Left, Right };"
    , "proof variantTerms(x, n) [{ affirm x is Choice::Right; }] [{ }] {"
    , "    affirm forall j in 0..n: x is Choice::Right;"
    , "    affirm (x as Choice::Right) = x;"
    , "    define matches = x is Choice::Right;"
    , "};"
    , "return 0;"
    ]

builtinSpecParity :: IO TestResult
builtinSpecParity = withProbe $ \exe -> foldr orElse Nothing <$> mapM (check exe) builtins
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
    check exe builtin = do
        let key = wireName (show builtin)
        (code, out, err) <- runWithInputFull exe ("builtin-spec " ++ key ++ "\nunused\n")
        if code /= ExitSuccess || not (null err)
            then pure (Just (key ++ ": " ++ show code ++ ": " ++ err))
            else case builtinFunct builtin of
                S.VFunct params ins outs _ extra -> pure $ case readParsed out of
                    Error e -> Just (key ++ ": " ++ e)
                    Ok actual -> fmap ((key ++ ": ") ++) $
                        testAssertEq actual [S.ProofDef key params ins (outs ++ map S.ProofAssert extra) []]
                _ -> pure (Just (key ++ ": Haskell registry returned a non-function value"))

-- Untyped rule parameters make cap and filled ordinary calls during elaboration.
-- Use MIR builtin terms here to test the encoder rather than inference.
accessorProofParity :: IO TestResult
accessorProofParity = withProbe $ \exe -> case compileSource "return 0;" of
    Error e -> pure (Just e)
    Ok p -> compareProofRuleProgram exe "permissionAccessors" ["i -13 ", "i -14 ", "ExecutionStep::Assume"] (addRule p)
  where
    app builtin = S.FApp (S.CTerm (builtinFunct builtin))
    equal x y = S.ProofAssert (app (T.Rel T.Eq) [x, y])
    cap = app T.BlockCap [S.ATerm "b"]
    filled = app T.Get [app T.BlockFilled [S.ATerm "b"], S.ATerm "i"]
    rule = M.Ghost Map.empty (M.GhostProof "permissionAccessors" ["b", "i"]
        [equal filled (S.CTerm (S.VBool True))] [] [equal cap cap, equal filled filled])
    addRule p = p { M.progMain = (M.progMain p) { M.fnBlocks = Map.adjust add (M.BlockId 0) (M.fnBlocks (M.progMain p)) } }
    add block = block { M.blockStatements = rule : M.blockStatements block }

scalarBlockOrderParity :: IO TestResult
scalarBlockOrderParity = withProbe $ \exe -> case compileSource "return 0;" of
    Error e -> pure (Just e)
    Ok p -> compareScalarProgram exe "main" reorderBlocks (withScalarMain p
        [ (0, M.BasicBlock [setInt 1 (-7), M.Assign (M.Local 2) (M.Use (M.Copy (M.Local 1)))] (M.Goto (M.BlockId 10)))
        , (2, M.BasicBlock [setInt 0 11] M.Return)
        , (10, M.BasicBlock [setInt 2 22, setInt 1 (-7)] (M.SwitchBool (M.Const (M.CBool False)) (M.BlockId 0) (M.BlockId 2)))
        ])
  where
    reorderBlocks input = case break (== "block 2") (lines input) of
        (before, lo : rest) -> case break (== "block 10") rest of
            (lowBody, hi : afterHi) -> case break (== "end") afterHi of
                (highBody, end : afterEnd) -> unlines (before ++ [hi] ++ highBody ++ [lo] ++ lowBody ++ [end] ++ afterEnd)
                _ -> input
            _ -> input
        _ -> input

scalarBranchParity :: IO TestResult
scalarBranchParity = withProbe $ \exe -> case compileSource "fn pick(flag: Bool) -> Int { if flag { return 5; }; return 7; }; return 0;" of
    Error e -> pure (Just e)
    Ok p -> compareScalarProgram exe "pick" id p

addressOperandParity :: IO TestResult
addressOperandParity = withProbe $ \exe -> case compileSource (unlines
    [ "let p: Addr<Int> = Addr::fromInt(4096);"
    , "p = Addr::offset(p, 1);"
    , "return Addr::toInt(p);"
    ]) of
    Error e -> pure (Just e)
    Ok p -> compareScalarProgram exe "main" id p

uninitStatementParity :: IO TestResult
uninitStatementParity = withProbe $ \exe -> case compileSource (unlines
    [ "let empty: Uninit<Int> = Uninit::empty();"
    , "unused = Uninit::discard(empty);"
    , "filled = Uninit::new(7);"
    , "before = Uninit::get(filled);"
    , "return Uninit::take(filled);"
    ]) of
    Error e -> pure (Just e)
    Ok p -> compareScalarProgram exe "main" id p

blockLifecycleParity :: IO TestResult
blockLifecycleParity = withProbe $ \exe -> compareScalarProgram exe "main" id blockLifecycleProgram

blockLifecycleProgram :: M.Program
blockLifecycleProgram = M.Program Map.empty Map.empty mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing
  where
    l = M.Local
    c = M.Copy . l
    int = M.Const . M.CInt
    bconst = M.Const . M.CBool
    set d = M.Assign (l d)
    locals = Map.fromList [(l i, M.LocalDecl ty Nothing) | (i, ty) <-
        [ (0, TInt), (1, TAddr TInt), (2, TBlock TInt), (3, TBlock TInt)
        , (4, TAddr TBool), (5, TBlock TBool), (6, TUninit TBool)
        , (7, TBool), (8, TInt)
        ]]
    stmts =
        [ set 1 (M.ListOp M.AddrNull [])
        , set 1 (M.ListOp M.AddrAlloc [int 4])
        , set 2 (M.ListOp M.BlockNew [c 1, int 4])
        , set 2 (M.ListOp M.AddrWrite [c 1, int 0, int 42, c 2])
        , set 8 (M.ListOp M.AddrGet [c 1, int 0, c 2])
        , set 8 (M.ListOp M.AddrTake [c 1, int 0, c 2])
        , set 3 (M.ListOp M.BlockTaken [c 2, int 0])
        , set 3 (M.ListOp M.AddrWrite [c 1, int 1, int 99, c 3])
        , set 3 (M.ListOp M.AddrDropValue [c 1, int 1, c 3])
        , set 4 (M.ListOp M.AddrCast [c 1])
        , set 5 (M.ListOp M.BlockCast [c 3])
        , set 5 (M.ListOp M.AddrWrite [c 4, int 0, bconst True, c 5])
        , set 5 (M.ListOp M.AddrDropValue [c 4, int 0, c 5])
        , set 2 (M.ListOp M.BlockAssume [c 1, int 4])
        , set 2 (M.ListOp M.BlockAssumeShared [c 1, int 4])
        , set 6 (M.ListOp M.UninitNew [bconst True])
        , set 7 (M.ListOp M.UninitGet [c 6])
        , set 8 (M.ListOp M.AddrFree [c 1, c 3])
        , set 0 (M.Use (c 8))
        ]
    mainFn = M.Function "main" [] (Just TInt) locals (Map.singleton (M.BlockId 0) (M.BasicBlock stmts M.Return)) [] [] [] [] [] M.emptySpec

blockSplitJoinResizeParity :: IO TestResult
blockSplitJoinResizeParity = withProbe $ \exe -> do
    r1 <- compareScalarProgram exe "resizeDrop" id blockSplitJoinResizeProgram
    r2 <- compareScalarProgram exe "splitJoin" id blockSplitJoinResizeProgram
    pure (r1 `orElse` r2)

blockSplitJoinResizeProgram :: M.Program
blockSplitJoinResizeProgram = M.Program Map.empty (Map.fromList [("resizeDrop", resizeDropFn), ("splitJoin", splitJoinFn)]) mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing
  where
    l = M.Local
    c = M.Copy . l
    int = M.Const . M.CInt
    set d = M.Assign (l d)
    locals = Map.fromList [(l i, M.LocalDecl ty Nothing) | (i, ty) <-
        [ (0, TInt), (1, TAddr TInt), (2, TBlock TInt), (3, TBlock TInt)
        , (4, TBlock TInt), (5, TBlock TInt), (6, TInt)
        ]]
    mkFn name stmts = M.Function name [] (Just TInt) locals (Map.singleton (M.BlockId 0) (M.BasicBlock stmts M.Return)) [] [] [] [] [] M.emptySpec
    resizeDropFn = mkFn "resizeDrop"
        [ set 1 (M.ListOp M.AddrAlloc [int 4])
        , set 2 (M.ListOp M.BlockNew [c 1, int 4])
        , set 3 (M.ListOp M.AddrDropRange [c 1, int 0, int 2, c 2])
        , set 1 (M.ListOp M.AddrResize [c 1, int 8, c 3])
        , set 4 (M.ListOp M.BlockResized [c 3, c 1, int 8])
        , set 0 (M.ListOp M.AddrFree [c 1, c 4])
        ]
    splitJoinFn = mkFn "splitJoin"
        [ set 1 (M.ListOp M.AddrAlloc [int 4])
        , set 2 (M.ListOp M.BlockNew [c 1, int 4])
        , set 3 (M.ListOp M.BlockSplitLo [c 2, int 2])
        , set 4 (M.ListOp M.BlockSplitHi [c 2, int 2])
        , set 5 (M.ListOp M.BlockJoin [c 3, c 4])
        , set 0 (M.ListOp M.AddrFree [c 1, c 5])
        ]
    mainFn = mkFn "main"
        [ M.Ghost Map.empty (M.GhostFunction "resizeDrop" "resizeDrop" False)
        , M.Ghost Map.empty (M.GhostFunction "splitJoin" "splitJoin" False)
        , set 0 (M.Use (int 0))
        ]

bitwiseShiftParity :: IO TestResult
bitwiseShiftParity = withProbe $ \exe -> do
    r1 <- compareScalarProgram exe "bitwise" id bitwiseShiftProgram
    r2 <- compareProofRuleProgram exe "bitwiseProof" ["ExecutionStep::ApplyFresh"] bitwiseShiftProgram
    pure (r1 `orElse` r2)

bitwiseShiftProgram :: M.Program
bitwiseShiftProgram = M.Program Map.empty (Map.singleton "bitwise" bitwiseFn) mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing
  where
    l = M.Local
    c = M.Copy . l
    int = M.Const . M.CInt
    set d = M.Assign (l d)
    locals = Map.fromList [(l i, M.LocalDecl TInt Nothing) | i <- [0..4]]
    bitwiseFn = M.Function "bitwise" [l 1, l 2] (Just TInt) locals
        (Map.singleton (M.BlockId 0) (M.BasicBlock
            [ set 3 (M.ListOp M.BitAnd [c 1, int 255])
            , set 3 (M.ListOp M.BitAnd [int 15, c 1])
            , set 3 (M.ListOp M.BitAnd [int 31, int 7])
            , set 3 (M.ListOp M.BitAnd [c 1, int (-1)])
            , set 3 (M.ListOp M.BitAnd [c 1, c 2])
            , set 3 (M.ListOp M.BitOr [c 3, int 1])
            , set 3 (M.ListOp M.BitXor [c 3, c 2])
            , set 4 (M.ListOp M.Shl [c 3, int 3])
            , set 4 (M.ListOp M.Shl [c 4, c 2])
            , set 4 (M.ListOp M.Lshr [c 4, int 1])
            , set 4 (M.ListOp M.Lshr [c 4, int 0])
            , set 0 (M.ListOp M.Lshr [c 4, c 2])
            ] M.Return)) [] [] [] [] [] M.emptySpec
    app builtin = S.FApp (S.CTerm (builtinFunct builtin))
    equal x y = S.ProofAssert (app (T.Rel T.Eq) [x, y])
    x = S.ATerm "x"
    y = S.ATerm "y"
    rule = M.Ghost Map.empty (M.GhostProof "bitwiseProof" ["x", "y"] [] []
        [ equal (app T.BitAnd [x, y]) (app T.BitAnd [x, y])
        , equal (app T.BitOr [x, y]) (app T.BitOr [x, y])
        , equal (app T.BitXor [x, y]) (app T.BitXor [x, y])
        , equal (app T.Shl [x, y]) (app T.Shl [x, y])
        , equal (app T.Lshr [x, y]) (app T.Lshr [x, y])
        ])
    mainFn = M.Function "main" [] (Just TInt) (Map.singleton (l 0) (M.LocalDecl TInt Nothing))
        (Map.singleton (M.BlockId 0) (M.BasicBlock
            [ M.Ghost Map.empty (M.GhostFunction "bitwise" "bitwise" False)
            , rule
            , set 0 (M.Use (int 0))
            ] M.Return)) [] [] [] [] [] M.emptySpec

systemIoListOpParity :: IO TestResult
systemIoListOpParity = withProbe $ \exe -> compareScalarProgram exe "main" id systemIoListOpProgram

systemIoListOpProgram :: M.Program
systemIoListOpProgram = M.Program Map.empty Map.empty mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing
  where
    l = M.Local
    c = M.Copy . l
    int = M.Const . M.CInt
    set d = M.Assign (l d)
    locals = Map.fromList [(l i, M.LocalDecl TInt Nothing) | i <- [0..3]]
    stmts =
        [ set 1 (M.ListOp M.ReadByte [])
        , set 2 (M.ListOp M.WriteByte [c 1])
        , set 2 (M.ListOp M.WriteError [int 65])
        , set 2 (M.ListOp M.ArgCount [])
        , set 2 (M.ListOp M.FileLoad [])
        , set 2 (M.ListOp M.ArgByte [int 0, c 1])
        , set 2 (M.ListOp M.PathByte [int 47])
        , set 2 (M.ListOp M.FileByte [int 0])
        , set 2 (M.ListOp M.StoreByte [int 10])
        , set 2 (M.ListOp M.FileStore [])
        , set 3 (M.ListOp M.RawLoadByte [c 1])
        , set 3 (M.ListOp M.Syscall0 [int 39])
        , set 3 (M.ListOp M.Syscall1 [int 60, int 0])
        , set 3 (M.ListOp M.Syscall6 [int 9, int 0, int 4096, int 3, int 34, int (-1), int 0])
        , set 3 (M.ListOp M.RuntimeState [])
        , set 3 (M.ListOp M.RawLoadInt [c 1])
        , set 3 (M.ListOp M.RawStoreInt [c 1, c 2])
        , set 0 (M.ListOp M.RawStoreByte [c 1, int 7])
        ]
    mainFn = M.Function "main" [] (Just TInt) locals (Map.singleton (M.BlockId 0) (M.BasicBlock stmts M.Return)) [] [] [] [] [] M.emptySpec

wordNarrowParity :: IO TestResult
wordNarrowParity = withProbe $ \exe -> compareScalarProgram exe "narrowing" id wordNarrowProgram

wordNarrowProgram :: M.Program
wordNarrowProgram = M.Program Map.empty (Map.singleton "narrowing" narrowFn) mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing
  where
    l = M.Local
    c = M.Copy . l
    int = M.Const . M.CInt
    set d = M.Assign (l d)
    locals = Map.fromList [(l i, M.LocalDecl ty Nothing) | (i, ty) <-
        [ (0, TInt), (1, TInt), (2, TByte), (3, TWord True 16)
        , (4, TByte), (5, TWord True 8), (6, TWord True 16), (7, TWord True 32)
        , (8, TWord False 16), (9, TWord False 32), (10, TInt)
        ]]
    narrowFn = M.Function "narrowing" [l 1, l 2, l 3] (Just TInt) locals
        (Map.singleton (M.BlockId 0) (M.BasicBlock
            [ set 4 (M.ListOp M.ToByte [c 1])
            , set 10 (M.ListOp M.FromByte [c 4])
            , set 5 (M.ListOp (M.Narrow True 8) [c 1])
            , set 6 (M.ListOp (M.Narrow True 16) [c 1])
            , set 7 (M.ListOp (M.Narrow True 32) [c 1])
            , set 8 (M.ListOp (M.Narrow False 16) [c 1])
            , set 9 (M.ListOp (M.Narrow False 32) [c 1])
            , set 10 (M.ListOp M.ToByte [c 10])
            , set 0 (M.ListOp M.FromByte [c 2])
            ] M.Return)) [] [] [] [] [] M.emptySpec
    mainFn = M.Function "main" [] (Just TInt) (Map.singleton (l 0) (M.LocalDecl TInt Nothing))
        (Map.singleton (M.BlockId 0) (M.BasicBlock
            [ M.Ghost Map.empty (M.GhostFunction "narrowing" "narrowing" False)
            , set 0 (M.Use (int 0))
            ] M.Return)) [] [] [] [] [] M.emptySpec

scalarArithmeticParity :: IO TestResult
scalarArithmeticParity = withProbe $ \exe -> case compileSource "return 0;" of
    Error e -> pure (Just e)
    Ok p -> compareScalarProgram exe "main" id (withScalarMain p [(0, M.BasicBlock statements M.Return)])
  where
    bin dest op lhs rhs = M.Assign (M.Local dest) (M.BinaryOp op lhs rhs)
    local = M.Copy . M.Local
    int = M.Const . M.CInt
    statements =
        [ setInt 1 11
        , bin 2 M.Add (local 1) (int 3)
        , bin 2 M.Sub (local 2) (int 2)
        , bin 2 M.Mul (local 2) (local 1)
        , bin 2 M.Div (local 2) (int 2)
        , bin 0 M.Mod (local 2) (int 0)
        ]

scalarComparisonParity :: IO TestResult
scalarComparisonParity = withProbe $ \exe -> case compileSource (unlines
    [ "fn pick(x: Int, y: Int) -> Int {"
    , "    t = x;"
    , "    flag = t >= y;"
    , "    t = 0;"
    , "    if flag { return t; };"
    , "    return y;"
    , "};"
    , "return 0;"
    ]) of
    Error e -> pure (Just e)
    Ok p -> compareScalarProgram exe "pick" id p

blockAssertionParity :: IO TestResult
blockAssertionParity = withProbe $ \exe -> case compileSource (unlines
    [ "v = 11;"
    , "affirm v + 3 > v;"
    , "v = 5;"
    , "affirm v = 5;"
    , "return v;"
    ]) of
    Error e -> pure (Just e)
    Ok p -> compareScalarProgram exe "main" id p

blockDefinitionParity :: IO TestResult
blockDefinitionParity = withProbe $ \exe -> case compileSource (unlines
    [ "x = 6;"
    , "define saved = x + 1;"
    , "x = 14;"
    , "affirm saved = 7;"
    , "define later = saved + 2;"
    , "affirm later = 9;"
    , "return x;"
    ]) of
    Error e -> pure (Just e)
    Ok p -> compareScalarProgram exe "main" id p

scalarContractParity :: IO TestResult
scalarContractParity = withProbe $ \exe -> case compileSource (unlines
    [ "fn pick(flag: Bool, x: Int) -> Int"
    , "    [{ affirm x >= 0; affirm x + 1 > x; }]"
    , "    [{ affirm return >= x; }] {"
    , "    if flag { return x + 1; };"
    , "    return x;"
    , "};"
    , "return 0;"
    ]) of
    Error e -> pure (Just e)
    Ok p -> compareScalarProgram exe "pick" id p

builtinRewriteParity :: IO TestResult
builtinRewriteParity = withProbe $ \exe -> do
    ruleResult <- compareProofRuleWith exe "positiveRewrite" ["ExecutionStep::Check", "ExecutionStep::Assume"] $ unlines
        [ "proof positiveRewrite(x) [{ affirm x > 0; }] [{ }] {"
        , "    rewrite refl x + 1;"
        , "    rewrite checkGtZero x + 1;"
        , "    rewrite checkRel x + 1 > x;"
        , "};"
        , "return 0;"
        ]
    case ruleResult of
        Just _ -> pure ruleResult
        Nothing -> case compileSource (unlines
            [ "x = 4;"
            , "define saved = x + 1;"
            , "rewrite refl saved + 2;"
            , "rewrite checkGtZero saved;"
            , "rewrite checkRel saved > x;"
            , "rewrite eval x;"
            , "rewrite evalAll;"
            , "return x;"
            ]) of
            Error e -> pure (Just e)
            Ok p -> compareScalarProgram exe "main" id p

userRewriteBlockFixture :: Result (String, M.Program) String
userRewriteBlockFixture = compileSource (unlines
    [ "proof shiftBounds(x, y)"
    , "    [{ affirm y >= 0; define sum = x + y; affirm sum > 0; }]"
    , "    [{ define next = sum + 1; affirm next > x; }] {"
    , "    define sum = x + y;"
    , "    affirm sum > 0;"
    , "};"
    , "axiom nonnegAx(n) [{ affirm n >= 0; }] [{ affirm n + 1 > 0; }];"
    , "fn bounded(a: Int) -> Int"
    , "    [{ rewrite nonnegAx a; }]"
    , "    [{ rewrite shiftBounds return 1; }] {"
    , "    return a + 1;"
    , "};"
    , "x = 4;"
    , "define saved = x + 1;"
    , "rewrite shiftBounds saved 2;"
    , "rewrite nonnegAx x;"
    , "rewrite eqToLtPlus1 x;"
    , "y = bounded(x);"
    , "return y;"
    ]) `bindResult` scalarFixture id

userRewriteBlockParity :: IO TestResult
userRewriteBlockParity = withProbe $ \exe -> case userRewriteBlockFixture of
    Error e -> pure (Just e)
    Ok (input, decoded) -> case prepareEncodedTexts (encodePrepared False decoded) of
        Error e -> pure (Just e)
        Ok functions -> do
            mainRes <- checkFn exe input functions "main"
            case mainRes of
                Just _ -> pure mainRes
                Nothing -> checkFn exe input functions "bounded"
  where
    checkFn exe input functions name = case lookup name functions of
        Nothing -> pure (Just ("Haskell did not encode function " ++ name))
        Just expected -> do
            actual <- runWithInputFull exe ("execution-blocks " ++ name ++ "\n" ++ input)
            pure (testAssertEq actual (ExitSuccess, expected, ""))

userRewriteRuleFixture :: Result (String, M.Program) String
userRewriteRuleFixture = compileSource (unlines
    [ "proof stepRule(x)"
    , "    [{ define next = x + 1; affirm next > 0; }]"
    , "    [{ define twice = next + 1; affirm twice > x; }] {"
    , "    define next = x + 1;"
    , "    affirm next > 0;"
    , "};"
    , "axiom boundRule(j, n)"
    , "    [{ affirm j >= 0; affirm forall j in 0..n: j + 1 > j; }]"
    , "    [{ affirm j + 1 > 0; affirm forall j in 0..n: j + 2 > j; }];"
    , "proof composed(a, m)"
    , "    [{ affirm a >= 0; rewrite stepRule a; }]"
    , "    [{ affirm a + 2 > a; }] {"
    , "    define shifted = a + 1;"
    , "    rewrite stepRule shifted;"
    , "    rewrite boundRule a m;"
    , "    rewrite eqToGtZero shifted;"
    , "};"
    , "return 0;"
    ]) `bindResult` scalarFixture id

userRewriteRuleParity :: IO TestResult
userRewriteRuleParity = withProbe $ \exe -> case userRewriteRuleFixture of
    Error e -> pure (Just e)
    Ok (input, decoded) -> case prepareEncodedTexts (encodePrepared False decoded) of
        Error e -> pure (Just e)
        Ok encoded -> case lookup "rule composed" encoded of
            Nothing -> pure (Just "Haskell did not encode rule composed")
            Just expected -> case filter (not . (`isInfixOf` expected)) ["ExecutionStep::Check", "ExecutionStep::Assume", "ExecutionStep::Scoped", "ExecutionStep::AssumeForall"] of
                [] -> do
                    actual <- runWithInputFull exe ("proof-rule composed\n" ++ input)
                    pure (testAssertEq actual (ExitSuccess, expected, ""))
                missing -> pure (Just ("Haskell omitted expected rewrite steps: " ++ show missing))

userRewriteRefusalParity :: IO TestResult
userRewriteRefusalParity = withProbe $ \exe -> case compileSource "return 0;" of
    Error e -> pure (Just e)
    Ok base -> foldr orElse Nothing <$> mapM (checkCase exe) (cases base)
  where
    app b = S.FApp (S.CTerm (builtinFunct b))
    gt x y = app (T.Rel T.Gt) [x, y]
    ge x y = app (T.Rel T.GtEq) [x, y]
    lt x y = app (T.Rel T.Lt) [x, y]
    zero = S.CTerm (S.VInt 0)
    one = S.CTerm (S.VInt 1)
    forallTerm = S.Forall "j" [ge (S.BVar "j") zero, lt (S.BVar "j") one] (gt (S.BVar "j") zero)
    nestedForall = app T.Plus [forallTerm, one]
    ruleOne = M.Ghost Map.empty (M.GhostProof "needOne" ["x"] [S.ProofAssert (gt (S.ATerm "x") zero)] [S.ProofAssert (ge (S.ATerm "x") zero)] [])
    ruleTwo = M.Ghost Map.empty (M.GhostProof "needTwo" ["x", "y"] [S.ProofAssert (gt (S.ATerm "x") (S.ATerm "y"))] [] [])
    envMain = Map.singleton "v" (M.Copy (M.Local 1))
    rewriteStmt r = M.Ghost envMain (M.GhostValidation (S.Rewrite r))
    withMain base stmts = withScalarMain base [(0, M.BasicBlock (ruleOne : ruleTwo : setInt 1 5 : stmts ++ [setInt 0 0]) M.Return)]
    withBadRule base name badClause = withScalarMain base
        [(0, M.BasicBlock [ruleOne, ruleTwo, M.Ghost Map.empty (M.GhostProof name ["a"] [] [] [badClause]), setInt 0 0] M.Return)]
    withBadReq base badClause =
        let helper = M.Function "badReq" [M.Local 1] (Just TInt)
                (Map.fromList [(M.Local 0, M.LocalDecl TInt Nothing), (M.Local 1, M.LocalDecl TInt (Just "a"))])
                (Map.singleton (M.BlockId 0) (M.BasicBlock [setInt 0 0] M.Return))
                [] [] [] [] []
                (M.emptySpec { M.specRequires = [badClause], M.specEnv = Map.singleton "a" (M.Copy (M.Local 1)) })
         in (withScalarMain base [(0, M.BasicBlock [ruleOne, ruleTwo, M.Ghost Map.empty (M.GhostFunction "badReq" "badReq" True), setInt 0 0] M.Return)])
                { M.progFunctions = Map.singleton "badReq" helper }
    cases base =
        [ ("execution-blocks main", Left "an operation in main", "an operation in main\n", withMain base [rewriteStmt (S.UserRewrite "needOne" [forallTerm])])
        , ("execution-blocks main", Left "an operation in main", "an operation in main\n", withMain base [rewriteStmt (S.UserRewrite "needOne" [nestedForall])])
        , ("execution-blocks main", Left "an operation in main", "an operation in main\n", withMain base [rewriteStmt (S.UserRewrite "needTwo" [S.ATerm "v"])])
        , ("execution-blocks badReq", Left "an operation in badReq", "an operation in badReq\n", withBadReq base (S.Rewrite (S.UserRewrite "needOne" [forallTerm])))
        , ("execution-blocks badReq", Left "an operation in badReq", "an operation in badReq\n", withBadReq base (S.Rewrite (S.UserRewrite "needTwo" [S.ATerm "a"])))
        , ("proof-rule badForall", Right "rule badForall", "unmodeled proof rule\n", withBadRule base "badForall" (S.Rewrite (S.UserRewrite "needOne" [forallTerm])))
        , ("proof-rule badArity", Right "rule badArity", "unmodeled proof rule\n", withBadRule base "badArity" (S.Rewrite (S.UserRewrite "needTwo" [S.ATerm "a"])))
        ]
    checkCase exe (req, expectedHaskell, expectedErr, prog) = case scalarFixture id prog of
        Error e -> pure (Just e)
        Ok (input, decoded) -> case (expectedHaskell, encodePrepared False decoded) of
            (Left want, Left got) | got == want -> runCheck exe req input expectedErr
            (Left want, other) -> pure (Just (req ++ ": expected Haskell Left " ++ show want ++ ", got " ++ show (fmap (map fst) other)))
            (Right absentRule, Right entries) | Nothing == lookup absentRule entries -> runCheck exe req input expectedErr
            (Right absentRule, other) -> pure (Just (req ++ ": expected Haskell to omit " ++ absentRule ++ ", got " ++ show (fmap (map fst) other)))
    runCheck exe req input expectedErr = do
        actual <- runWithInputFull exe (req ++ "\n" ++ input)
        pure (fmap ((req ++ ": ") ++) (testAssertEq actual (ExitSuccess, "1\n", expectedErr)))

literalBlockParity :: IO TestResult
literalBlockParity = withProbe $ \exe -> case compileSource (unlines
    [ "fn pick(flag: Bool) -> Int"
    , "    [{ affirm size(#[4, 5]) = 2; }] [{ affirm return >= 0; }] {"
    , "    if flag { affirm get(get([[11, 12], [21, 22]], 1), 0) = 21; return 1; };"
    , "    affirm get(#[4, 5], 0) = 4;"
    , "    return 0;"
    , "};"
    , "return 0;"
    ]) of
    Error e -> pure (Just e)
    Ok p -> compareScalarProgram exe "pick" id p

scalarCallParity :: IO TestResult
scalarCallParity = withProbe $ \exe -> case compileSource (unlines
    [ "fn bump(x: Int, flag: Bool) -> Int"
    , "    [{ affirm x >= 0; }] [{ affirm return = x + 1; }] { return x + 1; };"
    , "x = 4;"
    , "y = bump(x, true);"
    , "y = bump(y, false);"
    , "affirm y = 6;"
    , "return y;"
    ]) of
    Error e -> pure (Just e)
    Ok p -> compareScalarProgram exe "main" id p

structCompositeParity :: IO TestResult
structCompositeParity = withProbe $ \exe ->
    compareScalarProgram exe "stepPair" id structCompositeProgram

structCompositeProgram :: M.Program
structCompositeProgram = M.Program types fns mainFn Map.empty invariants Map.empty Map.empty Map.empty protocols Nothing
  where
    l = M.Local
    c = M.Copy . l
    int = M.Const . M.CInt
    set d = M.Assign (l d)
    pairTy = TNamed "Pair" []
    boxIntTy = TNamed "Box" [T.ArgType TInt]
    closureTy = TBoxedClosure False (TFn [TInt] TInt)
    protocols = Map.fromList [("List", "List"), ("Box", "Box")]
    types = Map.fromList
        [ ("Pair", M.StructDecl [("lo", TInt), ("hi", TInt)])
        , ("Box", M.StructDecl [("addr", TInt), ("blk", TInt)])
        ]
    le x y = S.FApp (S.CTerm (builtinFunct (T.Rel T.LtEq))) [x, y]
    invariants = Map.singleton "Pair" [S.ProofAssert (le (S.ATerm "lo") (S.ATerm "hi"))]
    idPairLocals = Map.fromList [(l 0, M.LocalDecl pairTy Nothing), (l 1, M.LocalDecl pairTy (Just "q"))]
    idPairFn = M.Function "idPair" [l 1] (Just pairTy) idPairLocals
        (Map.singleton (M.BlockId 0) (M.BasicBlock [set 0 (M.Use (c 1))] M.Return))
        [] [] [] [] [] M.emptySpec
    thunkLocals = Map.fromList
        [ (l 0, M.LocalDecl TInt Nothing)
        , (l 1, M.LocalDecl TInt (Just "cap"))
        , (l 2, M.LocalDecl TInt (Just "x"))
        ]
    thunkFn = M.Function "thunk" [l 1, l 2] (Just TInt) thunkLocals
        (Map.singleton (M.BlockId 0) (M.BasicBlock [set 0 (M.Use (c 2))] M.Return))
        [] [] [l 1] [] [] M.emptySpec
    stepLocals = Map.fromList
        [ (l 0, M.LocalDecl TInt Nothing)
        , (l 1, M.LocalDecl pairTy (Just "p"))
        , (l 2, M.LocalDecl boxIntTy (Just "bx"))
        , (l 3, M.LocalDecl TInt Nothing)
        , (l 4, M.LocalDecl TInt Nothing)
        , (l 5, M.LocalDecl pairTy Nothing)
        , (l 6, M.LocalDecl pairTy Nothing)
        , (l 7, M.LocalDecl TInt Nothing)
        , (l 8, M.LocalDecl TInt Nothing)
        , (l 9, M.LocalDecl boxIntTy Nothing)
        , (l 10, M.LocalDecl TInt Nothing)
        , (l 11, M.LocalDecl pairTy Nothing)
        , (l 12, M.LocalDecl TInt Nothing)
        , (l 13, M.LocalDecl closureTy Nothing)
        , (l 14, M.LocalDecl pairTy Nothing)
        ]
    stepBlocks = Map.fromList
        [ (M.BlockId 0, M.BasicBlock
            [ set 3 (M.ReadField (c 1) "Pair" "lo")
            , set 4 (M.ReadField (c 1) "Pair" "hi")
            , set 5 (M.MakeData "Pair" [("lo", c 3), ("hi", c 4)])
            , set 6 (M.AsVariant (c 5) "Pair")
            , set 7 (M.ReadField (c 2) "Box<Int>" "addr")
            , set 8 (M.ReadField (c 2) "Box<Int>" "blk")
            , set 9 (M.MakeBox (c 3))
            , set 10 (M.Unbox (c 9))
            , set 11 (M.CopyOf (c 6))
            , set 12 (M.Unsize (c 10))
            , set 13 (M.PackClosure (M.Move (l 12)) "thunk")
            ] (M.Call (M.Const (M.CFn "idPair")) [c 11] (l 14) (M.BlockId 1)))
        , (M.BlockId 1, M.BasicBlock
            [ set 0 (M.ReadField (c 14) "Pair" "hi") ] M.Return)
        ]
    stepFn = M.Function "stepPair" [l 1, l 2] (Just TInt) stepLocals stepBlocks [] [] [] [] [] M.emptySpec
    fns = Map.fromList [("idPair", idPairFn), ("thunk", thunkFn), ("stepPair", stepFn)]
    mainFn = M.Function "main" [] (Just TInt) (Map.singleton (l 0) (M.LocalDecl TInt Nothing))
        (Map.singleton (M.BlockId 0) (M.BasicBlock
            [ M.Ghost Map.empty (M.GhostFunction "idPair" "idPair" False)
            , M.Ghost Map.empty (M.GhostFunction "thunk" "thunk" False)
            , M.Ghost Map.empty (M.GhostFunction "stepPair" "stepPair" False)
            , set 0 (M.Use (int 0))
            ] M.Return)) [] [] [] [] [] M.emptySpec

enumSwitchParity :: IO TestResult
enumSwitchParity = withProbe $ \exe -> do
    r1 <- compareScalarProgram exe "classify2" id enumSwitchProgram
    case r1 of
        Just _ -> pure r1
        Nothing -> compareScalarProgram exe "classify3" id enumSwitchProgram

enumSwitchProgram :: M.Program
enumSwitchProgram = M.Program types fns mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing
  where
    l = M.Local
    c = M.Copy . l
    int = M.Const . M.CInt
    set d = M.Assign (l d)
    optTy = TNamed "Opt" []
    triTy = TNamed "Tri" []
    types = Map.fromList
        [ ("Opt", M.EnumDecl [("None", []), ("Some", [("val", TInt)])])
        , ("Tri", M.EnumDecl [("A", [("x", TInt)]), ("B", [("y", TInt), ("z", TInt)]), ("C", [("w", TInt)])])
        ]
    c2Locals = Map.fromList
        [ (l 0, M.LocalDecl TInt Nothing)
        , (l 1, M.LocalDecl optTy (Just "o"))
        , (l 2, M.LocalDecl optTy Nothing)
        , (l 3, M.LocalDecl TBool Nothing)
        , (l 4, M.LocalDecl (TVariant "Opt::Some") Nothing)
        ]
    c2Blocks = Map.fromList
        [ (M.BlockId 0, M.BasicBlock
            [ set 2 (M.MakeData "Opt::Some" [("val", int 42)])
            , set 3 (M.IsVariant (c 1) "Opt::Some")
            ] (M.SwitchBool (c 3) (M.BlockId 1) (M.BlockId 2)))
        , (M.BlockId 1, M.BasicBlock
            [ set 4 (M.AsVariant (c 1) "Opt::Some")
            , set 0 (M.ReadField (c 4) "Opt::Some" "val")
            ] M.Return)
        , (M.BlockId 2, M.BasicBlock
            [ set 0 (M.Use (int 0)) ] M.Return)
        ]
    c2Fn = M.Function "classify2" [l 1] (Just TInt) c2Locals c2Blocks [] [] [] [] [] M.emptySpec
    c3Locals = Map.fromList
        [ (l 0, M.LocalDecl TInt Nothing)
        , (l 1, M.LocalDecl triTy (Just "t"))
        , (l 2, M.LocalDecl TBool Nothing)
        , (l 3, M.LocalDecl (TVariant "Tri::A") Nothing)
        , (l 4, M.LocalDecl TBool Nothing)
        , (l 5, M.LocalDecl (TVariant "Tri::B") Nothing)
        , (l 6, M.LocalDecl TInt Nothing)
        , (l 7, M.LocalDecl TInt Nothing)
        , (l 8, M.LocalDecl (TVariant "Tri::C") Nothing)
        ]
    c3Blocks = Map.fromList
        [ (M.BlockId 0, M.BasicBlock
            [ set 2 (M.IsVariant (c 1) "Tri::A") ] (M.SwitchBool (c 2) (M.BlockId 1) (M.BlockId 2)))
        , (M.BlockId 1, M.BasicBlock
            [ set 3 (M.AsVariant (c 1) "Tri::A")
            , set 0 (M.ReadField (c 3) "Tri::A" "x")
            ] M.Return)
        , (M.BlockId 2, M.BasicBlock [] (M.Goto (M.BlockId 3)))
        , (M.BlockId 3, M.BasicBlock
            [ set 4 (M.IsVariant (c 1) "Tri::B") ] (M.SwitchBool (c 4) (M.BlockId 4) (M.BlockId 5)))
        , (M.BlockId 4, M.BasicBlock
            [ set 5 (M.AsVariant (c 1) "Tri::B")
            , set 6 (M.ReadField (c 5) "Tri::B" "y")
            , set 7 (M.ReadField (c 5) "Tri::B" "z")
            , set 0 (M.BinaryOp M.Add (c 6) (c 7))
            ] M.Return)
        , (M.BlockId 5, M.BasicBlock
            [ set 8 (M.AsVariant (c 1) "Tri::C")
            , set 0 (M.ReadField (c 8) "Tri::C" "w")
            ] M.Return)
        ]
    c3Fn = M.Function "classify3" [l 1] (Just TInt) c3Locals c3Blocks [] [] [] [] [] M.emptySpec
    fns = Map.fromList [("classify2", c2Fn), ("classify3", c3Fn)]
    mainFn = M.Function "main" [] (Just TInt) (Map.singleton (l 0) (M.LocalDecl TInt Nothing))
        (Map.singleton (M.BlockId 0) (M.BasicBlock
            [ M.Ghost Map.empty (M.GhostFunction "classify2" "classify2" False)
            , M.Ghost Map.empty (M.GhostFunction "classify3" "classify3" False)
            , set 0 (M.Use (int 0))
            ] M.Return)) [] [] [] [] [] M.emptySpec

sequenceOpsParity :: IO TestResult
sequenceOpsParity = withProbe $ \exe ->
    compareScalarProgram exe "seqOps" id sequenceOpsProgram

sequenceOpsProgram :: M.Program
sequenceOpsProgram = M.Program Map.empty (Map.singleton "seqOps" seqFn) mainFn Map.empty Map.empty Map.empty Map.empty Map.empty protocols Nothing
  where
    l = M.Local
    c = M.Copy . l
    int = M.Const . M.CInt
    set d = M.Assign (l d)
    protocols = Map.fromList [("List", "List"), ("Box", "Box")]
    listInt = TNamed "List" [T.ArgType TInt]
    arr3 = TArrayOf TInt (T.SizeConst 3)
    arr2 = TArrayOf TInt (T.SizeConst 2)
    arrAny = TArrayOf TInt T.SizeAny
    boxArr3 = TNamed "Box" [T.ArgType arr3]
    boxArrAny = TNamed "Box" [T.ArgType arrAny]
    locals = Map.fromList [(l i, M.LocalDecl ty n) | (i, ty, n) <-
        [ (0, TInt, Nothing)
        , (1, listInt, Just "xs")
        , (2, boxArr3, Just "ba")
        , (3, listInt, Nothing)
        , (4, listInt, Nothing)
        , (5, listInt, Nothing)
        , (6, TInt, Nothing)
        , (7, TInt, Nothing)
        , (8, TInt, Nothing)
        , (9, TInt, Nothing)
        , (10, arr2, Nothing)
        , (11, arrAny, Nothing)
        , (12, arr3, Nothing)
        , (13, boxArrAny, Nothing)
        , (14, boxArrAny, Nothing)
        , (15, boxArr3, Nothing)
        , (16, arr3, Nothing)
        , (17, arrAny, Nothing)
        ]]
    stmts =
        [ set 3 (M.Use (M.Const (M.CList [M.CInt 10, M.CInt 20])))
        , set 4 (M.ListOp M.Push [c 3, int 30])
        , set 5 (M.ListOp M.Pop [c 4])
        , set 6 (M.ListOp M.Length [c 5])
        , set 7 (M.ListOp M.Get [c 5, int 0])
        , set 5 (M.ListOp M.Set [c 5, int 1, int 99])
        , set 8 (M.ListOp M.First [c 5])
        , set 9 (M.ListOp M.Last [c 5])
        , set 10 (M.ListOp M.FromList [c 5])
        , set 11 (M.ListOp M.FromList [c 1])
        , set 12 (M.ListOp M.NewArray [int 3, int 7])
        , set 13 (M.ListOp M.NewBoxed [int 4, int 0])
        , set 14 (M.ListOp M.NewEmptyBoxed [])
        , set 15 (M.MakeBox (c 12))
        , set 16 (M.Unbox (c 15))
        , set 17 (M.Unsize (c 16))
        , set 0 (M.BinaryOp M.Add (c 8) (c 9))
        ]
    seqFn = M.Function "seqOps" [l 1, l 2] (Just TInt) locals
        (Map.singleton (M.BlockId 0) (M.BasicBlock stmts M.Return)) [] [] [] [] [] M.emptySpec
    mainFn = M.Function "main" [] (Just TInt) (Map.singleton (l 0) (M.LocalDecl TInt Nothing))
        (Map.singleton (M.BlockId 0) (M.BasicBlock
            [ M.Ghost Map.empty (M.GhostFunction "seqOps" "seqOps" False)
            , set 0 (M.Use (int 0))
            ] M.Return)) [] [] [] [] [] M.emptySpec

sizeParamArrayParity :: IO TestResult
sizeParamArrayParity = withProbe $ \exe -> do
    r1 <- compareScalarProgram exe "makeSized" id sizeParamArrayProgram
    case r1 of
        Just _ -> pure r1
        Nothing -> compareScalarProgram exe "callSized" id sizeParamArrayProgram

sizeParamArrayProgram :: M.Program
sizeParamArrayProgram = M.Program Map.empty fns mainFn Map.empty Map.empty Map.empty Map.empty Map.empty protocols Nothing
  where
    l = M.Local
    c = M.Copy . l
    int = M.Const . M.CInt
    set d = M.Assign (l d)
    protocols = Map.fromList [("List", "List"), ("Box", "Box")]
    listInt = TNamed "List" [T.ArgType TInt]
    arrN = TArrayOf TInt (T.SizeParam "n")
    boxArrN = TNamed "Box" [T.ArgType arrN]
    makeLocals = Map.fromList
        [ (l 0, M.LocalDecl arrN Nothing)
        , (l 1, M.LocalDecl listInt (Just "xs"))
        , (l 2, M.LocalDecl boxArrN (Just "ba"))
        , (l 3, M.LocalDecl TInt (Just "n"))
        , (l 4, M.LocalDecl arrN Nothing)
        ]
    makeFn = M.Function "makeSized" [l 1, l 2, l 3] (Just arrN) makeLocals
        (Map.singleton (M.BlockId 0) (M.BasicBlock
            [ set 4 (M.ListOp M.NewArray [c 3, int 7])
            , set 0 (M.ListOp M.FromList [c 1])
            ] M.Return))
        ["n"] [] [] [] [] M.emptySpec
    callLocals = Map.fromList
        [ (l 0, M.LocalDecl TInt Nothing)
        , (l 1, M.LocalDecl listInt (Just "xs"))
        , (l 2, M.LocalDecl boxArrN (Just "ba"))
        , (l 3, M.LocalDecl TInt (Just "n"))
        , (l 4, M.LocalDecl arrN Nothing)
        ]
    callBlocks = Map.fromList
        [ (M.BlockId 0, M.BasicBlock [] (M.Call (M.Const (M.CFn "makeSized")) [c 1, c 2, c 3] (l 4) (M.BlockId 1)))
        , (M.BlockId 1, M.BasicBlock [set 0 (M.ListOp M.Length [c 4])] M.Return)
        ]
    callFn = M.Function "callSized" [l 1, l 2, l 3] (Just TInt) callLocals callBlocks ["n"] [] [] [] [] M.emptySpec
    fns = Map.fromList [("makeSized", makeFn), ("callSized", callFn)]
    mainFn = M.Function "main" [] (Just TInt) (Map.singleton (l 0) (M.LocalDecl TInt Nothing))
        (Map.singleton (M.BlockId 0) (M.BasicBlock
            [ M.Ghost Map.empty (M.GhostFunction "makeSized" "makeSized" False)
            , M.Ghost Map.empty (M.GhostFunction "callSized" "callSized" False)
            , set 0 (M.Use (int 0))
            ] M.Return)) [] [] [] [] [] M.emptySpec

compositeRefusalParity :: IO TestResult
compositeRefusalParity = withProbe $ \exe -> do
    r1 <- checkRefusal exe "main" makeListProg
    case r1 of
        Just _ -> pure r1
        Nothing -> checkRefusal exe "badSize" badSizeProg
  where
    l = M.Local
    int = M.Const . M.CInt
    set d = M.Assign (l d)
    protocols = Map.fromList [("List", "List"), ("Box", "Box")]
    listInt = TNamed "List" [T.ArgType TInt]
    arrN = TArrayOf TInt (T.SizeParam "n")
    makeListProg = M.Program Map.empty Map.empty
        (M.Function "main" [] (Just TInt)
            (Map.fromList [(l 0, M.LocalDecl TInt Nothing), (l 1, M.LocalDecl listInt Nothing)])
            (Map.singleton (M.BlockId 0) (M.BasicBlock [set 1 (M.MakeList [int 1, int 2]), set 0 (M.Use (int 0))] M.Return))
            [] [] [] [] [] M.emptySpec)
        Map.empty Map.empty Map.empty Map.empty Map.empty protocols Nothing
    badSizeFn = M.Function "badSize" [l 1] (Just arrN)
        (Map.fromList [(l 0, M.LocalDecl arrN Nothing), (l 1, M.LocalDecl TInt (Just "n"))])
        (Map.singleton (M.BlockId 0) (M.BasicBlock [set 0 (M.ListOp M.NewArray [int 3, int 0])] M.Return))
        ["n"] [] [] [] [] M.emptySpec
    badSizeProg = M.Program Map.empty (Map.singleton "badSize" badSizeFn)
        (M.Function "main" [] (Just TInt) (Map.singleton (l 0) (M.LocalDecl TInt Nothing))
            (Map.singleton (M.BlockId 0) (M.BasicBlock
                [ M.Ghost Map.empty (M.GhostFunction "badSize" "badSize" False)
                , set 0 (M.Use (int 0))
                ] M.Return))
            [] [] [] [] [] M.emptySpec)
        Map.empty Map.empty Map.empty Map.empty Map.empty protocols Nothing
    checkRefusal exe fnName prog = case scalarFixture id prog of
        Error e -> pure (Just e)
        Ok (input, decoded) -> case encodePrepared False decoded of
            Left err | err == "an operation in " ++ fnName -> do
                actual <- runWithInputFull exe ("execution-blocks " ++ fnName ++ "\n" ++ input)
                pure (testAssertEq actual (ExitSuccess, "1\n", err ++ "\n"))
            Left e -> pure (Just ("Different Haskell refusal for " ++ fnName ++ ": " ++ e))
            Right _ -> pure (Just ("Haskell did not refuse " ++ fnName))

compareScalarFunctions :: FilePath -> [(String, [String])] -> String -> IO TestResult
compareScalarFunctions exe = compareScalarFunctionsWith exe compileSource

compareScalarFunctionsWith :: FilePath -> (String -> Result M.Program String) -> [(String, [String])] -> String -> IO TestResult
compareScalarFunctionsWith exe compiler targets src = case compiler src `bindResult` scalarFixture id of
    Error e -> pure (Just e)
    Ok (input, decoded) -> case prepareEncodedTexts (encodePrepared False decoded) of
        Error e -> pure (Just e)
        Ok functions -> foldr orElse Nothing <$> mapM (checkOne input functions) targets
  where
    checkOne input functions (name, required) = case lookup name functions of
        Nothing -> pure (Just ("Haskell did not encode function " ++ name))
        Just expected -> case filter (not . (`isInfixOf` expected)) required of
            [] -> do
                let argName = if ' ' `elem` name then quote name else name
                actual <- runWithInputFull exe ("execution-blocks " ++ argName ++ "\n" ++ input)
                pure (fmap ((name ++ ": ") ++) (testAssertEq actual (ExitSuccess, expected, "")))
            missing -> pure (Just (name ++ ": Haskell omitted expected markers " ++ show missing))

loopCountingParity :: IO TestResult
loopCountingParity = withProbe $ \exe -> compareScalarFunctions exe
    [ ("countUp", ["ExecutionEnd::Loop"])
    , ("countDown", ["ExecutionEnd::Loop"])
    , ("byteLoop", ["ExecutionEnd::Loop", "ExecutionStep::Assume"])
    ] $ unlines
    [ "fn countUp(n: Int) -> Int [{ affirm n >= 0; }] [{ affirm return = n; }] {"
    , "    i = 0;"
    , "    while i < n [{ affirm i >= 0; affirm i <= n; }] shrinks n - i {"
    , "        i = i + 1;"
    , "    };"
    , "    return i;"
    , "};"
    , "fn countDown(n: Int) -> Int [{ affirm n >= 0; }] [{ affirm return = 0; }] {"
    , "    i = n;"
    , "    while i > 0 [{ affirm i >= 0; }] shrinks i {"
    , "        i = i - 1;"
    , "    };"
    , "    return i;"
    , "};"
    , "fn byteLoop(n: Int) -> Int [{ affirm n >= 0; affirm n < 100; }] [{ affirm return >= 0; }] {"
    , "    i = 0;"
    , "    b = toByte(0);"
    , "    while i < n [{ affirm i >= 0; affirm i <= n; }] shrinks n - i {"
    , "        b = toByte(i);"
    , "        i = i + 1;"
    , "    };"
    , "    return toInt(b);"
    , "};"
    , "return countUp(3) + countDown(2) + byteLoop(4);"
    ]

loopCompoundVariantParity :: IO TestResult
loopCompoundVariantParity = withProbe $ \exe -> compareScalarFunctions exe
    [ ("genVariantDefine", ["ExecutionEnd::Loop", "ExecutionStep::ApplyFresh"])
    , ("compoundOrAnd", ["ExecutionEnd::Loop", "LoopTest"])
    ] $ unlines
    [ "fn genVariantDefine(n: Int) -> Int [{ affirm n >= 0; }] [{ affirm return >= 0; }] {"
    , "    i = 0;"
    , "    while i < n [{ define rem = n - i; affirm i >= 0; affirm rem >= 0; }] shrinks (n - i) + 1 {"
    , "        i = i + 1;"
    , "    };"
    , "    return i;"
    , "};"
    , "fn compoundOrAnd(n: Int, m: Int) -> Int [{ affirm n >= 3; affirm m >= 0; }] [{ affirm return >= 0; }] {"
    , "    i = 0;"
    , "    while i < 3 || i < n [{ affirm i >= 0; affirm i <= n; }] shrinks n - i {"
    , "        i = i + 1;"
    , "    };"
    , "    a = 0;"
    , "    b = 0;"
    , "    while a < n && b < m [{ affirm a >= 0; affirm b >= 0; affirm a <= n; affirm b <= m; }] shrinks n - a {"
    , "        a = a + 1;"
    , "        b = b + 1;"
    , "    };"
    , "    return a;"
    , "};"
    , "return genVariantDefine(3) + compoundOrAnd(5, 2);"
    ]

loopDivergeAndCallCondParity :: IO TestResult
loopDivergeAndCallCondParity = withProbe $ \exe -> do
    r1 <- compareScalarFunctions exe
        [ ("spin", ["ExecutionEnd::Loop"])
        , ("callCond", ["ExecutionEnd::Loop", "ExecutionStep::ApplyFresh"])
        , ("callBoolCond", ["ExecutionEnd::Loop", "ExecutionStep::ApplyFresh"])
        ] $ unlines
        [ "fn id(x: Int) -> Int [{ }] [{ affirm return = x; }] { return x; };"
        , "fn keepGoing(x: Int) -> Bool [{ }] [{ affirm (x > 0) = return; }] { return x > 0; };"
        , "fn spin(n: Int) -> Int [{ affirm n >= 0; }] [{ }] ~ {"
        , "    i = n;"
        , "    while true [{ affirm i >= 0; }] ~ {"
        , "        if i <= 0 { return i; };"
        , "        i = i - 1;"
        , "    };"
        , "    return i;"
        , "};"
        , "fn callCond(n: Int) -> Int [{ affirm n >= 0; }] [{ affirm return = 0; }] {"
        , "    i = n;"
        , "    while id(i) > 0 [{ affirm i >= 0; }] shrinks i {"
        , "        i = i - 1;"
        , "    };"
        , "    return i;"
        , "};"
        , "fn callBoolCond(n: Int) -> Int [{ affirm n >= 0; }] [{ affirm return >= 0; }] {"
        , "    i = n;"
        , "    while keepGoing(i) [{ affirm i >= 0; }] shrinks i {"
        , "        i = i - 1;"
        , "    };"
        , "    return i;"
        , "};"
        , "return callCond(2) + callBoolCond(2);"
        ]
    r2 <- compareScalarFunctionsWith exe (lowerSource False)
        [ ("guardedDiverge", ["ExecutionEnd::Loop", "ExecutionStep::Check"])
        ] $ unlines
        [ "fn guardedDiverge(n: Int) -> Int {"
        , "    while true [{ }] ~ {"
        , "        return n;"
        , "    };"
        , "    return n;"
        , "};"
        , "return 0;"
        ]
    pure (r1 `orElse` r2)

loopForallInvariantParity :: IO TestResult
loopForallInvariantParity = withProbe $ \exe -> compareScalarFunctions exe
    [ ("forallLoop", ["ExecutionEnd::Loop", "ExecutionStep::AssumeForall", "ExecutionStep::Scoped", "ExecutionStep::Literal"])
    ] $ unlines
    [ "fn forallLoop(n: Int) -> Int [{ affirm n >= 0; affirm n <= 3; }] [{ affirm return = n; }] {"
    , "    i = 0;"
    , "    while i < n [{ affirm i >= 0; affirm i <= n; affirm forall j in 0..i: get([0, 0, 0], j) = 0; affirm forall j in 0..i: j >= 0; }] shrinks n - i {"
    , "        i = i + 1;"
    , "    };"
    , "    return i;"
    , "};"
    , "return forallLoop(2);"
    ]

recursiveCallsReassignExportsParity :: IO TestResult
recursiveCallsReassignExportsParity = withProbe $ \exe -> do
    r1 <- compareScalarFunctionsWith exe validatedSource
        [ ("down", ["ExecutionStep::Check", "ExecutionStep::ApplyFresh"])
        , ("evenRec", ["ExecutionStep::Check", "ExecutionStep::ApplyFresh"])
        , ("oddRec", ["ExecutionStep::Check", "ExecutionStep::ApplyFresh"])
        , ("bumpParam", ["ExecutionStep::Assign", "ExecutionStep::Check"])
        , ("sizedStep", ["ExecutionStep::Assign", "ExecutionStep::Assume"])
        , ("useExported", ["ExecutionStep::ApplyFresh", "ExecutionStep::Assign", "ExecutionStep::Check"])
        ] $ unlines
        [ "fn down(n: Int) -> Int [{ affirm n >= 0; }] [{ affirm return = 0; }] shrinks n {"
        , "    if n = 0 { return 0; };"
        , "    return down(n - 1);"
        , "};"
        , "fn evenRec(n: Int) -> Bool [{ affirm n >= 0; }] [{ }] shrinks n {"
        , "    if n = 0 { return true; };"
        , "    return oddRec(n - 1);"
        , "};"
        , "fn oddRec(n: Int) -> Bool [{ affirm n >= 0; }] [{ }] shrinks n {"
        , "    if n = 0 { return false; };"
        , "    return evenRec(n - 1);"
        , "};"
        , "fn bumpParam(x: Int) -> Int [{ affirm x >= 0; }] [{ affirm return = x + 2; }] {"
        , "    x = x + 1;"
        , "    return x + 1;"
        , "};"
        , "fn sizedStep(xs: List<Int>) -> Int [{ define n = size(xs); affirm n > 0; }] [{ define out = return; affirm out = n; }] {"
        , "    return size(xs);"
        , "};"
        , "fn useExported(xs: List<Int>) -> Int [{ affirm size(xs) > 0; }] [{ affirm return > 0; }] {"
        , "    r = sizedStep(xs);"
        , "    affirm n > 0;"
        , "    affirm out = n;"
        , "    return r;"
        , "};"
        , "return down(2) + bumpParam(1) + useExported([1, 2]);"
        ]
    r2 <- compareScalarFunctionsWith exe (lowerSource False)
        [ ("callDiverge", ["ExecutionStep::Check", "ExecutionStep::ApplyFresh"])
        ] $ unlines
        [ "fn spin(n: Int) -> Int ~ { return n; };"
        , "fn callDiverge(n: Int) -> Int { return spin(n); };"
        , "return 0;"
        ]
    pure (r1 `orElse` r2)

indirectBuiltinWitnessParity :: IO TestResult
indirectBuiltinWitnessParity = withProbe $ \exe -> do
    r1 <- compareScalarFunctionsWith exe validatedSource
        [ ("callContractFn", ["ExecutionStep::RequireDefined", "ExecutionStep::Havoc", "ExecutionStep::Check", "ExecutionStep::Assume"])
        , ("function conversion inc #1", ["ExecutionStep::ApplyFresh", "ExecutionStep::Check"])
        ] $ unlines
        [ "fn inc(x: Int) -> Int [{ affirm x >= 0; }] [{ affirm return = x + 1; }] { return x + 1; };"
        , "fn callContractFn(x: Int) -> Int [{ affirm x >= 0; }] [{ affirm return > x; }] {"
        , "    let f: fn(a: Int) -> Int [{ affirm a >= 0; }] [{ affirm return > a; }] = inc;"
        , "    return f(x);"
        , "};"
        , "return callContractFn(3);"
        ]
    r2 <- compareScalarProgram exe "callBuiltins" id builtinCallsProg
    r3 <- compareScalarProgram exe "function conversion builtin::size#0 #1" id builtinCallsProg
    pure (r1 `orElse` r2 `orElse` r3)
  where
    l = M.Local
    bb = M.BlockId
    cp = M.Copy . l
    ci = M.Const . M.CInt
    cf = M.Const . M.CFn
    protocols = Map.fromList [("List", "List"), ("Box", "Box")]
    listInt = TNamed "List" [T.ArgType TInt]
    sizeContract = T.FnContract ["xs"] []
        [ T.FnClause [T.FnWord "app", T.FnWord "Eq", T.FnWord "2", T.FnWord "name", T.FnName "return", T.FnWord "app", T.FnWord "Size", T.FnWord "1", T.FnWord "name", T.FnName "xs"] ]
    sizeFnTy = TFnContract [TRef listInt] TInt sizeContract
    sizeStub = ("builtin::size#0", M.Function "builtin::size#0" [l 1] (Just TInt)
        (Map.fromList [(l 0, M.LocalDecl TInt Nothing), (l 1, M.LocalDecl listInt Nothing)])
        (Map.singleton (bb 0) (M.BasicBlock [M.Assign (l 0) (M.ListOp M.Length [cp 1])] M.Return))
        [] [] [l 1] [] [] M.emptySpec)
    dummyStub n = (n, M.Function n [] (Just TInt) (Map.singleton (l 0) (M.LocalDecl TInt Nothing))
        (Map.singleton (bb 0) (M.BasicBlock [M.Assign (l 0) (M.Use (ci 0))] M.Return)) [] [] [] [] [] M.emptySpec)
    builtinFn = M.Function "callBuiltins" [l 1] (Just TInt)
        (Map.fromList
            [ (l 0, M.LocalDecl TInt Nothing)
            , (l 1, M.LocalDecl listInt (Just "xs"))
            , (l 2, M.LocalDecl listInt Nothing)
            , (l 3, M.LocalDecl listInt Nothing)
            , (l 4, M.LocalDecl listInt Nothing)
            , (l 5, M.LocalDecl TInt Nothing)
            , (l 6, M.LocalDecl TInt Nothing)
            , (l 7, M.LocalDecl TInt Nothing)
            , (l 8, M.LocalDecl TInt Nothing)
            , (l 9, M.LocalDecl sizeFnTy (Just "h"))
            ])
        (Map.fromList
            [ (bb 0, M.BasicBlock [M.Assign (l 9) (M.Use (cf "builtin::size#0"))] (M.Call (cf "builtin::push#0") [cp 1, ci 10] (l 2) (bb 1)))
            , (bb 1, M.BasicBlock [] (M.Call (cf "builtin::set#0") [cp 2, ci 0, ci 20] (l 3) (bb 2)))
            , (bb 2, M.BasicBlock [] (M.Call (cf "builtin::get#0") [cp 3, ci 0] (l 5) (bb 3)))
            , (bb 3, M.BasicBlock [] (M.Call (cf "builtin::first#0") [cp 3] (l 6) (bb 4)))
            , (bb 4, M.BasicBlock [] (M.Call (cf "builtin::last#0") [cp 3] (l 7) (bb 5)))
            , (bb 5, M.BasicBlock [] (M.Call (cf "builtin::pop#0") [cp 3] (l 4) (bb 6)))
            , (bb 6, M.BasicBlock [] (M.Call (cf "builtin::size#0") [cp 4] (l 8) (bb 7)))
            , (bb 7, M.BasicBlock [] (M.Call (cp 9) [cp 4] (l 0) (bb 8)))
            , (bb 8, M.BasicBlock [] M.Return)
            ])
        [] [] [] [] [] M.emptySpec
    builtinFns = Map.fromList (sizeStub : ("callBuiltins", builtinFn) : map dummyStub ["builtin::push#0", "builtin::set#0", "builtin::get#0", "builtin::first#0", "builtin::last#0", "builtin::pop#0"])
    builtinMain = M.Function "main" [] (Just TInt) (Map.singleton (l 0) (M.LocalDecl TInt Nothing))
        (Map.singleton (bb 0) (M.BasicBlock
            [ M.Ghost Map.empty (M.GhostFunction "callBuiltins" "callBuiltins" False)
            , M.Assign (l 0) (M.Use (ci 0))
            ] M.Return))
        [] [] [] [] [] M.emptySpec
    builtinCallsProg = M.Program Map.empty builtinFns builtinMain Map.empty Map.empty Map.empty Map.empty Map.empty protocols Nothing

proofCallsAndLambdaInstParity :: IO TestResult
proofCallsAndLambdaInstParity = withProbe $ \exe -> compareScalarFunctionsWith exe validatedSource
    [ ("useProofCall", ["ExecutionStep::ApplyFresh", "ExecutionStep::Assume", "ExecutionStep::Check"])
    , ("useLambdaForall", ["ExecutionStep::ApplyFresh", "ExecutionStep::Assume", "ExecutionStep::Scoped", "ExecutionStep::Last"])
    ] $ unlines
    [ "fn dbl(x: Int) -> Int [{ affirm x >= 0; }] [{ affirm return = x + x; }] { return x + x; };"
    , "fn useProofCall(x: Int) -> Int [{ affirm x >= 0; }] [{ affirm return = dbl(x); }] {"
    , "    y = x + x;"
    , "    affirm dbl(x) = x + x;"
    , "    affirm y = dbl(x);"
    , "    return y;"
    , "};"
    , "fn useLambdaForall(a: List<Int>, b: List<Int>, k: Int) -> Int"
    , "    [{ affirm size(a) > 0; affirm size(b) = size(a); affirm k >= 0; affirm k < size(a); affirm forall i in 0..size(a): get(b, i) = get(a, i) + 1; }]"
    , "    [{ affirm return = get(a, k) + 1; }] {"
    , "    f0 = first(b);"
    , "    fl = last(b);"
    , "    v = get(b, k);"
    , "    define w = get(b, k);"
    , "    affirm w = get(a, k) + 1;"
    , "    affirm forall j in 0..size(a): get(b, j) = get(a, j) + 1;"
    , "    return v;"
    , "};"
    , "return useProofCall(3);"
    ]

referenceLocalBorrowParity :: IO TestResult
referenceLocalBorrowParity = withProbe $ \exe -> compareScalarFunctions exe
    [ ("localRefOps", ["ExecutionStep::Assign", "ExecutionStep::ApplyFresh", "ExecutionStep::Check"])
    , ("indexedBorrowWrite", ["ExecutionStep::Set", "ExecutionStep::Check"])
    ] $ unlines
    [ "struct Range { lo: Int, hi: Int } invariant [{ affirm lo <= hi; }];"
    , "fn localRefOps(n: Int) -> Int [{ affirm n >= 0; }] [{ affirm return >= 1; }] {"
    , "    x = n;"
    , "    s = &x;"
    , "    y = *s;"
    , "    r = &mut x;"
    , "    r2 = &mut *r;"
    , "    *r2 = y + 1;"
    , "    *r = *r + 1;"
    , "    p = Range { lo: 0, hi: 10 };"
    , "    q = &mut p;"
    , "    fl = &mut (*q).lo;"
    , "    *fl = 4;"
    , "    return x + p.lo;"
    , "};"
    , "fn indexedBorrowWrite() -> Int [{ }] [{ affirm return = 9; }] {"
    , "    xs = [1, 2, 3];"
    , "    r = &mut get(xs, 1);"
    , "    *r = 9;"
    , "    return get(xs, 1);"
    , "};"
    , "return localRefOps(2) + indexedBorrowWrite();"
    ]

referenceMutParamParity :: IO TestResult
referenceMutParamParity = withProbe $ \exe -> compareScalarFunctions exe
    [ ("bump", ["ExecutionStep::Assign", "ExecutionStep::Check"])
    , ("bumpCaller", ["ExecutionStep::Havoc", "ExecutionStep::ApplyFresh"])
    , ("bumpHeld", ["ExecutionStep::Assign"])
    , ("heldCaller", ["ExecutionStep::Havoc", "ExecutionStep::ApplyFresh"])
    ] $ unlines
    [ "struct Range { lo: Int, hi: Int } invariant [{ affirm lo <= hi; }];"
    , "struct Hold { r: &mut Int };"
    , "fn bump(n: &mut Int) -> Int writes(n) [{ affirm *n >= 0; }] [{ affirm *n = old(*n) + 1; affirm return = *n; }] {"
    , "    *n = *n + 1;"
    , "    return *n;"
    , "};"
    , "fn bumpCaller(k: Int) -> Int [{ affirm k >= 0; affirm k < 5; }] [{ affirm return = k + 2; }] {"
    , "    x = k;"
    , "    a = bump(&mut x);"
    , "    p = Range { lo: k, hi: 10 };"
    , "    b = bump(&mut p.lo);"
    , "    affirm x = k + 1;"
    , "    affirm p.lo = k + 1;"
    , "    return a + 1;"
    , "};"
    , "fn bumpHeld(h: Hold) -> Int [{ }] [{ affirm *h.r = 9; affirm return = 9; }] {"
    , "    *h.r = 9;"
    , "    return *h.r;"
    , "};"
    , "fn heldCaller() -> Int [{ }] [{ affirm return = 9; }] {"
    , "    x = 1;"
    , "    h = Hold { r: &mut x };"
    , "    y = bumpHeld(h);"
    , "    affirm x = 9;"
    , "    return x;"
    , "};"
    , "return bumpCaller(2) + heldCaller();"
    ]

referenceJoinedParity :: IO TestResult
referenceJoinedParity = withProbe $ \exe -> compareScalarFunctions exe
    [ ("joinedLocal", ["ExecutionStep::Havoc", "ExecutionStep::Assign"])
    , ("joinedInvariant", ["ExecutionStep::Check", "ExecutionStep::Havoc"])
    ] $ unlines
    [ "struct Pos { n: Int } invariant [{ affirm n >= 0; }];"
    , "fn joinedLocal(flag: Bool) -> Int [{ }] [{ }] {"
    , "    a = 1;"
    , "    b = 2;"
    , "    r = &mut a;"
    , "    if flag { r = &mut a; } else { r = &mut b; };"
    , "    *r = 5;"
    , "    return a + b;"
    , "};"
    , "fn joinedInvariant(flag: Bool) -> Int [{ }] [{ affirm return >= 0; }] {"
    , "    p = Pos { n: 1 };"
    , "    q = Pos { n: 2 };"
    , "    r = &mut p.n;"
    , "    if flag { r = &mut p.n; } else { r = &mut q.n; };"
    , "    *r = 5;"
    , "    return p.n + q.n;"
    , "};"
    , "return joinedLocal(true) + joinedInvariant(false);"
    ]

referenceFromAndLoopParity :: IO TestResult
referenceFromAndLoopParity = withProbe $ \exe -> compareScalarFunctions exe
    [ ("idMutRef", ["ExecutionStep::Assign"])
    , ("loRef", ["ExecutionStep::ApplyFresh"])
    , ("fromCaller", ["ExecutionStep::Assign", "ExecutionStep::ApplyFresh"])
    , ("loopRebound", ["ExecutionEnd::Loop", "ExecutionStep::Assign"])
    , ("loopHeldOnly", ["ExecutionEnd::Loop", "ExecutionStep::Havoc"])
    ] $ unlines
    [ "struct Pair { a: Int, b: Int };"
    , "struct Hold { r: &mut Int };"
    , "fn idMutRef(n: &mut Int) -> &mut Int from n [{ }] [{ }] { return n; };"
    , "fn loRef(p: &Pair) -> &Int from p [{ }] [{ affirm *return = p.a; }] { return &p.a; };"
    , "fn fromCaller() -> Int [{ }] [{ affirm return = 12; }] {"
    , "    x = 1;"
    , "    r = idMutRef(&mut x);"
    , "    *r = 7;"
    , "    p = Pair { a: 5, b: 2 };"
    , "    q = loRef(&p);"
    , "    return x + *q;"
    , "};"
    , "fn loopRebound() -> Int [{ }] [{ affirm return >= 0; }] {"
    , "    p = Pair { a: 0, b: 7 };"
    , "    q = &mut p;"
    , "    i = 0;"
    , "    while i < 3 [{ affirm i >= 0; affirm i <= 3; affirm p.a >= 0; affirm p.b = 7; }] shrinks 3 - i {"
    , "        (*q).a = (*q).a + 1;"
    , "        i = i + 1;"
    , "    };"
    , "    return p.a + p.b;"
    , "};"
    , "fn loopHeldOnly() -> Int [{ }] [{ affirm return = 7; }] {"
    , "    p = Pair { a: 0, b: 7 };"
    , "    h = Hold { r: &mut p.a };"
    , "    i = 0;"
    , "    while i < 3 [{ affirm i >= 0; affirm i <= 3; affirm p.b = 7; }] shrinks 3 - i {"
    , "        *h.r = i + 1;"
    , "        i = i + 1;"
    , "    };"
    , "    return p.b;"
    , "};"
    , "return fromCaller() + loopRebound() + loopHeldOnly();"
    ]

scalarBlockRefusalParity :: IO TestResult
scalarBlockRefusalParity = withProbe $ \exe -> case compileSource "return 0;" of
    Error e -> pure (Just e)
    Ok p -> check exe (withScalarMain p [(0, M.BasicBlock [setInt 0 1] M.Return), (10, M.BasicBlock [] M.Unreachable)]) >>= \first ->
        case first of
            Just _ -> pure first
            Nothing -> check exe (withScalarMain p [(0, M.BasicBlock [setInt 2 1, M.Assign (M.Local 1) (M.Use (M.Move (M.Local 2))), setInt 0 1] M.Return)])
  where
    check exe p = case scalarFixture id p of
        Error e -> pure (Just e)
        Ok (input, decoded) -> case encodePrepared False decoded of
            Left "an operation in main" -> do
                actual <- runWithInputFull exe ("execution-blocks main\n" ++ input)
                pure (testAssertEq actual (ExitSuccess, "1\n", "an operation in main\n"))
            Left e -> pure (Just ("Different Haskell refusal: " ++ e))
            Right _ -> pure (Just "Haskell did not refuse the scalar fixture")

setInt :: Int -> Integer -> M.Statement
setInt local value = M.Assign (M.Local local) (M.Use (M.Const (M.CInt value)))

withScalarMain :: M.Program -> [(Int, M.BasicBlock)] -> M.Program
withScalarMain p blocks = p { M.progFunctions = Map.empty, M.progMain = (M.progMain p)
    { M.fnLocals = Map.fromList [(M.Local i, M.LocalDecl TInt Nothing) | i <- [0..2]]
    , M.fnBlocks = Map.fromList [(M.BlockId i, body) | (i, body) <- blocks]
    , M.fnSpec = M.emptySpec
    } }

scalarFixture :: (String -> String) -> M.Program -> Result (String, M.Program) String
scalarFixture modifyWire p = programData p `bindResult` \raw ->
    let input = modifyWire raw
    in mapResult (\decoded -> (input, M.lowProgram decoded)) (readCheckedLowered input)

compareScalarProgram :: FilePath -> String -> (String -> String) -> M.Program -> IO TestResult
compareScalarProgram exe name modifyWire p = case scalarFixture modifyWire p of
    Error e -> pure (Just e)
    Ok (input, decoded) -> case prepareEncodedTexts (encodePrepared False decoded) of
        Error e -> pure (Just e)
        Ok functions -> case lookup name functions of
            Nothing -> pure (Just ("Haskell did not encode function " ++ name))
            Just expected -> do
                let argName = if ' ' `elem` name then quote name else name
                actual <- runWithInputFull exe ("execution-blocks " ++ argName ++ "\n" ++ input)
                pure (testAssertEq actual (ExitSuccess, expected, ""))

compareProofRule :: FilePath -> String -> String -> IO TestResult
compareProofRule exe rule = compareProofRuleWith exe rule []

compareProofRuleWith :: FilePath -> String -> [String] -> String -> IO TestResult
compareProofRuleWith exe rule required source = case compileSource source of
    Error e -> pure (Just e)
    Ok program -> compareProofRuleProgram exe rule required program

compareProofRuleProgram :: FilePath -> String -> [String] -> M.Program -> IO TestResult
compareProofRuleProgram exe rule required program =
    case (programData program, prepareEncodedTexts (encodePrepared False program)) of
        (Ok input, Ok encoded) -> case lookup ("rule " ++ rule) encoded of
            Just expected -> case filter (not . (`isInfixOf` expected)) required of
                [] -> do
                    actual <- runWithInputFull exe ("proof-rule " ++ rule ++ "\n" ++ input)
                    pure (testAssertEq actual (ExitSuccess, expected, ""))
                missing -> pure (Just ("Haskell omitted the expected proof steps: " ++ show missing))
            Nothing -> pure (Just ("Haskell did not encode rule " ++ rule))
        (Error e, _) -> pure (Just e)
        (_, Error e) -> pure (Just e)

prettyProofNotesParity :: IO TestResult
prettyProofNotesParity = withProbe $ \exe -> case prettyProofNotesFixture of
    Error e -> pure (Just e)
    Ok (input, expectedProofs, expectedNotes) -> do
        r1 <- runWithInputFull exe ("render-proofs\n" ++ input)
        r2 <- runWithInputFull exe ("notes-test\n" ++ input)
        pure $ testAssertEq r1 (ExitSuccess, expectedProofs, "")
            `orElse` testAssertEq r2 (ExitSuccess, expectedNotes, "")

prettyProofNotesFixture :: Result (String, String, String) String
prettyProofNotesFixture = scalarFixture id program `bindResult` \(input, decoded) ->
    prepareEncodedTexts (Right [("f", (unnotedBlocks, MInt 0, 0))]) `bindResult` \encoded ->
        case encoded of
            [(_, serialized)] ->
                let expectedProofs = unlines (renderProgramProofs decoded)
                    firstProofText = case firstEntryAssert decoded of
                        Just p -> renderVarProof p
                        Nothing -> "fallback"
                    expectedNotes = unlines
                        ( renderProgramTypesAndExprs decoded
                            ++ [ "note b0s0 FOUND first note"
                               , "note b0s1 FOUND renamed note"
                               , "note b0s2 NONE"
                               , "note b0s3 FOUND " ++ firstProofText
                               , "note b0s4 NONE"
                               , "note b0neg NONE"
                               , "note b1inv FOUND the invariant i <= n of the loop at block 1"
                               , "note b1meas FOUND that the measure of the loop at block 1 (its shrinks) is not negative and smaller after each iteration"
                               , "note b1fall FOUND post-check step"
                               , "note b1unnoted NONE"
                               , "note noblock NONE"
                               , "note nofn NONE"
                               , "stripped " ++ drop 6 serialized
                               , "nonData i 42 "
                               ]
                        )
                 in Ok (input, expectedProofs, expectedNotes)
            other -> Error ("unexpected serialized wire blocks: " ++ show other)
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

    -- Arithmetic precedence, associativity, unary minus, relations, logical connectives, and !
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

    -- Quantifiers, sequence ops, variants, casts, fields, ctors, calls, constants, sourceName/sourceVariable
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

    -- Word conversions, pointer/block/uninit builtins, bitwise/shift/system/IO/memory builtins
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

    -- Expressions covering proofExpression, Ascribed over proof, IfExpr, BlockExpr, Ascribed over non-proof, F with builtin/non-builtin head
    defineExprs =
        [ ("d_proof", eApp T.Plus [S.Var "a", eApp T.Times [S.Var "b", S.Var "c"]])
        , ("d_asc_proof", S.Ascribed (S.Var "$local 3 x") TInt)
        , ("d_if", S.IfExpr (S.Var "flag") (S.Val (S.VInt 1)) (S.Val (S.VInt 2)))
        , ("d_block", S.BlockExpr [] (S.Var "a"))
        , ("d_asc_if", S.Ascribed (S.IfExpr (S.Var "flag") (S.Val (S.VInt 1)) (S.Val (S.VInt 2))) (T.SyntaxList (TParam "T")))
        , ("d_f_bi", eApp T.Plus [S.IfExpr (S.Var "flag") (S.Val (S.VInt 1)) (S.Val (S.VInt 2)), S.Val (S.VInt 3)])
        , ("d_f_fn", S.F (S.Var "helper") [S.IfExpr (S.Var "flag") (S.Val (S.VInt 1)) (S.Val (S.VInt 2))])
        ]

    -- Local types covering every Type and Size constructor in Pretty.renderType / renderSize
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

    program = M.Program Map.empty (Map.singleton "helper" helperFn) mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing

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

formatProgramEncoding :: Either String [(String, (MirValue, MirValue, Integer))] -> Result String String
formatProgramEncoding encoded = case encoded of
    Left msg -> Ok ("ERR: " ++ msg ++ "\n")
    Right entries -> case prepareEncodedTexts (Right entries) of
        Error e -> Error e
        Ok texts -> Ok ("OK " ++ show (length texts) ++ "\n"
            ++ concat ["ENTRY " ++ quote n ++ " " ++ show (length t) ++ "\n" ++ t ++ "\n" | (n, t) <- texts])

compareProgramEncoding :: FilePath -> Bool -> M.Program -> IO TestResult
compareProgramEncoding exe physical prog = case scalarFixture id prog of
    Error e -> pure (Just e)
    Ok (input, decoded) -> case formatProgramEncoding (encodePrepared physical decoded) of
        Error e -> pure (Just e)
        Ok expected -> do
            let cmd = if physical then "encode-program-physical" else "encode-program"
            actual <- runWithInputFull exe (cmd ++ "\n" ++ input)
            pure (testAssertEq actual (ExitSuccess, expected, ""))

compareObligationNote :: FilePath -> Bool -> String -> M.Program -> String -> Int -> Int -> IO TestResult
compareObligationNote exe physical input decoded fnName blk stp = do
    let expected = case obligationNotePrepared physical decoded fnName blk stp of
            Just text -> "FOUND " ++ text ++ "\n"
            Nothing -> "NONE\n"
        cmd = if physical then "obligation-note-physical" else "obligation-note"
    actual <- runWithInputFull exe (cmd ++ " " ++ quote fnName ++ " " ++ show blk ++ " " ++ show stp ++ "\n" ++ input)
    pure (testAssertEq actual (ExitSuccess, expected, ""))

encodeProgramMultiParity :: IO TestResult
encodeProgramMultiParity = withProbe $ \exe -> do
    r1 <- case compileSource multiSrc of
        Error e -> pure (Just e)
        Ok prog -> case scalarFixture id prog of
            Error e -> pure (Just e)
            Ok (_, decoded) -> case encodePrepared False decoded of
                Left err -> pure (Just ("Haskell encodePrepared failed on multiSrc: " ++ err))
                Right entries ->
                    let names = map fst entries
                        required = ["addOne", "applyFn", "bump", "sumTo", "unwrapChoice", "function conversion addOne #1", "rule incGt", "main"]
                        missing = filter (`notElem` names) required
                    in if not (null missing)
                        then pure (Just ("multiSrc missing expected entries: " ++ show missing ++ " in " ++ show names))
                        else compareProgramEncoding exe False prog
    r2 <- case scalarFixture id physProg of
        Error e -> pure (Just e)
        Ok (_, decoded) -> case encodePrepared True decoded of
            Left err -> pure (Just ("Haskell encodePrepared True failed on physProg: " ++ err))
            Right entries ->
                let names = map fst entries
                in if names /= ["idGeneric", "main"]
                    then pure (Just ("physProg unexpected entries: " ++ show names))
                    else compareProgramEncoding exe True physProg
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
    physProg = M.Program Map.empty (Map.singleton "idGeneric" physFn) physMain Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing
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

encodeProgramRefusalParity :: IO TestResult
encodeProgramRefusalParity = withProbe $ \exe -> do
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
    mkProg fns mainFn = M.Program Map.empty (Map.fromList fns) mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing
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
        Map.empty Map.empty Map.empty Map.empty Map.empty (Map.fromList [("List", "List"), ("Box", "Box")]) Nothing
    cycleSrc = unlines
        [ "fn f(g: fn(Int) -> Int, x: Int) -> Int { return g(x); };"
        , "fn h(x: Int) -> Int { return f(h, x); };"
        , "return h(1);"
        ]
    cases =
        [ ("mainWithParams", False, Right mainWithParams, "a main function with parameters")
        , ("mainWithContract", False, Right mainWithContract, "a contract on the program itself")
        , ("dupName", False, Right dupNameProg, "two functions with one name")
        , ("builtinName", False, Right builtinNameProg, "a function named like a builtin")
        , ("missingDef", False, Right missingDefProg, "a function with no definition")
        , ("missingCallee", False, Right missingCalleeProg, "a definition of a function that is not there")
        , ("boxedDiverging", False, Right boxedDivProg, "a boxed closure cannot use a potentially diverging callable")
        , ("physLogical", True, Right physLogicalProg, "an operation in main")
        , ("indirectCycle", False, Left cycleSrc, "potential recursion through a function value in ")
        ]
    checkCase exe (label, physical, srcOrProg, expectedSub) = do
        let progRes = case srcOrProg of
                Right p -> Ok p
                Left src -> lowerSource False src
        case progRes of
            Error e -> pure (Just (label ++ ": compile failed: " ++ e))
            Ok prog -> case scalarFixture id prog of
                Error e -> pure (Just (label ++ ": fixture failed: " ++ e))
                Ok (_, decoded) -> case encodePrepared physical decoded of
                    Right _ -> pure (Just (label ++ ": Haskell unexpectedly succeeded"))
                    Left msg | not (expectedSub `isInfixOf` msg) ->
                        pure (Just (label ++ ": unexpected Haskell refusal: " ++ msg))
                    Left _ -> compareProgramEncoding exe physical prog

obligationNoteParity :: IO TestResult
obligationNoteParity = withProbe $ \exe -> case compileSource noteSrc of
    Error e -> pure (Just e)
    Ok prog -> case scalarFixture id prog of
        Error e -> pure (Just e)
        Ok (input, decoded) -> case encodePrepared False decoded of
            Left err -> pure (Just ("Haskell encodePrepared failed on noteSrc: " ++ err))
            Right entries ->
                let probes =
                        [ (fnName, bid, stp)
                        | (fnName, (MList blks, _, _)) <- entries
                        , MData _ bfields <- blks
                        , Just (MInt bidI) <- [lookup "id" bfields]
                        , let bid = fromIntegral bidI
                              stepCount = case lookup "steps" bfields of Just (MList ss) -> length ss; _ -> 0
                              checkCount = case lookup "end" bfields of
                                  Just (MData "ExecutionEnd::Loop" lfs) -> case lookup "checks" lfs of Just (MList cs) -> length cs; _ -> 0
                                  _ -> 0
                              limit = max stepCount checkCount
                        , stp <- [0 .. limit]
                        ]
                    notes = [(q, obligationNotePrepared False decoded fnName bid stp) | q@(fnName, bid, stp) <- probes]
                    foundTexts = [t | (_, Just t) <- notes]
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
                    extraNoneProbes = [("main", 999, 0), ("noSuchFn", 0, 0), ("main", 0, -1)]
                in if not (null missingSubs)
                    then pure (Just ("obligationNoteParity missing expected note kinds: " ++ show missingSubs ++ " in " ++ show foundTexts))
                    else do
                        let selected =
                                [ (fnName, bid, stp)
                                | ((fnName, bid, stp), Just _) <- notes
                                ] ++ take 4 [q | (q, Nothing) <- notes] ++ extraNoneProbes
                        results <- mapM (\(fnName, bid, stp) -> compareObligationNote exe False input decoded fnName bid stp) selected
                        pure (foldr orElse Nothing results)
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

emitterValidationPassParity :: IO TestResult
emitterValidationPassParity = do
    available <- clangAvailable
    if not available then pure Nothing else do
        selected <- emitterIdentity
        case selected of
            Error e -> pure (Just ("emitterIdentity: " ++ e))
            Ok producer -> do
                let emitter = emitterForIdentity producer
                r1 <- checkEncodeNonMono emitter False nonMonoSrc
                r2 <- checkEncodePhysical emitter
                r3 <- checkEncodeMono emitter False monoSrc
                r4 <- checkEncodeMono emitter True monoSrc
                r5 <- checkRefusalControlBytes emitter
                r6 <- checkNoteNonMono emitter
                r7 <- checkNoteMono emitter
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
        Ok prog -> case scalarFixture id prog of
            Error e -> pure (Just e)
            Ok (mirText, decoded) -> case prepareEncodedTexts (encodePrepared physical decoded) of
                Error e -> pure (Just e)
                Ok expected -> do
                    actual <- runValidationEncodePassWith emitter (validationEncodeRequest physical mirText)
                    pure (testAssertEq actual (Ok (Right expected)))
    checkEncodePhysical emitter = case scalarFixture id physProg of
        Error e -> pure (Just e)
        Ok (mirText, decoded) -> case prepareEncodedTexts (encodePrepared True decoded) of
            Error e -> pure (Just e)
            Ok expected -> do
                actual <- runValidationEncodePassWith emitter (validationEncodeRequest True mirText)
                pure (testAssertEq actual (Ok (Right expected)))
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
        physProg = M.Program Map.empty (Map.singleton "idGeneric" physFn) physMain Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing
    checkEncodeMono emitter physical src = case lowerSource False src of
        Error e -> pure (Just e)
        Ok raw -> case validationView physical raw of
            Left e -> pure (Just ("validationView failed: " ++ e))
            Right view -> case scalarFixture id view of
                Error e -> pure (Just e)
                Ok (mirText, decoded) ->
                    let prepared = retainValidationTemplates decoded (monomorphizeForValidation decoded)
                     in case prepareEncodedTexts (encodePrepared physical prepared) of
                            Error e -> pure (Just e)
                            Ok expected -> do
                                actual <- runValidationEncodePassWith emitter (validationMonoEncodeRequest physical mirText)
                                pure $ testAssertTrue ("count<2>" `elem` map fst expected)
                                    `orElse` testAssertEq actual (Ok (Right expected))
    checkRefusalControlBytes emitter = case scalarFixture id badProg of
        Error e -> pure (Just e)
        Ok (mirText, decoded) -> case encodePrepared False decoded of
            Right _ -> pure (Just "expected Haskell refusal on Move in badName fixture")
            Left expectedErr -> do
                actual <- runValidationEncodePassWith emitter (validationEncodeRequest False mirText)
                pure $ testAssertEq expectedErr ("an operation in " ++ badName)
                    `orElse` testAssertEq actual (Ok (Left expectedErr))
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
        badProg = M.Program Map.empty (Map.singleton badName badFn) badMain Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing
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
        Ok prog -> case scalarFixture id prog of
            Error e -> pure (Just e)
            Ok (mirText, decoded) -> case encodePrepared False decoded of
                Left e -> pure (Just e)
                Right entries ->
                    let found = [(q, t) | q@(fnName, bid, stp) <- probesOf entries, Just t <- [obligationNotePrepared False decoded fnName bid stp]]
                     in case found of
                            [] -> pure (Just "noteSrc produced no obligation notes")
                            ((fnName, bid, stp), expectedText) : _ -> do
                                hit <- runValidationNotePassWith emitter (validationNoteRequest False fnName bid stp mirText)
                                miss <- runValidationNotePassWith emitter (validationNoteRequest False "main" 999 0 mirText)
                                pure $ testAssertEq hit (Ok (Just expectedText))
                                    `orElse` testAssertEq miss (Ok Nothing)
    checkNoteMono emitter = case lowerSource False monoNoteSrc of
        Error e -> pure (Just e)
        Ok raw -> case validationView False raw of
            Left e -> pure (Just ("validationView failed: " ++ e))
            Right view -> case scalarFixture id view of
                Error e -> pure (Just e)
                Ok (mirText, decoded) ->
                    let prepared = retainValidationTemplates decoded (monomorphizeForValidation decoded)
                     in case encodePrepared False prepared of
                            Left e -> pure (Just e)
                            Right entries ->
                                let found =
                                        [ (q, t)
                                        | q@(fnName, bid, stp) <- probesOf entries
                                        , fnName == "countPos<2>"
                                        , Just t <- [obligationNotePrepared False prepared fnName bid stp]
                                        ]
                                 in case found of
                                        [] -> pure (Just "monoNoteSrc produced no obligation notes for countPos<2>")
                                        ((fnName, bid, stp), expectedText) : _ -> do
                                            hit <- runValidationNotePassWith emitter (validationMonoNoteRequest False fnName bid stp mirText)
                                            miss <- runValidationNotePassWith emitter (validationMonoNoteRequest False "countPos<2>" 999 0 mirText)
                                            pure $ testAssertEq hit (Ok (Just expectedText))
                                                `orElse` testAssertEq miss (Ok Nothing)
