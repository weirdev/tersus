{-# LANGUAGE PatternSynonyms #-}

module TestMirMoves (testMirMoves) where

import Control.Applicative ((<|>))
import Data.List (isInfixOf, isPrefixOf)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import System.Exit (ExitCode (..))

import ElaboratorTool (bootstrapLoader)
import LibPackage (libPackage)
import qualified Mir as M
import MirCopiesNameProfile (nameProfilePrefix)
import MirData (readCheckedLowered, writeCheckedLowered)
import MirHousekeeping (cachedEmitter, eraseGhosts)
import MirMoves (checkSpawns, finishLowered)
import qualified MirPass
import MirPass (programData)
import qualified Modules
import qualified Native
import PackageCompile (CompiledModule (..), CompiledPackage (..), compileModulesUsing)
import PackageData (defaultLoadOptions)
import TestHarness
import TestMirCopiesParity (compareProgram)
import TestStorage (pattern TList)
import Types (Type (..))
import Utils

elaborateSourceLowered :: String -> Result M.Lowered String
elaborateSourceLowered source =
    compileModulesUsing bootstrapLoader libPackage (Modules.sourceSnapshot defaultLoadOptions source)
        `bindResult` \compiled ->
            let entryId = compiledEntryModule compiled
             in case [compiledLowered m | m <- compiledModules compiled, compiledModuleId m == entryId] of
                    [res] -> res
                    _ -> Error "elaborateSourceLowered: entry module not found"

stripTrailingNewline :: String -> String
stripTrailingNewline s = case reverse s of
    '\n' : rest -> reverse rest
    _ -> s

runAll :: [IO TestResult] -> IO TestResult
runAll [] = pure Nothing
runAll (act : rest) = do
    r <- act
    case r of
        Just err -> pure (Just err)
        Nothing -> runAll rest

emitterPassesTest :: IO TestResult
emitterPassesTest = do
    emitterRes <- cachedEmitter
    case emitterRes of
        Error e -> pure (Just ("cachedEmitter failed: " ++ e))
        Ok emitter -> runAll
            [ checkMoveOk emitter "moves ok" "xs = push([1, 2], 3); return size(xs);"
            , checkMoveRefused emitter "moves refused (use after move)" "xs = [1, 2]; ys = xs; return size(xs);" "Move error:"
            , checkFinishLoweredAlias emitter
            , checkLowerLists emitter "lower-lists ok" "xs = push([1, 2], 3); b = Box::new(42); return size(xs) + Box::unbox(b);"
            , checkMalformed emitter
            ]
  where
    checkMoveOk emitter label source = case elaborateSourceLowered source of
        Error e -> pure (Just (label ++ ": elaborate failed: " ++ e))
        Ok lowered -> case writeCheckedLowered lowered of
            Error e -> pure (Just (label ++ ": wire error: " ++ e))
            Ok wire -> do
                let req = MirPass.movesRequest wire
                workerRes <- MirPass.runMovesPassWith (pure (Ok emitter)) req
                (code, singleOut, singleErr) <- Native.runWithInputFull emitter req
                pure $ case (finishLowered lowered, workerRes, code, singleErr) of
                    (Ok prodProg, Ok workerProg, ExitSuccess, "") ->
                        let prodClean = prodProg{M.progCaptureStorage = Map.empty}
                            workerClean = workerProg{M.progCaptureStorage = Map.empty}
                         in case compareProgram prodClean singleOut of
                                Just d -> Just (label ++ ": single-shot mismatch: " ++ d)
                                Nothing ->
                                    if workerClean == prodClean
                                        then Nothing
                                        else Just (label ++ ": worker Program mismatch")
                    (Error e, _, _, _) -> Just (label ++ ": finishLowered failed: " ++ e)
                    (_, Error e, _, _) -> Just (label ++ ": worker failed: " ++ e)
                    _ -> Just (label ++ ": single-shot failed: " ++ show (code, take 200 singleErr))
    checkMoveRefused emitter label source needle = case elaborateSourceLowered source of
        Error e -> pure (Just (label ++ ": elaborate failed: " ++ e))
        Ok lowered -> case writeCheckedLowered lowered of
            Error e -> pure (Just (label ++ ": wire error: " ++ e))
            Ok wire -> do
                let req = MirPass.movesRequest wire
                workerRes <- MirPass.runMovesPassWith (pure (Ok emitter)) req
                (code, singleOut, singleErr) <- Native.runWithInputFull emitter req
                pure $ case (finishLowered lowered, workerRes, code, singleOut) of
                    (Error prodErr, Error workerErr, ExitSuccess, "1\n")
                        | needle `isInfixOf` prodErr && workerErr == prodErr && stripTrailingNewline singleErr == prodErr -> Nothing
                        | otherwise -> Just (label ++ ": diagnostic mismatch\nPROD: " ++ prodErr ++ "\nWORKER: " ++ workerErr ++ "\nSINGLE: " ++ singleErr)
                    _ -> Just (label ++ ": expected refusal, got prod=" ++ show (mapResult (const ()) (finishLowered lowered))
                        ++ " worker=" ++ show (mapResult (const ()) workerRes)
                        ++ " single=" ++ show (code, singleOut, take 160 singleErr))
    checkFinishLoweredAlias emitter = case elaborateSourceLowered "return 1 + 2;" of
        Error e -> pure (Just ("finish-lowered alias elaborate failed: " ++ e))
        Ok lowered -> case (finishLowered lowered, writeCheckedLowered lowered) of
            (Ok expected, Ok wire) -> do
                let req = "pass finish-lowered\nprogram " ++ show (length (lines wire)) ++ "\n" ++ wire ++ nameProfilePrefix [wire]
                (code, out, err) <- Native.runWithInputFull emitter req
                pure $ case (code, err) of
                    (ExitSuccess, "") -> compareProgram expected{M.progCaptureStorage = Map.empty} out
                    _ -> Just ("finish-lowered alias failed: " ++ show (code, take 160 err))
            _ -> pure (Just "finish-lowered alias fixture failed")
    checkLowerLists emitter label source = case elaborateSourceLowered source `bindResult` finishLowered `bindResult` eraseGhosts of
        Error e -> pure (Just (label ++ ": prepare failed: " ++ e))
        Ok erased -> case programData erased of
            Error e -> pure (Just (label ++ ": wire error: " ++ e))
            Ok wire -> do
                let req = MirPass.lowerListsRequest wire
                workerRes <- MirPass.runLowerListsPassWith (pure (Ok emitter)) req
                (code, singleOut, singleErr) <- Native.runWithInputFull emitter req
                pure $ case (workerRes, code, singleErr) of
                    (Ok workerProg, ExitSuccess, "") ->
                        case readCheckedLowered singleOut of
                            Error e -> Just (label ++ ": unreadable single-shot MIR3: " ++ e)
                            Ok singleLowered ->
                                let singleClean = (M.lowProgram singleLowered){M.progCaptureStorage = Map.empty}
                                    workerClean = workerProg{M.progCaptureStorage = Map.empty}
                                 in if workerClean == singleClean
                                        then Nothing
                                        else Just (label ++ ": worker vs single-shot lower-lists mismatch")
                    (Error e, _, _) -> Just (label ++ ": worker error: " ++ e)
                    _ -> Just (label ++ ": single-shot failed: " ++ show (code, take 200 singleErr))
    checkMalformed emitter = do
        badMoves <- MirPass.runMovesPassWith (pure (Ok emitter)) "pass moves\nbad\n"
        badSpawns <- MirPass.runMovesPassWith (pure (Ok emitter)) "pass check-spawns\nprogram 0 bare\n"
        badLists <- MirPass.runLowerListsPassWith (pure (Ok emitter)) "pass lower-lists\ntersus-mir 3\n"
        pure $ case (badMoves, badSpawns, badLists) of
            (Error e1, Error e2, Error e3)
                | not (null e1) && not (null e2) && "lower-lists:" `isPrefixOf` e3 -> Nothing
            _ -> Just ("malformed pass requests were not refused cleanly: "
                ++ show (mapResult (const ()) badMoves, mapResult (const ()) badSpawns, mapResult (const ()) badLists))

checkSpawnsTest :: IO TestResult
checkSpawnsTest = do
    let spawn = "<std$thread$thread$Thread>::spawn"
        lib = Set.singleton spawn
        l = M.Local
        closureTy = TNamed "$closure$1" []
        closureDecl = M.StructDecl [("x", TRef TInt)]
        badCopy = M.Function (spawn ++ "[Int]") [l 1] (Just TInt)
            (Map.fromList [(l 0, M.LocalDecl TInt Nothing), (l 1, M.LocalDecl closureTy (Just "f"))])
            (Map.singleton (M.BlockId 0) (M.BasicBlock [] M.Return)) [] [] [] [] [] M.emptySpec
        okCopy = M.Function (spawn ++ "[Int]") [l 1] (Just TInt)
            (Map.fromList [(l 0, M.LocalDecl TInt Nothing), (l 1, M.LocalDecl TInt (Just "v"))])
            (Map.singleton (M.BlockId 0) (M.BasicBlock [] M.Return)) [] [] [] [] [] M.emptySpec
        mainFn = M.Function "main" [] (Just TInt) (Map.singleton (l 0) (M.LocalDecl TInt Nothing))
            (Map.singleton (M.BlockId 0) (M.BasicBlock [] M.Return)) [] [] [] [] [] M.emptySpec
        badProg = M.Program (Map.singleton "$closure$1" closureDecl) (Map.singleton (M.fnName badCopy) badCopy) mainFn
            Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing
        okProg = M.Program Map.empty (Map.singleton (M.fnName okCopy) okCopy) mainFn
            Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing
    pure $ foldr (<|>) Nothing
        [ case checkSpawns Set.empty badProg of
            Ok _ -> Nothing
            Error e -> Just ("checkSpawns without thread library should pass, got: " ++ e)
        , case checkSpawns lib okProg of
            Ok _ -> Nothing
            Error e -> Just ("checkSpawns on value-only spawn should pass, got: " ++ e)
        , case checkSpawns lib badProg of
            Error msg | "Thread::spawn is given a closure that borrows x" `isInfixOf` msg -> Nothing
            other -> Just ("expected spawn refusal naming borrowed capture x, got: " ++ show (mapResult (const ()) other))
        ]

largeIndexIdentityTest :: IO TestResult
largeIndexIdentityTest = pure $ foldr (<|>) Nothing
    [ expectOk "two distinct >Int64 literal indices do not overlap" (mkLowered directDistinctStmts)
    , expectRefused "same >Int64 literal index conflicts with exact index in diagnostic" (mkLowered directSameStmts) "100000000000000000000"
    , expectOk "two distinct >Int64 const-local indices do not overlap" (mkLowered constDistinctStmts)
    , expectOk "two distinct <Int64 negative literal indices do not overlap" (mkLowered negDistinctStmts)
    ]
  where
    expectOk label lowered = case finishLowered lowered of
        Ok _ -> Nothing
        Error e -> Just (label ++ ": expected Ok, got: " ++ e)
    expectRefused label lowered needle = case finishLowered lowered of
        Error e | needle `isInfixOf` e -> Nothing
        other -> Just (label ++ ": expected refusal containing " ++ show needle ++ ", got: " ++ show (mapResult (const ()) other))
    big1 = 100000000000000000000 :: Integer
    big2 = 100000000000000000001 :: Integer
    neg1 = -100000000000000000000 :: Integer
    neg2 = -100000000000000000001 :: Integer
    l = M.Local
    cp = M.Copy . l
    cint = M.Const . M.CInt
    directDistinctStmts =
        [ M.Assign (l 1) (M.MakeList [cint 1, cint 2])
        , M.Assign (l 2) (M.Borrow (l 1) [M.RefIndex (cint big1)] True)
        , M.Assign (l 3) (M.Borrow (l 1) [M.RefIndex (cint big2)] True)
        , M.AssignRef (l 2) [] (M.Use (cint 10))
        , M.AssignRef (l 3) [] (M.Use (cint 20))
        , M.Assign (l 0) (M.Use (cint 0))
        ]
    directSameStmts =
        [ M.Assign (l 1) (M.MakeList [cint 1, cint 2])
        , M.Assign (l 2) (M.Borrow (l 1) [M.RefIndex (cint big1)] True)
        , M.Assign (l 3) (M.Borrow (l 1) [M.RefIndex (cint big1)] True)
        , M.AssignRef (l 2) [] (M.Use (cint 10))
        , M.AssignRef (l 3) [] (M.Use (cint 20))
        , M.Assign (l 0) (M.Use (cint 0))
        ]
    constDistinctStmts =
        [ M.Assign (l 1) (M.MakeList [cint 1, cint 2])
        , M.Assign (l 4) (M.Use (cint big1))
        , M.Assign (l 5) (M.Use (cint big2))
        , M.Assign (l 2) (M.Borrow (l 1) [M.RefIndex (cp 4)] True)
        , M.Assign (l 3) (M.Borrow (l 1) [M.RefIndex (cp 5)] True)
        , M.AssignRef (l 2) [] (M.Use (cint 10))
        , M.AssignRef (l 3) [] (M.Use (cint 20))
        , M.Assign (l 0) (M.Use (cint 0))
        ]
    negDistinctStmts =
        [ M.Assign (l 1) (M.MakeList [cint 1, cint 2])
        , M.Assign (l 2) (M.Borrow (l 1) [M.RefIndex (cint neg1)] True)
        , M.Assign (l 3) (M.Borrow (l 1) [M.RefIndex (cint neg2)] True)
        , M.AssignRef (l 2) [] (M.Use (cint 10))
        , M.AssignRef (l 3) [] (M.Use (cint 20))
        , M.Assign (l 0) (M.Use (cint 0))
        ]
    mkLowered stmts =
        let locals = Map.fromList
                [ (l 0, M.LocalDecl TInt Nothing)
                , (l 1, M.LocalDecl (TList TInt) (Just "xs"))
                , (l 2, M.LocalDecl (TMutRef TInt) (Just "p"))
                , (l 3, M.LocalDecl (TMutRef TInt) (Just "q"))
                , (l 4, M.LocalDecl TInt (Just "i1"))
                , (l 5, M.LocalDecl TInt (Just "i2"))
                ]
            mainFn = M.Function "main" [] (Just TInt) locals (Map.singleton (M.BlockId 0) (M.BasicBlock stmts M.Return)) [] [] [] [] [] M.emptySpec
            prog = M.Program Map.empty Map.empty mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing
         in M.Lowered prog Set.empty Set.empty Set.empty Set.empty Set.empty Set.empty []

testMirMoves :: Test
testMirMoves = TestList "testMirMoves"
    [ TestCase "emitter pass moves, finish-lowered, and lower-lists (worker and single-shot)" emitterPassesTest
    , TestCase "checkSpawns accepted, refused, and threadless fast path" checkSpawnsTest
    , TestCase "exact >Int64 literal and const-local array index identity" largeIndexIdentityTest
    ]
