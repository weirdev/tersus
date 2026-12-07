module TestMirLists (testMirLists) where

import Control.Exception (bracket)
import Data.List (findIndex, isInfixOf, isPrefixOf, mapAccumL, nub, tails)
import qualified Data.Map.Strict as Map
import System.Directory (getTemporaryDirectory, removeDirectoryRecursive)
import System.Exit (ExitCode (..))
import System.FilePath ((</>))
import System.Posix.Temp (mkdtemp)

import Compile (lowerSource)
import Freestanding (buildFreestanding)
import Mir (BasicBlock (..), BlockId (..), Constant (..), Function (..), ListOp (..), Local (..), LocalDecl (..), Operand (..), Program (..), Rvalue (..), Statement (..), Terminator (..))
import MirData (readCheckedLowered, writeProgram)
import MirEval (MirValue (MInt), runProgram)
import MirHousekeeping (Tool (..), cachedEmitter, cachedSourceEmitter, emitFusedWith, eraseGhosts, listLibrary, prepareStorageInputWith)
import MirLists (lowerLists, lowerListsUsing)
import MirPass (movesRequest, programData)
import Modules (ModuleId, findPackageRootIO)
import Native (runWithInputFull)
import Seed (cachedSeed)
import TestHarness
import TestNative (lentPartPrograms, nativeExamples, ownRoleEntry, ownRolePrograms, referenceWritePrograms, validatedPrograms)
import TestPipeline (ExampleExpectation (..), exampleExpectations)
import Utils (Result (..), bindResult, mapResult)
import ValidatorNative (validationRefusals)

testMirLists :: Test
testMirLists = TestList "testMirLists"
    [ TestCase "mutable list MIR consumer boundary" testListMutation
    , TestCase "mutable list MIR updates an indexed place" testIndexedListMutation
    , TestCase "list storage lowering" testStorageLowering
    ]

testStorageLowering :: IO TestResult
testStorageLowering = do
    emitterRes <- cachedEmitter
    case emitterRes of
        Error e -> pure (Just ("cachedEmitter failed: " ++ e))
        Ok exe -> do
            let refused = (ExitSuccess, "1\n", "lower-lists: expected one complete MIR3 program\n")
            bad <- runWithInputFull exe "pass lower-lists\ntersus-mir 3\n"
            boundary <- checkConstantFieldLabel exe refused
            if bad /= refused
                then pure (Just ("unexpected malformed MIR3 reply: " ++ show bad))
                else case boundary of
                    Just e -> pure (Just e)
                    Nothing -> do
                        units <- listLibrary
                        results <- mapM (runCase units) corpus
                        let failures = [e | Just e <- results]
                        pure $ if null failures then Nothing else Just (unlines failures)

testIndexedListMutation :: IO TestResult
testIndexedListMutation = case lowerSource True fixture `bindResult` eraseGhosts `bindResult` mutate of
    Error e -> pure (Just e)
    Ok program -> do
        emitter <- cachedSourceEmitter
        case emitter of
            Error e -> pure (Just e)
            Ok exe -> testNativeMutation exe program
  where
    fixture = "rows = [[1, 2], [5]]; r = &mut get(rows, 0); *r = [10]; return get(get(rows, 0), 2) + get(get(rows, 1), 0);"
    mutate p = case [() | BasicBlock stmts _ <- Map.elems (fnBlocks (progMain p)), AssignRef _ [] (Use _) <- stmts] of
        [()] -> Ok (mapEntryStatements (map replace) p)
        _ -> Error "expected a placeholder write through the indexed borrow"
    replace (AssignRef root [] (Use _)) = AssignRef root [] (ListOp PushMut [Const (CInt 9)])
    replace stmt = stmt

testListMutation :: IO TestResult
testListMutation = case lowerSource True fixture `bindResult` \template -> mapResult ((,) template) (mutate template) of
    Error e -> pure (Just e)
    Ok (template, program) -> do
        emitter <- cachedSourceEmitter
        case emitter of
            Ok exe -> do
                accepted <- runWithInputFull exe ("pass verify\n" ++ writeProgram program)
                let wrongOp (AssignRef root path (ListOp PushMut [_])) = AssignRef root path (ListOp PushMut [Const (CBool True)])
                    wrongOp stmt = stmt
                (_, _, wrongType) <- runWithInputFull exe ("pass verify\n" ++ writeProgram (mapEntryStatements (map wrongOp) program))
                native <- case eraseGhosts template `bindResult` mutate of
                    Error e -> pure (Just e)
                    Ok input -> testNativeMutation exe input
                valid <- validationRefusals program
                invalid <- validationRefusals (mapEntryStatements (map badIndex) program)
                alias <- testAliasedMutation exe
                metadata <- testMutableMetadata exe
                pure $ testAssertEq accepted (ExitSuccess, "OK\n", "")
                    `orElseT` testAssertTrue ("is not Int" `isInfixOf` wrongType)
                    `orElseT` native
                    `orElseT` testAssertEq (runProgram program) (Ok (Just (MInt 14)))
                    `orElseT` testAssertEq valid (Ok [])
                    `orElseT` testAssertEq invalid (Ok ["Could not prove: index < size(list) (in main)"])
                    `orElseT` alias
                    `orElseT` metadata
            Error e -> pure (Just e)
  where
    fixture = unlines
        [ "struct Holder { values: List<Int>, guard: Int };"
        , "s = Holder { values: [1, 2], guard: 5 }; oldSize = size(s.values); r = &mut s.values;"
        , "*r = [10]; affirm size(*r) = oldSize + 1; affirm get(*r, 2) = 7;"
        , "*r = [20]; *r = [30];"
        , "affirm size(s.values) = 2; affirm get(s.values, 0) = 9; affirm s.guard = 5;"
        , "return get(s.values, 0) + s.guard;"
        ]
    orElseT Nothing b = b
    orElseT a _ = a
    c = Const . CInt
    mutate program = case [() | BasicBlock stmts _ <- Map.elems (fnBlocks (progMain program)), AssignRef _ [] (Use _) <- stmts] of
        [(), (), ()] -> Ok (mapEntryStatements (snd . mapAccumL replace operations) program)
        _ -> Error "expected three placeholder writes through a mutable reference"
    operations = [ListOp PushMut [c 7], ListOp SetMut [c 0, c 9], ListOp PopMut []]
    replace (op : rest) (AssignRef root [] (Use _)) = (rest, AssignRef root [] op)
    replace ops stmt = (ops, stmt)
    badIndex (AssignRef root path (ListOp SetMut [_, x])) = AssignRef root path (ListOp SetMut [c 16, x])
    badIndex stmt = stmt

testNativeMutation :: FilePath -> Program -> IO TestResult
testNativeMutation emitter program = do
    input <- prepareStorageInputWith (pure (ToolNative emitter)) program
    library <- listLibrary
    case input `bindResult` lowerListsUsing (pure (Ok emitter)) library of
        Error e -> pure (Just ("mutable List storage preparation: " ++ e))
        Ok lowered -> do
            ir <- emitFusedWith (pure (Ok emitter)) lowered
            case ir of
                Error e -> pure (Just ("mutable List native emission: " ++ e))
                Ok llvm -> do
                    tmp <- getTemporaryDirectory
                    bracket (mkdtemp (tmp </> "tersus-mutable-list-")) removeDirectoryRecursive $ \dir -> do
                        let binary = dir </> "list-ops"
                        built <- buildFreestanding True binary llvm
                        case built of
                            Error e -> pure (Just e)
                            Ok () -> testAssertEq <$> runWithInputFull binary "" <*> pure (ExitSuccess, "14\n", "")

testAliasedMutation :: FilePath -> IO TestResult
testAliasedMutation exe = case lowerSource True fixture `bindResult` input of
    Error e -> pure (Just e)
    Ok wire -> do
        (_, answer, why) <- runWithInputFull exe (movesRequest wire)
        pure (testAssertTrue (answer == "1\n" && "borrowed for this list mutation" `isInfixOf` why))
  where
    fixture = "struct Node<T> { value: T, children: List<Node<T>> }; node = Node<Int> { value: 1, children: [] }; r = &mut node.children; *r = []; return 0;"
    input p = case [l | (l, decl) <- Map.toList (fnLocals (progMain p)), localName decl == Just "node"] of
        [node] -> programData (mapEntryStatements (map (replace node)) p)
        _ -> Error "missing owning input for the mutable List move test"
    replace node (AssignRef root [] (Use _)) = AssignRef root [] (ListOp PushMut [Copy node])
    replace _ stmt = stmt

testMutableMetadata :: FilePath -> IO TestResult
testMutableMetadata exe = case lowerSource True fixture of
    Error e -> pure (Just e)
    Ok source -> case Map.lookup "mutate" (progFunctions source) of
        Nothing -> pure (Just "missing mutable parameter function")
        Just fn -> do
            let patched = fn{fnBlocks = Map.map (\b -> b{blockStatements = map replace (blockStatements b)}) (fnBlocks fn)}
                entry = progMain source
                withoutCaller = source{progMain = entry{fnBlocks = Map.singleton (BlockId 0) (BasicBlock [Assign (Local 0) (Use (Const (CInt 0)))] Return)}}
                withFunction f = withoutCaller{progFunctions = Map.insert "mutate" f (progFunctions withoutCaller)}
                verdict program = runWithInputFull exe ("pass verify\n" ++ writeProgram program)
            accepted <- verdict (withFunction patched)
            (_, _, unborrowed) <- verdict (withFunction patched{fnBorrowed = []})
            (_, _, notParam) <- verdict (withFunction patched{fnParams = []})
            let caller = source{progFunctions = Map.insert "mutate" patched (progFunctions source)}
            prepared <- prepareStorageInputWith (pure (ToolNative exe)) caller
            pure $ case testAssertEq accepted (ExitSuccess, "OK\n", "") of
                Just e -> Just e
                Nothing ->
                    let message = "mutable list operations need a mutable reference or a mutable borrowed parameter"
                     in case testAssertTrue (all (message `isInfixOf`) [unborrowed, notParam]) of
                            Just e -> Just e
                            Nothing -> case prepared of
                                Error e -> Just e
                                Ok p -> case Map.lookup "mutate" (progFunctions p) of
                                    Nothing -> Just "native preparation dropped the mutable parameter function"
                                    Just f -> testAssertTrue (any atomic (concatMap blockStatements (Map.elems (fnBlocks f))))
  where
    atomic (AssignRef _ [] (ListOp PushMut [_])) = True
    atomic _ = False
    fixture = "fn mutate(xs: &mut List<Int>) -> Int writes(xs) { *xs = [9]; return 0; }; xs = [1]; return mutate(&mut xs);"
    replace (AssignRef root [] (Use _)) = AssignRef root [] (ListOp PushMut [Const (CInt 2)])
    replace stmt = stmt

mapEntryStatements :: ([Statement] -> [Statement]) -> Program -> Program
mapEntryStatements f program = program{progMain = entry{fnBlocks = Map.map update (fnBlocks entry)}}
  where
    entry = progMain program
    update block = block{blockStatements = f (blockStatements block)}

checkConstantFieldLabel :: FilePath -> (ExitCode, String, String) -> IO TestResult
checkConstantFieldLabel exe refused = do
    fixture <- validatedOnce "struct Packet { payload: List<Int> }; return Packet { payload: [1, 2] };"
    let withConstant p =
            let entry = progMain p
                value = Const (CData "Packet" [("payload", CList [CInt 1, CInt 2])])
                blocks = Map.singleton (BlockId 0) (BasicBlock [Assign (Local 0) (Use value)] Return)
             in p{progMain = entry{fnBlocks = blocks}}
        label = "\"payload\" list 2 int 1 int 2"
    case fixture `bindResult` eraseGhosts `bindResult` (programData . withConstant) of
        Error e -> pure (Just ("constant-field fixture: " ++ e))
        Ok wire -> case findIndex (isPrefixOf label) (tails wire) of
            Nothing -> pure (Just "constant-field fixture is missing the quoted field label")
            Just at -> do
                let request = "pass lower-lists\n"
                    malformed = take at wire ++ "payload" ++ drop (at + length "\"payload\"") wire
                (code, accepted, err) <- runWithInputFull exe (request ++ wire)
                rejected <- runWithInputFull exe (request ++ malformed)
                pure $ case readCheckedLowered accepted of
                    Ok _ | code == ExitSuccess && null err -> testAssertEq rejected refused
                    _ -> Just ("quoted constant-field fixture refused: " ++ show (code, err))

corpus :: [(String, IO (Result Program String))]
corpus =
    [(label, validatedOnce source) | (label, source) <- nub (focused ++ validatedPrograms ++ referenceWritePrograms ++ lentPartPrograms)]
    ++ [(label, validatedFromFiles ownRoleEntry files) | (label, files) <- ownRolePrograms]
    ++ [(path, loadExample path) | path <- nub (nativeExamples ++ [p | (p, verdict) <- exampleExpectations, validExample verdict]
        ++ ["examples/modules/app/main.tersus", "lib/mir/mir_reader/mir_reader.tersus"])]
  where
    loadExample path = do
        root <- findPackageRootIO path
        case root of
            Nothing -> readFile path >>= validatedOnce
            Just _ -> validatedFromFile path
    validExample ExpectRejected{} = False
    validExample _ = True
    focused =
        [ ("constant Int array fast path", "xs = [9, 8, 7]; return first(xs) + last(xs);")
        , ("constant Bool array fast path", "xs = [true, false]; if first(xs) { return size(xs); }; return 0;")
        , ("constant Byte array fast path", "s = \"abc\"; return size(s.bytes);")
        , ("dynamic list literal uses reserved storage", "fn values(x: Int) -> List<Int> { return [x, x + 1, x + 2, x + 3, x + 4]; }; return size(values(4));")
        , ("multiple literal operands, comparison and list output", "xs = push([1, 2], 3); if xs = [1, 2, 3] { return xs; }; return [0];")
        ]

type StorageUnit = (ModuleId, Program)

runCase :: Result [StorageUnit] String -> (String, IO (Result Program String)) -> IO TestResult
runCase units (label, source) = do
    loaded <- source
    case loaded `bindResult` eraseGhosts of
        Error e -> pure (Just (label ++ ": prepare source: " ++ e))
        Ok erased -> do
            raw <- prepareStorageInputWith (toTool <$> cachedSeed) erased
            pure $ case raw `bindResult` lowerLists units of
                Error e -> Just (label ++ ": lowerLists failed: " ++ e)
                Ok lowered -> case programData lowered of
                    Error e -> Just (label ++ ": lowered program did not serialize: " ++ e)
                    Ok _ -> Nothing
  where
    toTool (Ok tool) = ToolNative tool
    toTool (Error e) = ToolFailed e
