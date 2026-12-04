module TestMirLists (testMirLists) where

import Control.Exception (bracket)
import Data.List (findIndex, isPrefixOf, nub, tails)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import System.Directory (getTemporaryDirectory, removeDirectoryRecursive)
import System.Exit (ExitCode (..))
import System.FilePath ((</>))
import System.Posix.Temp (mkdtemp)

import ElaboratorTool (bootstrapLoader)
import Freestanding (auditFreestandingBinary, buildFreestanding)
import LibPackage (compileLibPackageWith)
import Link (linkWithLibraries)
import Mir (BasicBlock (..), BlockId (..), Constant (..), Function (..), Local (..), Operand (..), Program (..), Rvalue (..), Statement (..), Terminator (..), lowProgram)
import MirData (readCheckedLowered)
import MirHousekeeping (Tool (..), emitFusedWith, eraseGhosts, listLibrary, prepareStorageInputWith, verifyProgram)
import MirLists (ListLoweringPlan (..), finishListLowering, lowerLists, planListLowering, rewriteLists)
import MirPass (programData)
import Modules (ModuleId, Snapshot (..), findPackageRootIO, resolverFromFiles)
import Native (runWithInputFull)
import PackageCompile (compileModulesUsing, lowerCompiledPackage)
import Pipeline (oneMarkerEach, prepareForNative)
import PreludeSource (toolPackageFiles)
import Seed (cachedSeed)
import TestHarness
import TestNative (lentPartPrograms, nativeExamples, ownRoleEntry, ownRolePrograms, referenceWritePrograms, validatedPrograms)
import TestPipeline (ExampleExpectation (..), exampleExpectations)
import Utils (Result (..), bindResult, mapResult)
import ValidatorNative (validationRefusals)

testMirLists :: Test
testMirLists = TestCase "testMirLists" $ do
    tmp <- getTemporaryDirectory
    bracket (mkdtemp (tmp </> "tersus-mir-lists-")) removeDirectoryRecursive $ \dir -> do
        let exe = dir </> "lower-lists"
        built <- buildProbe exe
        case built of
            Error e -> pure (Just e)
            Ok () -> do
                let refused = (ExitSuccess, "1\n", "lower-lists: expected one complete MIR3 program\n")
                bad <- runWithInputFull exe "pass lower-lists\ntersus-mir 3\n"
                boundary <- checkConstantFieldLabel exe refused
                if bad /= refused
                    then pure (Just ("unexpected malformed MIR3 reply: " ++ show bad))
                    else case boundary of
                        Just e -> pure (Just e)
                        Nothing -> do
                            units <- listLibrary
                            results <- mapM (runCase exe units) corpus
                            let ok = [raw | Right raw <- results]
                                failures = [e | Left e <- results]
                            putStrLn ("lower-lists parity: " ++ show (length ok) ++ "/" ++ show (length results)
                                ++ " exact canonical MIR3 before and after linking; " ++ show (length (filter id ok)) ++ " exact raw pre-link replies")
                            pure $ if null failures then Nothing else Just (unlines failures)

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
        , ("multiple literal operands, comparison and list output", "xs = push([1, 2], 3); if xs = [1, 2, 3] { return xs; }; return [0];")
        ]

buildProbe :: FilePath -> IO (Result () String)
buildProbe exe = do
    driver <- readFile "dev/mir-lists/driver.tersus"
    body <- mapM readFile loweringFiles
    let entry = "lib/mir/listlowerprobe/driver.tersus"
        files = (entry, driver) : zip loweringFiles body
        merged = files ++ toolPackageFiles
        snapshot = Snapshot (resolverFromFiles merged) entry False
        lowered = compileModulesUsing bootstrapLoader (compileLibPackageWith bootstrapLoader) snapshot `bindResult` lowerCompiledPackage
    case lowered `bindResult` \p -> mapResult (const p) (verifyProgram p) of
        Error e -> pure (Error ("lower-lists probe did not elaborate: " ++ e))
        Ok program -> do
            failures <- validationRefusals (oneMarkerEach program)
            case failures of
                Error e -> pure (Error e)
                Ok refused@(_ : _) -> pure (Error ("lower-lists source proof refusals: " ++ show (length refused) ++ "\n" ++ unlines refused))
                Ok [] -> do
                    putStrLn "lower-lists whole-source validation: zero refusals"
                    case eraseGhosts program `bindResult` prepareForNative of
                        Error e -> pure (Error e)
                        Ok native -> do
                            llvm <- emitFusedWith cachedSeed native
                            case llvm of
                                Error e -> pure (Error e)
                                Ok ir -> do
                                    built <- buildFreestanding False exe ir
                                    case built of
                                        Error e -> pure (Error e)
                                        Ok () -> auditFreestandingBinary exe
  where
    loweringFiles = ["lib/mir/lists/types.tersus", "lib/mir/lists/functions.tersus"]

runCase :: FilePath -> Result [StorageUnit] String -> (String, IO (Result Program String)) -> IO (Either String Bool)
runCase exe units (label, source) = do
    loaded <- source
    result <- case loaded `bindResult` eraseGhosts of
        Error e -> pure (Error ("prepare source: " ++ e))
        Ok erased -> do
            raw <- prepareStorageInputWith (toTool <$> cachedSeed) erased
            case raw of
                Error e -> pure (Error ("prepare post-erasure input: " ++ e))
                Ok preparsed -> checkLowering exe units preparsed
    case result of
        Error e -> putStrLn ("MISMATCH " ++ label ++ ": " ++ e) >> pure (Left (label ++ ": " ++ e))
        Ok raw -> putStrLn ("PARITY " ++ label) >> pure (Right raw)
  where
    toTool (Ok tool) = ToolNative tool
    toTool (Error e) = ToolFailed e

type StorageUnit = (ModuleId, Program)

checkLowering :: FilePath -> Result [StorageUnit] String -> Program -> IO (Result Bool String)
checkLowering exe units input = case programData input of
    Error e -> pure (Error e)
    Ok wire -> do
        (status, nativeWire, diagnostics) <- runWithInputFull exe ("pass lower-lists\n" ++ wire)
        pure $ if status /= ExitSuccess || not (null diagnostics)
            then Error ("native pass failed: " ++ show (status, diagnostics))
            else readCheckedLowered nativeWire `bindResult` \lowered ->
                let nativeProgram = (lowProgram lowered){progCaptureStorage = progCaptureStorage input}
                 in planListLowering units input `bindResult` \plan ->
                     case plan of
                         Nothing -> comparePrograms "unchanged" input nativeProgram `bindResult` \() -> Ok (wire == nativeWire)
                         Just (ListLoweringPlan selected replaced) ->
                             let nativeUnit = nativeProgram{progFunctions = Map.withoutKeys (progFunctions nativeProgram) replaced}
                                 expected = rewriteLists Set.empty input
                              in comparePrograms "pre-link" expected nativeProgram `bindResult` \() ->
                                    lowerLists units input `bindResult` \reference ->
                                    finishListLowering linkWithLibraries selected nativeUnit `bindResult` \actual ->
                                    comparePrograms "linked" reference actual `bindResult` \() ->
                                    mapResult (== nativeWire) (programData expected)

comparePrograms :: String -> Program -> Program -> Result () String
comparePrograms what expected actual = programData expected `bindResult` \wanted -> programData actual `bindResult` \found ->
    if wanted == found then Ok () else Error (what ++ " canonical MIR3 differs: " ++ firstDifference wanted found)

firstDifference :: String -> String -> String
firstDifference wanted found = case findIndex (uncurry (/=)) (zip expected actual) of
    Just at -> "line " ++ show (at + 1) ++ ": expected " ++ take 400 (expected !! at) ++ "; got " ++ take 400 (actual !! at)
    Nothing -> "expected " ++ show (length expected) ++ " lines; got " ++ show (length actual)
  where
    expected = lines wanted
    actual = lines found
