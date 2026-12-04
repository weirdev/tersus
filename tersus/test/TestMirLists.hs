module TestMirLists (testMirLists) where

import Data.List (findIndex, isPrefixOf, nub, tails)
import qualified Data.Map.Strict as Map
import System.Exit (ExitCode (..))

import Mir (BasicBlock (..), BlockId (..), Constant (..), Function (..), Local (..), Operand (..), Program (..), Rvalue (..), Statement (..), Terminator (..))
import MirData (readCheckedLowered)
import MirHousekeeping (Tool (..), cachedEmitter, eraseGhosts, listLibrary, prepareStorageInputWith)
import MirLists (lowerLists)
import MirPass (programData)
import Modules (ModuleId, findPackageRootIO)
import Native (runWithInputFull)
import Seed (cachedSeed)
import TestHarness
import TestNative (lentPartPrograms, nativeExamples, ownRoleEntry, ownRolePrograms, referenceWritePrograms, validatedPrograms)
import TestPipeline (ExampleExpectation (..), exampleExpectations)
import Utils (Result (..), bindResult)

testMirLists :: Test
testMirLists = TestCase "testMirLists" $ do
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
