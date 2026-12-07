module TestBootstrap (testBootstrap) where

import Control.Concurrent.MVar (newEmptyMVar, putMVar, takeMVar)
import Control.Exception (bracket, evaluate)
import Control.Monad (void)
import Data.Char (isHexDigit)
import Data.List (isInfixOf, isPrefixOf, sort)
import System.Directory (createDirectory, getModificationTime, getTemporaryDirectory, listDirectory, removeDirectoryRecursive, removeFile, doesDirectoryExist, doesFileExist)
import System.Environment (getEnvironment, getExecutablePath, lookupEnv)
import System.Exit (ExitCode (..))
import System.Process (CreateProcess (..), proc)
import Native (availableProcessors, cacheDirectory, readProcessOutput)
import System.IO (hClose)
import CacheLock (openTempFileCloexec)
import System.FilePath (takeFileName, (</>))
import System.Posix.Process (getProcessID)

import qualified TersusParser
import Seed (frontendSeedHash, frontendSeedSha256, frontendSeedUrl, runtimeSeedHash, runtimeSeedSha256, runtimeSeedUrl)
import Bootstrap
import Cli (Command (..), makesIr)
import qualified Data.Map.Strict as Map
import Mir (Program (..), progStorage)
import MirData (writeOwnedProgram)
import Types (Arg (..), OwnershipFacts (..), Storage (..), Type (..), instanceName)
import Pipeline (ownedSource, validatedSource)
import Hash (fingerprint)
import MirHousekeeping (Tool (..), emitterConstruction, emitterEntry, emitterIdentityAgainst, emitterOwnedProgram, ownedToolWith, ownershipTool, prepareColdToolInputs)
import PreludeSource (compilerSourceHash, libPackageFiles, mirPackageFiles, stdlibSource)
import TestHarness
import TestMirErase (checkSeedErasure)
import TestNative (clangAvailable)
import Utils

-- The compiler that compiles itself (step 31 of the roadmap and STEP31.md). The emitter in Tersus (lib/mir/emit/emit.tersus) is built from a seed, the IR of an emitter that is
-- a GitHub release asset pinned by bootstrap/emitter.sha256 (see Bootstrap):
-- - stage 0 is the seed built;
-- - stage 1 is the emitter as it is now, made from the IR that stage 0 writes for it.
-- The fixpoint is that stage 1 writes the same IR for the emitter as stage 0 does (so that the emitter built by stage 1 would be stage 1 again); stage 1 is the one
-- that compiles programs. That stage 1 writes the IR of every example and every program that native code is tested with is TestMirEmit's to check (it runs the
-- emitter stage 1 built, in every mode, on the same programs), and what that IR does when it is built and run is TestNative's. The cache that both stages are
-- kept in is tested too. The stages need clang, and the tests pass without it.
testBootstrap :: Test
testBootstrap =
    TestList
        "testBootstrap"
        [ TestCase "the hashes of what the emitter is made of" hashShape
        , TestCase "the seed pin and its release" seedPin
        , TestCase "the commands that make IR" commands
        , TestCase "overlapping bootstrap directories retain their own files and cleanup" directoryIsolation
        , TestCase "cold bootstrap reaches a fixpoint and preserves cache entries" coldBootstrap
        ]

hashShape :: IO TestResult
hashShape =
    pure $
        if all (\h -> length h == 16 && all isHexDigit h) [seedHash, compilerSnapshotHash, runtimeSeedHash] && seedHash /= compilerSnapshotHash
            && compilerSnapshotHash == fingerprint ([seedHash, frontendSeedHash, runtimeSeedHash] ++ concatMap (\(path, contents) -> [path, contents]) (mirPackageFiles ++ libPackageFiles) ++ [stdlibSource, compilerSourceHash])
            then Nothing
            else Just ("the hashes are " ++ show (seedHash, compilerSnapshotHash))

seedPin :: IO TestResult
seedPin =
    pure $
        if length seedSha256 == 64 && all isHexDigit seedSha256 && seedUrl == "https://github.com/weirdev/tersus/releases/download/bootstrap-" ++ take 12 seedSha256 ++ "/emitter.ll"
            && length frontendSeedSha256 == 64 && all isHexDigit frontendSeedSha256
            && frontendSeedUrl == "https://github.com/weirdev/tersus/releases/download/bootstrap-" ++ take 12 frontendSeedSha256 ++ "/frontend.ll"
            && length runtimeSeedSha256 == 64 && all isHexDigit runtimeSeedSha256
            && runtimeSeedUrl == "https://github.com/weirdev/tersus/releases/download/bootstrap-" ++ take 12 runtimeSeedSha256 ++ "/runtime.ll"
            then Nothing
            else Just ("the seed pin is " ++ show seedSha256 ++ " and its release is " ++ seedUrl)

commands :: IO TestResult
commands =
    pure $
        firstFailure
            [ testAssertEq (map makesIr [Llvm, Run, Build "a"]) [True, True, True]
            , testAssertEq (map makesIr [Check, Interpret, Mir, MirText, Owned]) [False, False, False, False, False]
            ]

firstFailure :: [TestResult] -> TestResult
firstFailure results = case [failure | Just failure <- results] of
    failure : _ -> Just failure
    [] -> Nothing

withDirectory :: String -> (FilePath -> IO a) -> IO a
withDirectory name = bracket make removeDirectoryRecursive
  where
    make = do
        tmp <- getTemporaryDirectory
        pid <- getProcessID
        (dir, handle) <- openTempFileCloexec tmp (name ++ "-" ++ show pid)
        hClose handle
        removeFile dir
        createDirectory dir
        pure dir

directoryIsolation :: IO TestResult
directoryIsolation = do
    (result, outer) <- withDirectory "tersus-bootstrap-directory-test" $ \outer -> do
        let marker = outer </> "outer"
        writeFile marker "kept"
        (inner, inside) <- withDirectory "tersus-bootstrap-directory-test" $ \inner -> do
            kept <- doesFileExist marker
            pure (inner, firstFailure [testAssertEq (inner /= outer) True, testAssertEq kept True])
        kept <- doesFileExist marker
        innerExists <- doesDirectoryExist inner
        pure (firstFailure [inside, testAssertEq kept True, testAssertEq innerExists False], outer)
    outerExists <- doesDirectoryExist outer
    pure (firstFailure [result, testAssertEq outerExists False])

coldBootstrap :: IO TestResult
coldBootstrap = do
    child <- lookupEnv "TERSUS_EMITTER_BOOTSTRAP_WORKER"
    case child of
        Just "1" -> bootstrap
        _ -> withDirectory "tersus-bootstrap-cold" $ \home -> do
            self <- getExecutablePath
            inherited <- getEnvironment
            procs <- availableProcessors
            let environment = [("TERSUS_EMITTER_BOOTSTRAP_WORKER", "1"), ("XDG_CACHE_HOME", home)] ++ [(key, value) | (key, value) <- inherited, key `notElem` ["TERSUS_EMITTER_BOOTSTRAP_WORKER", "XDG_CACHE_HOME"]]
                rts = ["-N" ++ show procs, "-qg", "-A128m", "-n4m"]
            (status, out, err) <- readProcessOutput (proc self (["testBootstrap", "--child", "+RTS"] ++ rts ++ ["-RTS"])){env = Just environment} ""
            pure $ case status of
                ExitSuccess -> Nothing
                _ -> Just ("fresh emitter bootstrap worker: " ++ out ++ err)

bootstrap :: IO TestResult
bootstrap = do
    available <- clangAvailable
    if not available
        then pure Nothing
        else do
            -- Run ordinarySelection first so prepareBootstrap compiles all three seeds in parallel
            -- instead of building the emitter seed serially before frontend-seed.
            selection <- ordinarySelection
            built0 <- cachedSeed
            case built0 of
                Error e -> pure (Just ("stage 0: " ++ e))
                Ok zero -> do
                    built1Slot <- newEmptyMVar
                    _ <- boundedConcurrently 2
                        [ cachedSourceEmitter >>= putMVar built1Slot
                        , void prepareColdToolInputs
                        ]
                    built1 <- takeMVar built1Slot
                    case built1 of
                        Error e -> pure (Just ("stage 1: " ++ e))
                        Ok one -> do
                            parserSlot <- newEmptyMVar
                            fixpointSlot <- newEmptyMVar
                            erasureSlot <- newEmptyMVar
                            _ <- boundedConcurrently 4
                                [ TersusParser.runParserTool False ["return 0;"] >>= putMVar parserSlot
                                , sameEmitter zero one >>= putMVar fixpointSlot
                                , checkSeedErasure zero one >>= putMVar erasureSlot
                                , void (evaluate (validatedSource "return 0;"))
                                ]
                            nativeParser <- takeMVar parserSlot
                            fixpoint <- takeMVar fixpointSlot
                            erasure <- takeMVar erasureSlot
                            kept <- cache zero one
                            pure $ case nativeParser of
                                Left err -> Just ("native parser bootstrap smoke: " ++ err)
                                Right _ -> case fixpoint of
                                    [] -> firstFailure [selection, kept, erasure]
                                    found -> Just (unlines (take 5 found))
  where
    -- Stage 0 and stage 1 each expand and own the emitter's source and write its IR: the same owned MIR, the same IR, and that IR
    -- is the pinned seed, so the emitter built by stage 1 would be stage 1 again
    -- (the pipeline's owned emitter is stage 1's: its ownership tool is the stage 1 executable, which is checked first)
    sameEmitter zero one = do
        fromZeroSlot <- newEmptyMVar
        owned1Slot <- newEmptyMVar
        _ <- boundedConcurrently 2
            [ ownedToolWith zero emitterEntry >>= putMVar fromZeroSlot
            , evaluate emitterOwnedProgram >>= putMVar owned1Slot
            ]
        fromZero <- takeMVar fromZeroSlot
        owned1Result <- takeMVar owned1Slot
        current <- cachedEmitter
        tool <- ownershipTool
        case (current, tool) of
            (Ok expected, ToolNative path) | path /= expected -> pure ["the pipeline's ownership tool is not the selected current emitter: " ++ path]
            (Ok _, ToolNative _) -> compareOwned fromZero owned1Result
            (Error e, _) -> pure ["the selected current emitter: " ++ e]
            (_, ToolFailed e) -> pure ["the pipeline's ownership tool: " ++ e]
            (_, ToolInterpreted _) -> pure ["the pipeline's ownership tool is interpreted, not native"]
      where
        compareOwned fromZero owned1Result = case (fromZero, owned1Result) of
            (Error e, _) -> pure ["stage 0 owning the emitter: " ++ e]
            (_, Error e) -> pure ["stage 1 owning the emitter: " ++ e]
            (Ok owned0, Ok owned1)
                | owned0 /= owned1 -> pure ["stage 0 and stage 1 own the emitter differently"]
                | otherwise -> do
                    [irZero, irOne] <- boundedConcurrently 2 [emitOwned zero owned0, emitOwned one owned1]
                    pinned <- case irOne of
                        Ok text -> isPinnedSeed text
                        Error _ -> pure True
                    pure ([ "the emitter: stage 1 " ++ describe irOne irZero | not (sameIr irOne irZero) ] ++ [ "the emitter's IR is not the seed pinned by bootstrap/emitter.sha256" | not pinned ]
                        ++ [ e | Ok text <- [irOne], Just e <- [byteListDrop owned1 text] ])
        sameIr (Ok a) (Ok b) = a == b
        sameIr _ _ = False
        describe (Ok text) (Ok expected) = "wrote " ++ show (length text) ++ " bytes for " ++ show (length expected) ++ firstDifference text expected
        describe (Error e) _ = "failed: " ++ take 300 e
        describe _ (Error e) = "stage 0 failed: " ++ take 300 e

-- What the ordinary build decides for itself, in the cold cache and before any
-- emitter is made from source: with the association this build would write for
-- the pin it uses the published emitter and prepares no source emitter input,
-- and with any other association it makes one from source. A build with no
-- configured profile knows no association at all, so it always makes one.
ordinarySelection :: IO TestResult
ordinarySelection = do
    construction <- emitterConstruction
    case construction of
        Error e -> pure (Just ("the construction of this build: " ++ e))
        Ok Nothing -> missesAnotherAssociation
        Ok (Just association) -> do
            selected <- emitterIdentityAgainst association
            directory <- cacheDirectory
            names <- case directory of
                Ok dir -> do
                    exists <- doesDirectoryExist dir
                    if exists then listDirectory dir else pure []
                Error _ -> pure []
            missed <- missesAnotherAssociation
            pure (firstFailure
                [ testAssertEq (mapResult (\(pinned, key, _) -> (pinned, key)) selected) (Ok (True, seedHash))
                , testAssertTrue (not (any (\name -> any (`isPrefixOf` name) ["content-key-", "emitter-"]) names))
                , missed
                ])
  where
    -- (after the selection above: this one is a miss, so it prepares the emitter's source itself)
    missesAnotherAssociation = do
        missedBy <- emitterIdentityAgainst (replicate 64 'b')
        pure (testAssertEq (mapResult (\(pinned, _, _) -> pinned) missedBy) (Ok False))

-- The drop of the emitter's byte lists calls their checked Drop: an emitter given its owned MIR without the facts writes an empty
-- one, and leaks every list it makes
byteListDrop :: Program -> String -> Maybe String
byteListDrop program ir = case progOwnership program >>= Map.lookup list >>= ownershipDrop of
    Nothing -> Just ("the owned emitter has no checked Drop of " ++ list)
    Just (_, f)
        | not (Map.member f (progFunctions program)) -> Just ("the owned emitter has no function " ++ f ++ ", the checked Drop of " ++ list)
        | otherwise -> case break (("define internal void @\"drop." ++ list ++ "\"(") `isPrefixOf`) (lines ir) of
            (_, []) -> Just ("the emitter's IR has no drop of " ++ list)
            (_, _ : body)
                | any (("call i64 @\"fn." ++ f ++ "\"") `isInfixOf`) (takeWhile (/= "}") body) -> Nothing
                | otherwise -> Just ("the emitter's drop of " ++ list ++ " does not call its checked Drop " ++ f)
  where
    list = instanceName (storageList (progStorage program)) [ArgType TByte]

-- The IR an emitter writes for owned MIR, given with its checked ownership facts as Bootstrap gives it
emitOwned :: FilePath -> Program -> IO (Result String String)
emitOwned emitter program = case writeOwnedProgram program of
    Error e -> pure (Error e)
    Ok text -> emitWith emitter text

isPinnedSeed :: String -> IO Bool
isPinnedSeed ir = do
    (status, out, _) <- readProcessOutput (proc "sha256sum" []) ir
    pure (status == ExitSuccess && takeWhile (/= ' ') out == seedSha256)
-- Where the first line that differs is
firstDifference :: String -> String -> String
firstDifference output text = case [(n, a, b) | (n, a, b) <- zip3 [1 :: Int ..] (lines output) (lines text), a /= b] of
    (n, a, b) : _ -> "; line " ++ show n ++ ": " ++ show a ++ " for " ++ show b
    [] -> ""

cache :: FilePath -> FilePath -> IO TestResult
cache zero one = do
    selected <- lookupEnv "XDG_CACHE_HOME"
    case selected of
        Nothing -> pure (Just "cold cache directory was not set")
        Just home -> do
            let directory = home </> "tersus"
                source = "x = 6 * 7; return x;"
            primed <- tersusLlvm source
            case primed of
                Error e -> pure (Just e)
                Ok initial -> do
                    parserIdentity <- TersusParser.parserKey
                    names <- sort <$> listDirectory directory
                    before <- mapM (getModificationTime . (directory </>)) names
                    reusedZero <- cachedSeed
                    reusedOne <- cachedSourceEmitter
                    ir <- tersusLlvm source
                    expected <- case ownedSource source of
                        Error e -> pure (Error e)
                        Ok owned -> emitOwned one owned
                    afterNames <- sort <$> listDirectory directory
                    after <- mapM (getModificationTime . (directory </>)) names
                    pure $ case (ir, expected) of
                        (Ok text, Ok fromStage1) -> firstFailure
                            [ if text == fromStage1 && text == initial then Nothing else Just "the IR is not what stage 1 writes"
                            , testAssertEq (reusedZero, reusedOne) (Ok zero, Ok one)
                            , testAssertEq (afterNames, after) (names, before)
                            , case parserIdentity of
                                Error e -> Just e
                                Ok key -> testAssertTrue (all (`elem` names)
                                    ["seed-" ++ seedHash, "frontend-seed-" ++ frontendSeedHash, takeFileName one, "tersus-parser-" ++ key])
                            ]
                        (Error e, _) -> Just e
                        (_, Error e) -> Just e
