{-# LANGUAGE ForeignFunctionInterface #-}
module TestTersus (main, allGroups) where

import Control.Concurrent (forkIO, newEmptyMVar, putMVar, takeMVar, threadDelay)
import Control.Concurrent.MVar (modifyMVar, modifyMVar_, newMVar)
import Control.Exception (SomeException, displayException, evaluate, finally, mask, try)
import Control.Monad (forM, forM_, unless, void, when)
import Data.List (foldl', isPrefixOf)
import GHC.Clock (getMonotonicTime)
import qualified ElaboratorTool
import qualified MirHousekeeping
import qualified MirPass
import Native (availableProcessors, readProcessOutput, withSpawnedProcess)
import Utils (Result (..))
import qualified ValidatorNative
import System.Environment (getArgs, getEnvironment, getExecutablePath, lookupEnv)
import System.Exit (ExitCode (..), die, exitFailure)
import System.IO (BufferMode (LineBuffering), hClose, hGetContents, hPutStr, hSetBuffering, stderr, stdout)
import System.Process (CreateProcess (..), StdStream (..), proc, waitForProcess)
import System.Posix.Process (ProcessTimes (..), getParentProcessID, getProcessID, getProcessTimes)
import System.Posix.Unistd (SysVar (..), getSysVar)
import Foreign.C.Types (CInt (..), CLong)
import Foreign.Marshal.Alloc (allocaBytes)
import Foreign.Ptr (Ptr)
import Foreign.Storable (peekByteOff)
import System.Info (os)

import TestHarness
import TestBasics
import TestValidation
import TestProofs
import TestControl
import TestErgonomics (testErgonomics)
import TestHeldReferences (testHeldReferences)
import TestData
import TestPipeline
import TestNative
import TestOwnership
import TestTraits
import TestClosures
import TestArrays
import TestBorrow
import TestCopies
import TestGenerics
import TestVariadic
import TestBox
import TestDeref
import TestPointers
import TestSequence
import TestStrings
import TestBytes
import TestConnectives
import TestMirData
import TestLink
import TestMirCopiesParity (testFncReview, testMirCopiesParity, testMirCopyKeys)
import TestMirCopiesFused (testMirCopiesFused)
import TestMirPacks (testMirPacks)
import TestMirOwnership
import TestMirMono
import TestMirMonoOwnership
import TestMirValidationMono
import TestMirMoves
import TestMirFusedPasses
import TestMirEncodeCore
import TestMirLists (testMirLists)
import TestMirEval
import TestMirReader
import TestMirVerify
import TestMirErase
import TestMirCopies
import TestMirEmit
import TestMirSupport
import TestBootstrap
import TestEmitterProvenance
import TestEq
import TestHashMap
import TestHashSet
import TestThreads
import TestBuiltinRegistry
import TestSharedCache
import TestScheduling
import TestAstData
import TestOwnershipCodec
import TestDifferential
import TestElaborate
import TestFrontendBootstrap
import TestDataCodec
import TestModules
import TestParity
import TestParser
import TestParserBootstrap
import TestParserUnicode
import TestLibModules
import TestStdGraph (testStdGraph)
import TestFreestanding (testFreestanding, testSeedInput)

main :: IO ()
main =
    ( do
        hSetBuffering stdout LineBuffering
        warmMode <- lookupEnv "TERSUS_TEST_WARM_TOOLS"
        if warmMode == Just "1"
            then do
                res <- ValidatorNative.warmNativeTools
                case res of
                    Ok () -> pure ()
                    Error e -> hPutStr stderr ("Warm tool preparation failed: " ++ e ++ "\n") >> exitFailure
            else runTestMain
    ) `finally` (ElaboratorTool.closeAllWorkers >> MirPass.closeAllWorkers)

runTestMain :: IO ()
runTestMain = do
    args <- getArgs
    case args of
        ["--frontend-check-authority"] -> frontendCheckAuthority >>= maybe (pure ()) die
        ["--frontend-check-worker", mode, home, seed] -> frontendCheckWorker mode home seed >>= maybe (pure ()) die
        _ -> runTests args

runTests :: [String] -> IO ()
runTests args = case parseArguments args >>= select of
        Left message -> do
            hPutStr stderr (message ++ "\n")
            hPutStr stderr "Usage: tersus-test [-j <n>] [--shard k/n] [group...]\n"
            exitFailure
        Right (arguments, names) -> do
            let selected = [g | g <- allGroups, groupName g `elem` names]
            forM_ (argumentShard arguments) $ \(index, count) -> do
                putStrLn ("[SHARD] " ++ show index ++ "/" ++ show count ++ " " ++ show (length names) ++ "/" ++ show (length allGroups) ++ " groups")
                putStrLn ("[GROUPS] " ++ unwords names)
            jobs <- case argumentJobs arguments of
                Just n -> pure n
                Nothing -> min (length names) <$> availableProcessors
            isolated <- lookupEnv "TERSUS_PARSER_BOOTSTRAP_ISOLATED"
            parent <- getParentProcessID
            processors <- availableProcessors
            let overlap = bootstrapOverlapAllowed (argumentChild arguments) jobs processors names (isolated == Just (show parent))
            (summary, reported) <-
                if useWorkerProcesses arguments jobs (length names)
                    then runInParallel jobs names
                    else runInProcess overlap selected
            when (argumentChild arguments) $ do
                -- Reap persistent workers before sampling getProcessTimes/RUSAGE_CHILDREN so their CPU and peak RSS are included.
                ElaboratorTool.closeAllWorkers
                MirPass.closeAllWorkers
                -- (what the group's process and the processes it waited for used, which the parent's [TIME] does not
                -- say on a runner shared with other groups; dev/ci_weights.py reads it)
                times <- getProcessTimes
                ticks <- getSysVar ClockTick
                let seconds = fromIntegral (sum (map fromEnum [userTime times, systemTime times, childUserTime times, childSystemTime times])) / fromIntegral ticks :: Double
                putStrLn ("[CPU] " ++ unwords names ++ " " ++ show (fromIntegral (round (seconds * 10) :: Int) / 10 :: Double) ++ "s")
                -- (the largest resident sets of the group's process and of the processes it waited for, which
                -- TestScheduling.estimatedPeakMiB has to cover; Linux reports them in KiB)
                when (os == "linux") $ do
                    own <- maxResidentKiB 0
                    children <- maxResidentKiB (-1)
                    putStrLn ("[PEAK] " ++ unwords names ++ " " ++ show (own `div` 1024) ++ "MiB " ++ show (children `div` 1024) ++ "MiB")
            unless (argumentChild arguments) $ do
                putStrLn $
                    "Summary: "
                        ++ show (summaryPassed summary)
                        ++ " passed, "
                        ++ show (summaryFailed summary)
                        ++ " failed"
            when (summaryFailed summary > 0 || not reported) exitFailure
  where
    select arguments = (,) arguments <$> selectGroupNames arguments (map groupName allGroups)

allGroups :: [Test]
allGroups = concatMap registered originalGroups
  where
    registered original
        | groupName original == "testHostValidation" = hostValidationGroups
        | groupName original == "testParity" = parityGroups
        | groupName original == "testNativeStorageModules" = nativeStorageModuleGroups
        | otherwise = case lookup (groupName original) [(groupName tree, split) | (tree, split) <- batchedGroups] of
            Just split -> split
            Nothing -> [original]

batchedGroups :: [(Test, [Test])]
batchedGroups = [(original, splitTestGroups 4 original) | original <- [testNative, testMirEmit, testMirVerify, testMirSelfHosted, testAstData, testParser, testAstReader, testSharedCache, testMirLowered, testModules, testDifferential]]

originalGroups :: [Test]
originalGroups =
    [ testParse
    , testParseEval
    , testValidateWithExpectedMatch
    , testValidateWithExpectedMismatch
    , testValidationFail
    , testValidationCache
    , testHaskellParity
    , testUserRewriteValidation
    , testParseVal
    , testParseValFail
    , testCrashRegression
    , testExamples
    , testHostValidation
    , testElaborateMutant
    , testFrontendBootstrap
    , testCli
    , testMir
    , testMirSelfHosted
    , testIntRange
    , testPipeline
    , testControlFlow
    , testErgonomics
    , testHeldReferences
    , testLists
    , testForallSyntax
    , testForallInstantiation
    , testForallProof
    , testGoalSlices
    , testForallLoops
    , testPrettyProofs
    , testMulDivNegative
    , testCrlf
    , testEnumCast
    , testListProofs
    , testEqualityByParts
    , testEnums
    , testStructs
    , testGenericLists
    , testTypeCheck
    , testRecursion
    , testSolverCache
    , testTermination
    , testRefinedArithmetic
    , testLinearArithmetic
    , testIfJoin
    , testModulo
    , testCallsAndReturnJoin
    , testForLoops
    , testInferredInvariants
    , testCfgValidation
    , testPrecedence
    , testFirstLast
    , testFunctionCalls
    , testCallsUseContracts
    , testNative
    , testNativeErgonomics    , testOwnership
    , testTraits
    , testClosures
    , testArrays
    , testBox
    , testDeref
    , testPointers
    , testBorrow
    , testCopies
    , testGenerics
    , testVariadic
    , testSequence
    , testStrings
    , testBytes
    , testConnectives
    , testMirData
    , testLink
    , testLinkNative
    , testMirPacks
    , testMirLowered
    , testMirOwnership
    , testMirMono
    , testMirMonoOwnership
    , testMirValidationMono
    , testMirMoves
    , testMirFusedPasses
    , testMirEncodeCore
    , testOwnershipMetadata
    , testOwnershipInterpreted
    , testMirEvalLists
    , testMirReader
    , testMirVerify
    , testMirErase
    , testStorageErasureRetry
    , testMirCopies
    , testMirCopiesParity
    , testFncReview
    , testMirCopiesFused
    , testMirCopyKeys
    , testMirVerifyPrograms
    , testMirEmit
    , testMirEmitPrograms
    , testMirLists
    , testBootstrap
    , testEmitterProvenance
    , testEq
    , testHashMap
    , testHashSet
    , testThreads
    , testModules
    , testPhase1Packages
    , testPhase2Packages
    , testBuiltinRegistry
    , testSharedCache
    , testPhase1Cache
    , testVerdictLocks
    , testSharedCacheProbe
    , testScheduling (map groupName allGroups) batchedGroups
    , testAstData
    , testOwnershipCodec
    , testDataCodec
    , testParser
    , testParserBootstrap
    , testParserBootstrapRepair
    , testParserUnicode
    , testAstReader
    , testDifferential
    , testParity
    , testLibModules
    , testStdGraph
    , testFreestanding
    , testSeedInput
    , testMirEmitRecords
    , testNativeStorageModules
    , testMirSupport
    ]

runInProcess :: Bool -> [Test] -> IO (TestSummary, Bool)
runInProcess overlap selected = do
    summary <- foldr combineSummaries (testSummary 0 0) <$> mapM runGroup selected
    pure (summary, True)
  where
    runGroup group
        | groupName group `elem` ["testParserBootstrap", "testParserBootstrapRepair"] = withParserBootstrapFixture (groupName group) overlap (runTest [] group)
        | otherwise = runTest [] group

-- Each group runs in a process of its own, so that a group's temporary files, locale and environment are its own, and
-- several groups make progress at once. A child is given one group, so it runs in its process and prints no summary;
-- its [PASS]/[FAIL]/[CRASH] lines are the counts here, and its exit status says whether it failed.
-- The groups with the most memory-weighted work start first: a group is a process and the run is over when the last
-- of them ends, so the ones that take minutes are started first and the seconds-long ones fill in around them, instead of
-- the longest only starting once everything before it in the list has had a process. The results are still taken
-- in the order of the list of groups, so the output is unchanged.
runInParallel :: Int -> [String] -> IO (TestSummary, Bool)
runInParallel jobs names = do
    self <- getExecutablePath
    statistics <- lookupEnv "TERSUS_TEST_RTS_STATS"
    liveDiagnostics <- lookupEnv "TERSUS_TEST_LIVE_DIAGNOSTICS"
    inherited <- getEnvironment
    processors <- availableProcessors
    parent <- getProcessID
    let isolated = if bootstrapOverlapAllowed False jobs processors names False then show parent else ""
        environment = ("TERSUS_PARSER_BOOTSTRAP_ISOLATED", isolated) : [(key, value) | (key, value) <- inherited, key /= "TERSUS_PARSER_BOOTSTRAP_ISOLATED"]
        share = childCapabilities jobs processors (length names)
        -- Larger nursery on dedicated multi-capability runners avoids 100k+ Gen 0 stop-the-world pauses.
        nurseryOptions = if share >= 2 then ["-A128m", "-n4m"] else ["-A32m"]
        -- (sequential GC: the parallel collector's threads only spin beside the other groups' processes)
        rtsOptions = ["-N" ++ show share, "-qg"] ++ nurseryOptions ++ ["-s" | statistics == Just "1"]
    putStrLn ("Running " ++ show (length names) ++ " test groups in " ++ show jobs ++ " processes")
    -- Warm seeds, emitter, checked validator, and parser in one short-lived child process before spawning
    -- multi-group workers so parallel cold preparations overlap across cores and free their heap first.
    when (jobs > 1 && length names >= 4 && not (any (`elem` ["testBootstrap", "testParserBootstrap", "testFrontendBootstrap"]) names)) $ do
        let warmEnv = ("TERSUS_TEST_WARM_TOOLS", "1") : [(key, value) | (key, value) <- environment, key /= "TERSUS_TEST_WARM_TOOLS"]
            warmCmd = (proc self ["+RTS", "-N" ++ show (max 1 processors), "-qg", "-A128m", "-n4m", "-RTS"]){env = Just warmEnv}
        void (try (readProcessOutput warmCmd "") :: IO (Either SomeException (ExitCode, String, String)))
    slots <- forM names $ \name -> do
        done <- newEmptyMVar
        pure (name, done)
    queue <- newMVar (launchOrder fst slots, 0 :: Int)
    let release name = modifyMVar_ queue (\(remaining, used) -> pure (remaining, used - estimatedPeakMiB name))
        worker = mask $ \restore -> do
            next <- modifyMVar queue $ \(remaining, used) -> case admitGroup memoryBudgetMiB (estimatedPeakMiB . fst) used remaining of
                Nothing -> pure ((remaining, used), if null remaining then Nothing else Just Nothing)
                Just (slot@(name, _), rest) -> pure ((rest, used + estimatedPeakMiB name), Just (Just slot))
            case next of
                Nothing -> pure ()
                Just Nothing -> threadDelay 200000 >> restore worker
                Just (Just (name, done)) -> do
                    result <- try $ restore $ do
                        started <- getMonotonicTime
                        putStrLn ("[START] " ++ name)
                        -- Compacting collector for groups that hold the full elaborator heap (testHostValidation:* and
                        -- testDifferential, which otherwise peak above 14 GiB under copying GC on cold 16 GiB CI runners).
                        let host = "testHostValidation:" `isPrefixOf` name
                            compact = host || "testDifferential" `isPrefixOf` name || "testMirLowered:" `isPrefixOf` name
                                || name == "testMirMoves" || name == "testSharedCache:2/4"
                                || name == "testModules:1/4" || name == "testModules:3/4"
                                || name == "testNativeStorageModules:emitter" || name == "testMirEmit:1/4" || name == "testMirEmit:2/4"
                                || name == "testMirMono" || name == "testMirSupport" || name == "testOwnershipInterpreted"
                                || name == "testParserBootstrap" || name == "testParserBootstrapRepair"
                            arguments = [name, "--child", "+RTS"] ++ rtsOptions ++ ["-c" | compact] ++ ["-F1.3" | host || name == "testModules:3/4"] ++ ["-RTS"]
                            command = (proc self arguments){env = Just environment}
                        outcome <- try (if host || liveDiagnostics == Just "1" then readWorkerOutput command else readProcessOutput command "")
                        finished <- getMonotonicTime
                        putStrLn ("[DONE] " ++ name ++ " " ++ elapsedText (finished - started))
                        pure (name, finished - started, outcome)
                    release name
                    putMVar done $ case result of
                        Left e -> (name, 0, Left (e :: SomeException))
                        Right outcome -> outcome
                    restore worker
    forM_ [1 .. min jobs (length names)] $ \_ -> forkIO worker
    -- (the results are taken in the order of the list, so the output has the order it has without the processes)
    outcomes <- forM slots $ \(_, done) -> takeMVar done >>= printOutcome
    pure (foldr combineSummaries (testSummary 0 0) (map fst outcomes), all snd outcomes)

-- A timed-out worker's stdout never reaches summary accounting; keep its diagnostic stream live.
readWorkerOutput :: CreateProcess -> IO (ExitCode, String, String)
readWorkerOutput command =
    withSpawnedProcess command{std_in = CreatePipe, std_out = CreatePipe, std_err = Inherit} $ \spawned ->
        case spawned of
            (Just input, Just output, Nothing, process) -> do
                hClose input
                text <- hGetContents output
                _ <- evaluate (length text)
                code <- waitForProcess process
                pure (code, text, "")
            _ -> ioError (userError "the host worker did not give its pipes")

printOutcome :: (String, Double, Either SomeException (ExitCode, String, String)) -> IO (TestSummary, Bool)
printOutcome (name, seconds, outcome) = do
    let (exitCode, out, err) = case outcome of
            Right (status, stdoutText, stderrText) -> (status, stdoutText, stderrText)
            Left e -> (ExitFailure 1, "", displayException e)
    putStr out
    hPutStr stderr err
    putStrLn ("[TIME] " ++ name ++ " " ++ elapsedText seconds)
    let summary = countResults out
        missing = exitCode /= ExitSuccess && summaryFailed summary == 0
    when missing $
        putStrLn ("[CRASH] " ++ name ++ " (" ++ show exitCode ++ "; the process of the group failed before it reported a result)")
    pure
        ( if missing
            then testSummary (summaryPassed summary) (summaryFailed summary + 1)
            else summary
        , exitCode == ExitSuccess
        )

elapsedText :: Double -> String
elapsedText seconds =
    let tenths = round (seconds * 10) :: Int
     in show (tenths `div` 10) ++ "." ++ show (tenths `mod` 10) ++ "s"

-- The [PASS]/[FAIL]/[CRASH] lines of a group, which is what the summary of the whole run adds up
countResults :: String -> TestSummary
countResults = foldl' count (testSummary 0 0) . lines
  where
    count summary line
        | "[PASS]" `isPrefixOf` line = testSummary (summaryPassed summary + 1) (summaryFailed summary)
        | "[FAIL]" `isPrefixOf` line || "[CRASH]" `isPrefixOf` line = testSummary (summaryPassed summary) (summaryFailed summary + 1)
        | otherwise = summary

foreign import ccall unsafe "getrusage" c_getrusage :: CInt -> Ptr () -> IO CInt

-- ru_maxrss of getrusage(who): it follows the two struct timevals, 16 bytes each on 64-bit Linux
maxResidentKiB :: CInt -> IO Integer
maxResidentKiB who = allocaBytes 256 $ \usage -> do
    status <- c_getrusage who usage
    if status /= 0 then pure 0 else toInteger <$> (peekByteOff usage 32 :: IO CLong)
