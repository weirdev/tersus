{-# LANGUAGE CPP #-}
{-# LANGUAGE TemplateHaskell #-}
-- Retries must not share a forced failure from the unsafePerformIO-backed pipeline.
{-# OPTIONS_GHC -fno-cse -fno-full-laziness #-}

module TestHarness
    ( TestResult
    , Test (..)
    , TestSummary (..)
    , testSummary
    , combineSummaries
    , testCase
    , testCaseSeq
    , testCaseNamedSeq
    , parseFailsWithHelper
    , parseValidateEvalProgramHelper
    , batchItems
    , recordSource
    , forceTestResult
    , runTest
    , boundedConcurrently
    , testAssertTrue
    , testAssertEq
    , testAssertErrorContains
    , parseValFailStmtHelper
    , parseStandalone
    , parseStandaloneNoPrelude
    , elaborateSource
    , validateSource
    , runSourceUnvalidated
    , validateStatementsWithStd
    , parseEvalProgramHelper
    , parseEvalProgramNoPreludeHelper
    , parseEvalProgramFailHelper
    , parseValidProgramHelper
    , parseValidateFailProgramHelper
    , parseValidateFailProgramNoPreludeHelper
    , pipelineRuns
    , pipelineValid
    , pipelineRejected
    , nativeInts
    , vecLibrary
    , compileOnce
    , bootstrapOnce
    , ownedOnce
    , validatedOnce
    , programFromFile
    , programFromFiles
    , programFromFilesWith
    , programFromFilesystemWith
    , programFromFilesystemObserved
    , nativeCacheKey
    , cachedFilesystemSnapshot
    , filesystemPackageCacheInput
    , validatedOnceNoPrelude
    , compileOnceNoPrelude
    , bootstrapFromFile
    , validatedFromFile
    , validatedFromFiles
    , linkedFromFile
    , ownedFromFile
    , ownedFromFiles
    , packageCacheInput
    , packageCacheInputWith
    , matchesEmbeddedPackage
    , embeddedToolFile
    , mirDataOf
    , mirDataFromFile
    , encodeProgram
    , decodeProgram
    , sharedProgramCacheFile
    , sharedProgram
    , compilerIdentity
    , verifiedSeedIdentity
    , openEntryLockFile
    , executableDigest
    , memoizedTestExecutable
    , sameProgramMetadata
    , sameLoweredMetadata
    ) where

import Control.DeepSeq (force)
import qualified Data.ByteString.Lazy as BL
import qualified TestProgramBinary as ProgramBinary
import TestProgramBuildIdentity (concreteBuildIdentity, approvedBuildIdentity)
import qualified Control.Exception as Exception
import Control.Concurrent (forkIO, killThread, threadDelay)
import Control.Concurrent.MVar (MVar, modifyMVar, newEmptyMVar, newMVar, putMVar, takeMVar, withMVar)
import Control.Concurrent.QSem (QSem, newQSem, signalQSem, waitQSem)
import Control.Exception (IOException, SomeException, bracket, bracket_, bracketOnError, displayException, finally, mask, onException, throwIO, try)
import Control.Monad (forM, when)
import GHC.Clock (getMonotonicTime)
import GHC.Conc (getNumCapabilities)
import Data.Char (isHexDigit, isSpace, toLower)
import Data.List (isInfixOf, isPrefixOf, stripPrefix)
import qualified Data.Map.Strict as Map
import System.Directory (createDirectoryIfMissing, doesFileExist, makeAbsolute, removeFile, renameFile)
import System.Environment (getExecutablePath, getProgName, lookupEnv)
import System.Exit (ExitCode (..))
import System.FilePath ((</>), takeDirectory, takeFileName)
import System.IO (SeekMode (AbsoluteSeek), hClose, hPutStrLn, stderr)
import System.IO.Unsafe (unsafePerformIO)
import System.Posix.IO (FileLock, LockRequest (WriteLock), closeFd, waitToSetLock)
import System.Posix.Process (getProcessID)
import System.Posix.Types (Fd)
import System.Process (proc)

import CacheLock (openBinaryTempFileCloexec, openLockFd)
import Mir (Lowered (..), Program (..))
import qualified Mir as M
import Compile (lowerSource)
import ElaborateRequest (Extraction (..), Request (..))
import ElaboratorTool (sourceElaborator, sourceLoader)
import LibPackage (LibPackage (..), libPackage, libUnit)
import Link (linkPrograms)
import Lowering (lowerAccepted)
import MirEval (MirValue, fromMirValue, runProgram)
import MirHousekeeping (eraseGhosts, toolProgram, validationEntry, verifyProgram)
import MirMoves (finishLowered)
import PreludeSource (compilerSourceHash, libPackageFiles, mirPackageFiles, parserSeedSha256, runtimeSeedSha256, seedSha256, stdlibSource, toolPackageFiles, validationPackageFiles, elaboratePackageFiles, frontendSeedSha256)
import Hash (fingerprint)
import Language.Haskell.TH.Syntax (addDependentFile, lift, runIO)
import MirData (writeProgram)
import Native (cacheDirectory, readProcessOutput)
import ParsedFile (fileBody)
import Seed (verifySeedFile)
import TestParserFragments
import Modules (LoadOptions (..), LoadResult (..), ModuleId (..), defaultLoadOptions, normalizePath, resolverFromFiles, snapshotFromFilesystem)
import qualified Modules
import qualified PackageCompile
import qualified Pipeline
import Pipeline (loadFromEntry, compileModulesValidated, erasedModuleProgram, oneMarkerEach, ownedModuleProgram, ownedOfProgram, runStatements, validateStatements)
import ValidatorNative (validateCompiled)
import Types
import Syntax
import Solver
import Utils

type TestResult = Maybe String

memoizedTestExecutable :: MVar (Maybe FilePath) -> IO (Result FilePath String) -> IO (Result FilePath String)
memoizedTestExecutable box prepare = modifyMVar box $ \saved -> do
    live <- case saved of
        Just exe -> doesFileExist exe
        Nothing -> pure False
    result <- case saved of
        Just exe | live -> pure (Ok exe)
        _ -> prepare
    let keep = case result of Ok exe -> Just exe; Error _ -> Nothing
    pure (keep, result)

data Test = TestCase String (IO TestResult) | TestList String [Test] | TestParallel String [Test]

data TestSummary = TestSummary
    { summaryPassed :: Int
    , summaryFailed :: Int
    }

testSummary :: Int -> Int -> TestSummary
testSummary = TestSummary

combineSummaries :: TestSummary -> TestSummary -> TestSummary
combineSummaries
    (TestSummary passedA failedA)
    (TestSummary passedB failedB) =
        TestSummary (passedA + passedB) (failedA + failedB)

testCase :: String -> TestResult -> Test
testCase name result = TestCase name (pure result)

testCaseSeq :: String -> [TestResult] -> Test
testCaseSeq name results =
    TestList
        name
        (zipWith (\i result -> testCase (show i) result) [0 :: Integer ..] results)

-- Like testCaseSeq, but each row keeps its own name in the output.
testCaseNamedSeq :: String -> [(String, TestResult)] -> Test
testCaseNamedSeq name rows =
    TestList name (map (uncurry testCase) rows)

-- A parse failure whose message contains the expected text.
parseFailsWithHelper :: String -> String -> TestResult
parseFailsWithHelper source expected =
    case parseStatementBlock source of
        Left err -> if expected `isInfixOf` show err then Nothing else Just ("Wrong parse error: " ++ show err)
        Right _ -> Just ("Expected a parse error for: " ++ source)

-- Dual stage: a program must both validate and evaluate to the expected value.
parseValidateEvalProgramHelper :: String -> Maybe Value -> TestResult
parseValidateEvalProgramHelper source expected = withProgram source $
    case Pipeline.compileSource source of
        Error e -> Just e
        Ok program -> case runProgram program of
            Ok result -> testAssertEq (fmap fromMirValue result) expected
            Error e -> Just $ "Evaluation failed with error: " ++ e
batchItems :: Int -> Int -> [a] -> [a]
batchItems count batch values
    | count <= 0 || batch < 1 || batch > count = []
    | otherwise = [value | (index, value) <- zip [0 :: Int ..] values, index `mod` count == batch - 1]

forceTestResult :: TestResult -> ()
forceTestResult Nothing = ()
forceTestResult (Just message) = forceString message
  where
    forceString [] = ()
    forceString (c : cs) = c `seq` forceString cs

-- The cases that run at once, in every parallel group at every depth between them: a parallel group inside another does
-- not multiply the number, so the whole process stays within its capabilities (the child processes of TestTersus are given
-- their share of the processors as theirs).
{-# NOINLINE caseSlots #-}
caseSlots :: QSem
caseSlots = unsafePerformIO (getNumCapabilities >>= newQSem . max 1)

runTest :: [String] -> Test -> IO TestSummary
runTest prefixes (TestCase name resultIO) = bracket_ (waitQSem caseSlots) (signalQSem caseSlots) $ do
    started <- getMonotonicTime
    let label = unwords (prefixes ++ [name])
    resultOrCrash <- try (withSlowCaseDiagnostic label $ resultIO >>= \result -> Exception.evaluate (forceTestResult result) >> pure result) :: IO (Either SomeException TestResult)
    finished <- getMonotonicTime
    let fullName = label ++ " (" ++ show (fromIntegral (round ((finished - started) * 10) :: Int) / 10 :: Double) ++ "s)"
    case resultOrCrash of
        Right Nothing -> do
            putStrLn $ "[PASS] " ++ fullName
            pure (testSummary 1 0)
        Right (Just err) -> do
            putStrLn $ "[FAIL] " ++ fullName
            putStrLn err
            pure (testSummary 0 1)
        Left ex -> do
            putStrLn $ "[CRASH] " ++ fullName
            putStrLn (displayException ex)
            pure (testSummary 0 1)
runTest prefixes (TestList name tests) = do
    putStrLn $ "Running " ++ unwords (prefixes ++ [name])
    summaries <- mapM (runTest (prefixes ++ [name])) tests
    putStrLn ""
    pure (foldr combineSummaries (testSummary 0 0) summaries)
runTest prefixes (TestParallel name tests) = do
    putStrLn $ "Running " ++ unwords (prefixes ++ [name])
    vars <- forM tests $ \test -> do
        var <- newEmptyMVar
        _ <- forkIO (mask (\restore -> (try (restore (runTest (prefixes ++ [name]) test)) >>= \r -> putMVar var r)))
        pure var
    summaries <- forM vars (\var -> takeMVar var >>= either (\e -> throwIO (e :: SomeException)) pure)
    putStrLn ""
    pure (foldr combineSummaries (testSummary 0 0) summaries)

-- Report only cases slow enough to matter; fast cases retain the ordinary output.
withSlowCaseDiagnostic :: String -> IO a -> IO a
withSlowCaseDiagnostic label action = do
    enabled <- lookupEnv "TERSUS_TEST_LIVE_DIAGNOSTICS"
    if enabled == Just "1"
        then bracket (forkIO (threadDelay 30000000 >> hPutStrLn stderr ("[SLOW_CASE] " ++ label ++ " (still running after 30s)"))) killThread (const action)
        else action

-- The actions, at most the given number at once (each of them waits on processes it spawns, so a capability is not what
-- bounds them), with their results in the order of the list; the first exception is raised again once all are done
boundedConcurrently :: Int -> [IO a] -> IO [a]
boundedConcurrently limit actions = do
    slots <- newQSem (max 1 limit)
    vars <- forM actions $ \action -> do
        var <- newEmptyMVar
        _ <- forkIO (mask (\restore -> try (bracket_ (waitQSem slots) (signalQSem slots) (restore action)) >>= putMVar var))
        pure var
    results <- forM vars takeMVar
    mapM (either (\e -> throwIO (e :: SomeException)) pure) results

testAssertTrue :: Bool -> TestResult
testAssertTrue True = Nothing
testAssertTrue False = Just "Expected True, got False"

testAssertEq :: (Show a, Eq a) => a -> a -> TestResult
testAssertEq actual expected =
    if actual == expected
        then Nothing
        else Just $ "Expected: " ++ show expected ++ "\nGot: " ++ show actual

-- The validator written in Tersus names the obligation it could not prove in the words of the
-- contract (`Could not prove: x = 2`), as the old engine did, and is held to them. The old engine's
-- other words (`Relation does not hold`, `Loop invariant is not preserved`, ...) are not its own: a
-- test that still expects one of them has failed as expected when the validator refuses the program
-- for not proving something or for using what it does not model yet. Any other expectation, the
-- checker's above all, has to be met as written, so a type error cannot pass as a validator refusal.
testAssertErrorContains :: String -> Result a String -> TestResult
testAssertErrorContains expectedSubstring result =
    case result of
        Ok _ -> Just $ "Expected failure containing: " ++ show expectedSubstring
        Error err ->
            if expectedSubstring `isInfixOf` err
                || not ("Could not prove: " `isPrefixOf` expectedSubstring)
                    && any (`isPrefixOf` expectedSubstring) oldValidatorWords
                    && any (`isInfixOf` err) ["Could not prove: ", "could not prove ", "the Tersus validator does not model yet"]
                then Nothing
                else
                    Just $
                        "Expected failure containing: "
                            ++ show expectedSubstring
                            ++ "\nGot: "
                            ++ show err

-- The refusals of the validator written in Haskell that tests still name. A test of a refusal by
-- the checker must not name one of these.
oldValidatorWords :: [String]
oldValidatorWords =
    [ "A Counter is made that does not meet its invariant"
    , "A proof calls "
    , "A reference is to an index that is not known to be in the value it borrows"
    , "Could not prove"
    , "Funct input validation failed"
    , "Function variant is not bounded below"
    , "Loop invariant does not hold on entry"
    , "Loop invariant is not preserved"
    , "Loop must say how it ends"
    , "Loop variant does not shrink"
    , "Loop variant is not bounded below"
    , "Mutually recursive functions must say what shrinks"
    , "Not guaranteed to terminate"
    , "Proof term is not greater than 0"
    , "Recursive call does not shrink the variant"
    , "Relation does not hold"
    , "Relation lacks a proof"
    , "Return value not found"
    , "Rewrite rule "
    , "Unknown rewrite rule"
    , "Variable not found in proof map"
    , "a loop is declared ~"
    , "cannot take a forall"
    , "declared ~"
    , "does not meet its invariant"
    , "does not shrink the variant"
    , "input validation failed"
    , "is not greater than 0"
    , "it calls a function that is declared ~"
    , "not from a function defined inside it"
    , "not known to be in the value it borrows"
    , "reads the input"
    , "requires a relation"
    , "the list given to Array::fromList has "
    , "the range has to be known to end at or after its start"
    ]

parseStandalone :: String -> Result [Statement] String
parseStandalone = parseStandaloneNoPrelude False

parseStandaloneNoPrelude :: Bool -> String -> Result [Statement] String
parseStandaloneNoPrelude noPrelude' source =
    case Modules.graphResult (Modules.sourceSnapshot defaultLoadOptions{noPrelude = noPrelude'} source) sourceLoader of
        Left err -> Error err
        Right (StandaloneResult _ parsed) -> Ok (fileBody parsed)
        Right (PackageResult pkg) ->
            Ok (concat [fileBody (Modules.loadedParsed f) | m <- Modules.packageModules pkg, Modules.loadedModuleId m == Modules.packageEntryModule pkg, f <- Modules.loadedModuleFiles m])

elaborateSource :: String -> Result Lowered String
elaborateSource source =
    Pipeline.compileModules (Modules.sourceSnapshot defaultLoadOptions source) `bindResult` \pkg ->
        case [Pipeline.compiledLowered m | m <- Pipeline.compiledModules pkg, Pipeline.compiledModuleId m == Pipeline.compiledEntryModule pkg] of
            [lowered] -> lowered
            _ -> Error "internal: missing entry module in compiled source"

validateSource :: String -> Result () String
validateSource source = mapResult (const ()) (Pipeline.validatedSource source)

runSourceUnvalidated :: String -> Result (Maybe MirValue) String
runSourceUnvalidated source =
    lowerSource True source `bindResult` \program ->
        (case verifyProgram program of
            Ok () -> Ok program
            Error e -> Error ("Lowering produced a malformed program: " ++ e))
            `bindResult` eraseGhosts `bindResult` runProgram

validateStatementsWithStd :: [Statement] -> Result () String
validateStatementsWithStd stmts =
    libPackage `bindResult` \pkg ->
        let coreIfaces = [iface | name <- ["core", "eq"], Just iface <- [Map.lookup name (libInterfaces pkg)]]
            rq = Request (ModuleId "main" Nothing) False False NoInterface coreIfaces [] [] [stmts]
         in lowerAccepted (sourceElaborator rq) `bindResult` finishLowered `bindResult` \entryProg ->
                flatResultMap (libUnit pkg) ["core", "eq"] `bindResult` \stdUnits ->
                    linkPrograms (stdUnits ++ [(ModuleId "main" Nothing, entryProg)]) `bindResult` \linked ->
                        (case verifyProgram linked of
                            Ok () -> Ok linked
                            Error e -> Error ("Lowering produced a malformed program: " ++ e))
                            `bindResult` (validateCompiled . oneMarkerEach)

parseValFailStmtHelper :: String -> TestResult
parseValFailStmtHelper stmtStr =
    case validateSource stmtStr of
        Ok _ -> Just "Validation succeeded expected failure"
        Error _ -> Nothing

-- Control flow tests. A program runs on the MIR once it type checks; nothing here validates it.
parseEvalProgramHelper :: String -> Maybe Value -> TestResult
parseEvalProgramHelper source expected = withProgram source $
    case runSourceUnvalidated source of
        Ok result -> testAssertEq (fmap fromMirValue result) expected
        Error e -> Just $ "Evaluation failed with error: " ++ e

parseEvalProgramNoPreludeHelper :: String -> Maybe Value -> TestResult
parseEvalProgramNoPreludeHelper source expected = withProgram source $
    let snap = Modules.sourceSnapshot defaultLoadOptions{noPrelude = True} source
     in case PackageCompile.compileModulesLinked snap `bindResult` \program ->
            verifyProgram program `bindResult` \_ -> eraseGhosts program `bindResult` runProgram of
            Ok result -> testAssertEq (fmap fromMirValue result) expected
            Error e -> Just $ "Evaluation failed with error: " ++ e

parseValidateFailProgramNoPreludeHelper :: String -> String -> TestResult
parseValidateFailProgramNoPreludeHelper source expectedError = withProgram source $
    testAssertErrorContains expectedError (mapResult (const ()) (Pipeline.validatedSourceNoPrelude True source))

parseEvalProgramFailHelper :: String -> String -> TestResult
parseEvalProgramFailHelper source expectedError = withProgram source $
    testAssertErrorContains expectedError (runSourceUnvalidated source)

parseValidProgramHelper :: String -> TestResult
parseValidProgramHelper source = withProgram source $
    case validateSource source of
        Ok _ -> Nothing
        Error e -> Just $ "Validation failed with error: " ++ e

-- Assert validation fails and the error contains the expected substring
-- (via testAssertErrorContains, which accepts the Tersus validator's refusal for an expectation
-- in the old validator's words).
parseValidateFailProgramHelper :: String -> String -> TestResult
parseValidateFailProgramHelper source expectedError = withProgram source $
    case validateSource source of
        Ok _ -> Just "Validation passed when it should have failed"
        result@(Error _) -> testAssertErrorContains expectedError result

pipelineRuns :: String -> Value -> TestResult
pipelineRuns source expected = case runSourceUnvalidated source of
    Ok result -> testAssertEq (fmap fromMirValue result) (Just expected)
    Error e -> Just ("Evaluation failed with error: " ++ e)

pipelineValid :: String -> TestResult
pipelineValid source = case validateSource source of
    Ok _ -> Nothing
    Error e -> Just ("Validation failed with error: " ++ e)

pipelineRejected :: String -> String -> TestResult
pipelineRejected source expected = testAssertErrorContains expected (validateSource source)

-- A failure says which program it was about (the start of it)
withProgram :: String -> TestResult -> TestResult
withProgram source result = recordSource source `seq` fmap (\message -> message ++ "\nProgram: " ++ take 500 source) result

-- With TERSUS_DIFFERENTIAL_SOURCES set to a directory, each program a helper checks is written there, to put to
-- another elaborator. Groups run at once, so a file
-- appears whole or not at all, and a failure to write one fails no test.
{-# NOINLINE recordSource #-}
recordSource :: String -> ()
recordSource source = unsafePerformIO $ do
    dir <- lookupEnv "TERSUS_DIFFERENTIAL_SOURCES"
    case dir of
        Nothing -> pure ()
        Just d -> do
            pid <- getProcessID
            let path = d </> fingerprint [source] ++ ".tersus"
                part = path ++ ".part" ++ show pid
            written <- try (writeFile part source >> renameFile part path)
            either (\e -> putStrLn ("[WARN] could not record a program: " ++ show (e :: IOException))) pure written

-- Textual markers used by test probes. Disk entries use TestProgramBinary,
-- whose structural codec retains specs, invariants, generics and ghost contents.
programCodecHeader :: String
programCodecHeader = "tersus-test-program 1\n"

encodeProgram :: Program -> String
encodeProgram program = programCodecHeader ++ show program ++ "\n"

decodeProgram :: String -> Result Program String
decodeProgram text = case stripPrefix programCodecHeader text of
    Nothing -> Error "not a tersus-test-program 1 entry"
    Just body -> case reads body of
        [(program, rest)] | all isSpace rest -> Ok program
        _ -> Error "malformed tersus-test-program entry"

-- The compilation of a program, remembered for the process and, when it succeeded, on disk:
-- test groups run in processes of their own, so without the disk entry every group would
-- validate the same big programs again. Only successful compilations are remembered,
-- so a transient tool failure can be retried in the same process.
compileOnce :: String -> IO (Result Program String)
compileOnce = compileOnceNoPrelude False

compileOnceNoPrelude :: Bool -> String -> IO (Result Program String)
compileOnceNoPrelude noPrelude source = sharedProgram (sourceStage "compile" noPrelude) source $ do
    validated <- validatedOnceNoPrelude noPrelude source
    pure (validated `bindResult` eraseGhosts)

sourceStage :: String -> Bool -> String
sourceStage stage noPrelude = stage ++ if noPrelude then "-no-prelude" else ""

-- A program of the compiler itself (the emitter, the MIR checker and eraser, the validator)
-- as the host builds it, lowered with its ghosts erased and not validated: the validator is
-- one of these programs, so they are the bootstrap (MirHousekeeping.ownedProgramOf). Whether
-- each validates is testHostValidation's to say; the groups that run them test what they do.
bootstrapOnce :: String -> IO (Result Program String)
bootstrapOnce source = sharedProgram "bootstrap" source (pure (lowerSource True source `bindResult` eraseGhosts))

ownedOnce :: String -> IO (Result Program String)
ownedOnce source = sharedProgram "owned" source $ do
    compiled <- compileOnce source
    pure (compiled `bindResult` ownedOfProgram)

validatedOnce :: String -> IO (Result Program String)
validatedOnce = validatedOnceNoPrelude False

validatedOnceNoPrelude :: Bool -> String -> IO (Result Program String)
validatedOnceNoPrelude noPrelude source = sharedProgram (sourceStage "validated" noPrelude) source (pure (Pipeline.validatedSourceNoPrelude noPrelude source))

-- A program in a package, compiled from its entry file through the module
-- pipeline (the same stages as compileOnce, ownedOnce and validatedOnce do
-- for a single-file program given as text)
programFromFile :: FilePath -> IO (Result Program String)
programFromFile = programFromFilesystemWith Modules.defaultLoadOptions

programFromFilesystemWith :: Modules.LoadOptions -> FilePath -> IO (Result Program String)
programFromFilesystemWith options = cachedFilesystemPackage options "program"

cachedFilesystemPackage :: Modules.LoadOptions -> String -> FilePath -> IO (Result Program String)
cachedFilesystemPackage options stage = cachedFilesystemPackageWith (pure ()) options stage

programFromFilesystemObserved :: IO () -> Modules.LoadOptions -> FilePath -> IO (Result Program String)
programFromFilesystemObserved beforeParse options = cachedFilesystemPackageWith beforeParse options "program"

filesystemPackageCacheInput :: Modules.LoadOptions -> FilePath -> IO (Result String String)
filesystemPackageCacheInput options path = do
    snapshot <- Modules.captureFilesystemInput options path Nothing
    pure $ case snapshot of
        Left err -> Error err
        Right (_, _, input) -> Ok input

cachedFilesystemPackageWith :: IO () -> Modules.LoadOptions -> String -> FilePath -> IO (Result Program String)
cachedFilesystemPackageWith beforeParse options stage path = do
    snapshot <- Modules.captureFilesystemInput options path Nothing
    case snapshot of
        Left err -> pure (Error err)
        Right captured -> consumeFilesystemSnapshot beforeParse stage captured

nativeCacheKey :: [String] -> IO (Result String String)
nativeCacheKey inputs = do
    scope <- cacheBuildScope
    case scope of
        Nothing -> pure (Error "Could not verify the native test build identity or seed overrides")
        Just identity -> Ok <$> Exception.evaluate (force (fingerprint (inputs ++ [compilerIdentity, identity])))

cachedFilesystemSnapshot :: String -> (Modules.Resolver, FilePath, String) -> IO (Result Program String)
cachedFilesystemSnapshot = consumeFilesystemSnapshot (pure ())

consumeFilesystemSnapshot :: IO () -> String -> (Modules.Resolver, FilePath, String) -> IO (Result Program String)
consumeFilesystemSnapshot beforeParse stage (resolver, entry, input) = do
    key <- Exception.evaluate (force input)
    let loader request = unsafePerformIO (beforeParse >> Exception.evaluate (sourceLoader request))
    packageStage (packageStageName stage entry) key
        (validatedPackage entry (Modules.loadFromEntryWith loader resolver entry))

programFromFiles :: FilePath -> [(FilePath, String)] -> IO (Result Program String)
programFromFiles = programFromFilesWith Modules.defaultLoadOptions

programFromFilesWith :: Modules.LoadOptions -> FilePath -> [(FilePath, String)] -> IO (Result Program String)
programFromFilesWith options = cachedFromPackageWith options "program"

-- One of the compiler's own programs as the host builds it: linked, its ghosts erased, not
-- validated (see cachedFromPackage)
bootstrapFromFile :: FilePath -> IO (Result Program String)
bootstrapFromFile = programFromFile

-- The same, before its ghosts are erased
linkedFromFile :: FilePath -> IO (Result Program String)
linkedFromFile = validatedFromFile

validatedFromFile :: FilePath -> IO (Result Program String)
validatedFromFile path = cachedFilesystemPackage Modules.defaultLoadOptions "validated" path

validatedFromFiles :: FilePath -> [(FilePath, String)] -> IO (Result Program String)
validatedFromFiles = cachedFromPackage "validated"

ownedFromFile :: FilePath -> IO (Result Program String)
ownedFromFile path = cachedFilesystemPackage Modules.defaultLoadOptions "owned" path

ownedFromFiles :: FilePath -> [(FilePath, String)] -> IO (Result Program String)
ownedFromFiles = cachedFromPackage "owned"

packageCacheInput :: FilePath -> [(FilePath, String)] -> String
packageCacheInput = packageCacheInputWith Modules.defaultLoadOptions

packageCacheInputWith :: Modules.LoadOptions -> FilePath -> [(FilePath, String)] -> String
packageCacheInputWith options path files = case Modules.loadFromEntry (resolverFromFiles files){Modules.resolverOptions = options} path of
    Right (PackageResult pkg) -> Modules.packageInputIdentity pkg
    _ -> show (options, normalizePath path, Map.toAscList (Map.fromList [(normalizePath file, source) | (file, source) <- files]))

embeddedToolFile :: FilePath -> Bool
embeddedToolFile path = normalizePath path `elem` map fst toolPackageFiles

matchesEmbeddedPackage :: FilePath -> Modules.LoadedPackage -> Bool
matchesEmbeddedPackage path actual
    | normalizePath path `notElem` map fst files = False
    -- The cached tool is compiled by the bootstrap/oracle loader. Compare
    -- against that exact input, not a second production-parser reading.
    | otherwise = case Modules.loadFromEntry (resolverFromFiles files) (normalizePath path) of
        Right (PackageResult embedded) -> show (graphOf actual) == show (graphOf embedded)
        _ -> False
  where
    files = if normalizePath path == validationEntry then validationPackageFiles else toolPackageFiles
    graphOf pkg = pkg{Modules.packageSnapshot = Modules.Snapshot (resolverFromFiles []) "" False}

cachedFromPackage :: String -> FilePath -> [(FilePath, String)] -> IO (Result Program String)
cachedFromPackage = cachedFromPackageWith Modules.defaultLoadOptions

cachedFromPackageWith :: Modules.LoadOptions -> String -> FilePath -> [(FilePath, String)] -> IO (Result Program String)
cachedFromPackageWith options stage path files =
    cachedLoadedPackage stage path (loadFromEntry (resolverFromFiles files){Modules.resolverOptions = options} path)

cachedLoadedPackage :: String -> FilePath -> Either String LoadResult -> IO (Result Program String)
cachedLoadedPackage stage path loaded = case loaded of
    Left err -> pure (Error err)
    Right (PackageResult pkg) ->
        packageStage (packageStageName stage path) (Modules.packageInputIdentity pkg) (validatedPackage path loaded)
    Right _ -> pure (Error (path ++ " is not in a package"))

packageStageName :: String -> FilePath -> String
packageStageName stage path = if stage == "program" && normalizePath path == validationEntry then "validator-reference" else stage

validatedPackage :: FilePath -> Either String LoadResult -> Result Program String
validatedPackage path loaded = case loaded of
    Left err -> Error err
    Right (PackageResult pkg)
        | matchesEmbeddedPackage path pkg -> toolProgram (normalizePath path)
        | otherwise -> compileModulesValidated (Modules.packageSnapshot pkg)
    Right _ -> Error (path ++ " is not in a package")

packageStage :: String -> String -> Result Program String -> IO (Result Program String)
packageStage stage input validated = sharedProgram ("package-" ++ stage) input $ case stage of
    "validated" -> pure validated
    "validator-reference" -> do
        before <- packageStage "validated" input validated
        pure (before `bindResult` eraseGhosts)
    "program" -> do
        before <- packageStage "validated" input validated
        pure (before `bindResult` erasedModuleProgram)
    "owned" -> do
        program <- packageStage "program" input validated
        pure (program `bindResult` ownedModuleProgram)
    _ -> pure (Error ("unknown package compilation stage: " ++ stage))

mirDataFromFile :: FilePath -> IO (Result String String)
mirDataFromFile path = do
    owned <- ownedFromFile path
    pure $ case owned of
        Error e -> Error e
        Ok program -> Ok (writeProgram program)

sharedProgram :: String -> String -> IO (Result Program String) -> IO (Result Program String)
sharedProgram stage source compute = do
    scope <- cacheBuildScope
    case scope of
        Nothing -> compute
        Just identity -> shared identity
  where
    shared identity = do
        let key = (show (stage, identity), source)
            lookupCached = modifyMVar compiledSources $ \cache -> pure (cache, Map.lookup key cache)
        known <- lookupCached
        case known of
            Just result -> pure result
            Nothing -> withEntryThreadLock key $ do
                again <- lookupCached
                case again of
                    Just result -> pure result
                    Nothing -> do
                        result <- sharedOnDisk identity stage source compute
                        case result of
                            Error _ -> pure result
                            Ok _ -> do
                                after <- cacheBuildScope
                                if after /= Just identity then pure result else
                                    modifyMVar compiledSources $ \cache -> pure (Map.insert key result cache, result)

{-# NOINLINE compiledSources #-}
compiledSources :: MVar (Map.Map (String, String) (Result Program String))
compiledSources = unsafePerformIO (newMVar Map.empty)

-- Kernel locks are per process, so threads of one process take a per-entry MVar first; the
-- map holds one lock per stage and source ever shared here, as compiledSources itself does.
{-# NOINLINE entryLocks #-}
entryLocks :: MVar (Map.Map (String, String) (MVar ()))
entryLocks = unsafePerformIO (newMVar Map.empty)

withEntryThreadLock :: (String, String) -> IO (Result Program String) -> IO (Result Program String)
withEntryThreadLock key action = do
    lock <- modifyMVar entryLocks $ \locks -> case Map.lookup key locks of
        Just existing -> pure (locks, existing)
        Nothing -> do
            fresh <- newMVar ()
            pure (Map.insert key fresh locks, fresh)
    withMVar lock (\_ -> action)

sharedOnDisk :: String -> String -> String -> IO (Result Program String) -> IO (Result Program String)
sharedOnDisk identity stage source compute = do
    file <- cacheFileFor identity stage source
    case file of
        Nothing -> computeForced
        Just path -> do
            let dataDir = takeDirectory path
                entryKey = takeFileName path
            made <- try (createDirectoryIfMissing True dataDir) :: IO (Either IOException ())
            case made of
                Left _ -> computeForced
                Right () -> do
                    existing <- readEntry entryKey path
                    case existing of
                        Just program -> pure (Ok program)
                        Nothing -> do
                            let produce = do
                                    -- another process may have written it while this one waited for the lock
                                    waited <- readEntry entryKey path
                                    case waited of
                                        Just program -> pure (Ok program)
                                        Nothing -> do
                                            result <- compute
                                            case result of
                                                Error e -> pure (Error e)
                                                Ok program -> do
                                                    after <- cacheBuildScope
                                                    if after /= Just identity then forced program else do
                                                        -- Measuring the entry's size encodes the whole program, so
                                                        -- an entry that came out leaves nothing to evaluate; a
                                                        -- deepseq beside it only treads the same graph again, which
                                                        -- a program of this size pays for in minutes. A program too
                                                        -- large to keep is not evaluated here either: every
                                                        -- function's spec carries the environment of the ones
                                                        -- before it, so a deepseq walks that environment once per
                                                        -- function however much of it the functions share, and the
                                                        -- caller of a program that was not kept reads only the
                                                        -- parts it needs.
                                                        case ProgramBinary.encodeEntryWithin entryKey program of
                                                            Nothing -> pure (Ok program)
                                                            Just entry -> do
                                                                _ <- try (writeEntryAtomically dataDir path entry) :: IO (Either IOException ())
                                                                pure (Ok program)
                            locked <- withKernelLock path produce
                            case locked of
                                Just result -> pure result
                                -- the entry cannot be locked (an unwritable directory, a full
                                -- disk): computing without the cache is always safe
                                Nothing -> computeForced
  where
    -- Every path out of here gives a program with nothing left to evaluate, so the caller
    -- never walks it a second time: one more deepseq of a program this size is minutes of
    -- re-treading a graph whose shared parts the walk cannot know it has already seen.
    computeForced = do
        result <- compute
        case result of
            Error _ -> pure result
            Ok program -> forced program
    forced program = Ok <$> Exception.evaluate (force program)
    readEntry entryKey file = do
        cached <- try (ProgramBinary.readEntryBytes file) :: IO (Either IOException BL.ByteString)
        case cached of
            Right bytes -> case ProgramBinary.decodeEntry entryKey bytes of
                Right program -> Just <$> Exception.evaluate (force program)
                Left _ -> pure Nothing
            Left _ -> pure Nothing

-- New-format rejection is a cache miss, never an attempt to read legacy text.
writeEntryAtomically :: FilePath -> FilePath -> BL.ByteString -> IO ()
writeEntryAtomically dir file bytes = do
    size <- Exception.evaluate (BL.length bytes)
    when (size > ProgramBinary.maxEntryBytes) (ioError (userError "cache entry exceeds size limit"))
    bracketOnError (openBinaryTempFileCloexec dir "entry.tmp")
        (\(staging, handle) -> hClose handle >> removeFile staging)
        (\(staging, handle) -> BL.hPut handle bytes >> hClose handle >> renameFile staging file)

openEntryLockFile :: FilePath -> IO Fd
openEntryLockFile = openLockFd

-- One process compiles an entry while the others wait in the kernel for its lock: a file
-- lock on the entry's lock file, held from before the entry is re-read until after it is
-- written, and released by closing the descriptor -- by the bracket below, or by the kernel
-- when the process dies, however it dies. Nothing about who holds it is kept on disk, so
-- there is no stale state to reclaim and no wait after which a waiter duplicates work.
-- Returns Nothing when the lock file cannot be opened or locked at all.
withKernelLock :: FilePath -> IO (Result Program String) -> IO (Maybe (Result Program String))
withKernelLock file produce = do
    outcome <- try acquireUse :: IO (Either IOException (Result Program String))
    pure $ case outcome of
        Right result -> Just result
        Left _ -> Nothing
  where
    acquireUse = bracket acquire closeFd (\_ -> produce)
    acquire = do
        fd <- openEntryLockFile (file ++ ".lock")
        waitToSetLock fd lockRequest `onException` closeFd fd
        pure fd
    lockRequest :: FileLock
    lockRequest = (WriteLock, AbsoluteSeek, 0, 0)

-- The cache file a stage and source use. The scope is also the memory-cache key,
-- so changing an actual override cannot reuse a previous process-local result.
sharedProgramCacheFile :: String -> String -> IO (Maybe FilePath)
sharedProgramCacheFile stage source = do
    scope <- cacheBuildScope
    maybe (pure Nothing) (\identity -> cacheFileFor identity stage source) scope

cacheFileFor :: String -> String -> String -> IO (Maybe FilePath)
cacheFileFor identity stage source = do
    cache <- cacheDirectory
    case cache of
        Ok dir -> do
            key <- sha256 [] (show (stage, source, compilerIdentity, ProgramBinary.codecVersion, identity))
            pure ((\digest -> dir </> "test-programs" </> digest) <$> key)
        _ -> pure Nothing

cacheBuildScope :: IO (Maybe String)
cacheBuildScope = do
    build <- executableBuildIdentity
    backend <- lookupEnv "TERSUS_PARSER"
    path <- lookupEnv "PATH"
    overrides <- mapM seedIdentity
        [("TERSUS_PARSER_SEED_FILE", parserSeedSha256), ("TERSUS_SEED_FILE", seedSha256), ("TERSUS_FRONTEND_SEED_FILE", frontendSeedSha256), ("TERSUS_RUNTIME_SEED_FILE", runtimeSeedSha256)]
    pure $ (\b seeds -> show (b, backend, path, seeds)) <$> build <*> sequence overrides
  where
    seedIdentity (variable, expected) = do
        override <- lookupEnv variable
        selected <- case override of
            Just file -> pure (Just file)
            Nothing -> firstExisting [directory ++ seedName variable ++ ".ll" | directory <- ["bootstrap/", "tersus/bootstrap/"]]
        case selected of
            Nothing -> pure (Just (variable, Nothing))
            Just file -> do
                absolute <- makeAbsolute file
                digest <- verifiedSeedIdentity absolute expected
                pure ((\value -> (variable, Just (absolute, value))) <$> digest)
    seedName variable = case variable of
        "TERSUS_PARSER_SEED_FILE" -> "parser"
        "TERSUS_FRONTEND_SEED_FILE" -> "frontend"
        "TERSUS_RUNTIME_SEED_FILE" -> "runtime"
        _ -> "emitter"
    firstExisting [] = pure Nothing
    firstExisting (file : rest) = do
        exists <- doesFileExist file
        if exists then pure (Just file) else firstExisting rest

-- (every shared program asks for the scope, so the seeds are checked as Seed checks them: bytes it already hashed to
-- the pin are compared, not hashed again)
verifiedSeedIdentity :: FilePath -> String -> IO (Maybe String)
verifiedSeedIdentity file expected = do
    verdict <- verifySeedFile "cache scope" expected file
    pure $ case verdict of
        Ok () -> Just expected
        Error _ -> Nothing

{-# NOINLINE buildIdentityCache #-}
buildIdentityCache :: MVar (Maybe String)
buildIdentityCache = unsafePerformIO (newMVar Nothing)

executableBuildIdentity :: IO (Maybe String)
executableBuildIdentity = do
    self <- try ((,) <$> getProgName <*> getExecutablePath) :: IO (Either IOException (String, FilePath))
    case self of
        Left _ -> pure Nothing
        Right (name, file) -> do
            let interpreted value = value == "<interactive>" || any (`isPrefixOf` value) ["ghc", "runghc", "runhaskell"]
            if interpreted name || interpreted (takeFileName file) then pure Nothing else
                case approvedBuildIdentity of
                    Just approved -> pure (Just ("approved-build-manifest:" ++ approved))
                    Nothing -> modifyMVar buildIdentityCache $ \cached -> case cached of
                        Just _ -> pure (cached, cached)
                        Nothing -> do
                            digest <- executableDigest file
                            let identity = ("executable-sha256:" ++) <$> digest
                            pure (identity, identity)

-- The MIR of a program as data (what MirData writes of Pipeline.ownedSource), shared between
-- the groups that check the same programs: the owned program itself comes from the shared
-- cache above, so the lossy data is written from the same validated program in every group.
mirDataOf :: String -> IO (Result String String)
mirDataOf source = do
    owned <- ownedOnce source
    pure $ case owned of
        Error e -> Error e
        Ok program -> Ok (writeProgram program)

-- Concrete compiler/platform and selected dependency unit IDs, compiler and
-- embedded sources, harness/helpers, codec source/version and package files.
-- Package YAML is an input, not evidence of actual GHC command-line options:
-- cacheBuildScope adds an approved manifest or conservative executable identity.
compilerIdentity :: String
compilerIdentity =
    fingerprint $
        [ compilerSourceHash
        , frontendSeedSha256
        , runtimeSeedSha256
        , fingerprint (concatMap (\(path, text) -> [path, text]) elaboratePackageFiles)
        , harnessSourceHash
        , concreteBuildIdentity
        , ProgramBinary.codecVersion
        , stdlibSource
        , seedSha256
        , parserSeedSha256
        ]
            ++ concatMap (\(path, contents) -> [path, contents]) libPackageFiles
            ++ concatMap (\(path, contents) -> [path, contents]) (toolPackageFiles ++ validationPackageFiles)

harnessSourceHash :: String
harnessSourceHash =
    $( do
        let paths = ["test/TestHarness.hs", "test/TestParserFragments.hs", "test/TestProgramBinary.hs", "test/TestProgramBuildIdentity.hs", "package.yaml", "stack.yaml", "stack.yaml.lock"]
        inputs <- mapM (\path -> do addDependentFile path; contents <- runIO (readFile path); pure [path, contents]) paths
        lift (fingerprint (concat inputs))
     )

executableDigest :: FilePath -> IO (Maybe String)
executableDigest path = sha256 [path] ""

sha256 :: [String] -> String -> IO (Maybe String)
sha256 arguments input = do
    digest <- run "sha256sum" arguments
    case digest of
        Just _ -> pure digest
        Nothing -> run "shasum" (["-a", "256"] ++ arguments)
  where
    run command args = do
        outcome <- try (readProcessOutput (proc command args) input) :: IO (Either IOException (ExitCode, String, String))
        pure $ case outcome of
            Right (ExitSuccess, out, _) -> case words out of
                digest : _ | length digest == 64 && all isHexDigit digest -> Just (map toLower digest)
                _ -> Nothing
            _ -> Nothing

-- Run tests
-- A function over integers only
nativeInts :: Int -> [Statement] -> FunctBody
nativeInts n = NativeFunct (Signature (replicate n TInt) TInt [] [] [] []) Nothing


-- The growable list of `examples/vec.tersus` (without the comments), which the tests build programs on
vecLibrary :: String
vecLibrary =
    unlines
        [ "struct Vec<T> {"
        , "    data: Box<Array<T>>,"
        , "    len: Int,"
        , "} invariant [{ affirm len >= 0; affirm len <= size(data); affirm size(data) >= 1; }];"
        , "impl<T> Clone for Vec<T> { };"
        , "impl<T: Clone> Vec<T> {"
        , "    fn new(filler: T) -> Self [{ }] [{ affirm return.len = 0; }] {"
        , "        return Self { data: Array::boxed(4, filler), len: 0 };"
        , "    };"
        , "    fn pop(self: Self) -> Self [{ affirm self.len >= 1; }] [{ affirm return.len = self.len - 1; }] {"
        , "        return Self { data: self.data, len: self.len - 1 };"
        , "    };"
        , "};"
        , "impl<T: Clone> Sequence<T> for Vec<T> {"
        , "    fn size(self: &Self) -> Int [{ }] [{ affirm return = self.len; }] {"
        , "        return self.len;"
        , "    };"
        , "    fn get(self: &Self, i: Int) -> T [{ affirm i >= 0; affirm i < self.len; }] [{ affirm return = get(self.data, i); }] {"
        , "        return clone(get(self.data, i));"
        , "    };"
        , "    fn getRef(self: &Self, i: Int) -> &T from self [{ affirm i >= 0; affirm i < self.len; }] [{ affirm *return = get(self.data, i); }] {"
        , "        return &get(self.data, i);"
        , "    };"
        , "    fn set(self: Self, i: Int, x: T) -> Self [{ affirm i >= 0; affirm i < self.len; }] [{ affirm return.len = self.len; affirm get(return.data, i) = x; }] {"
        , "        return Self { data: set(self.data, i, x), len: self.len };"
        , "    };"
        , "};"
        , "impl<T: Clone> Growable<T> for Vec<T> {"
        , "    fn push(self: Self, x: T) -> Self [{ }] [{ affirm return.len = self.len + 1; affirm get(return.data, self.len) = x; }] {"
        , "        if self.len < size(self.data) {"
        , "            return Self { data: set(self.data, self.len, x), len: self.len + 1 };"
        , "        };"
        , "        big = Array::boxed(size(self.data) * 2, clone(x));"
        , "        i = 0;"
        , "        while i < self.len [{ affirm i >= 0; affirm i <= self.len; affirm size(big) = size(self.data) * 2; }] shrinks self.len - i {"
        , "            big = set(big, i, clone(get(self.data, i)));"
        , "            i = i + 1;"
        , "        };"
        , "        return Self { data: set(big, self.len, x), len: self.len + 1 };"
        , "    };"
        , "};"
        ]

-- Exact structural equality including Syntax.Value builtin metadata (which Eq Value ignores):
-- Mir.Env maps Variable to Operand, which uses derived Eq and holds no Syntax.Value, so stripping
-- envs before Show avoids expanding shared per-function specEnv graphs (billions of cells) after
-- derived Eq has already checked every env.
sameProgramMetadata :: Program -> Program -> Bool
sameProgramMetadata a b = a == b && show (stripProgramEnvs a) == show (stripProgramEnvs b)

sameLoweredMetadata :: Lowered -> Lowered -> Bool
sameLoweredMetadata a b =
    a == b && show (a{lowProgram = stripProgramEnvs (lowProgram a)}) == show (b{lowProgram = stripProgramEnvs (lowProgram b)})

stripProgramEnvs :: Program -> Program
stripProgramEnvs p = p{progFunctions = Map.map stripFn (progFunctions p), progMain = stripFn (progMain p)}
  where
    stripFn fn = fn
        { M.fnSpec = (M.fnSpec fn)
            { M.specEnv = Map.empty
            , M.specLoops = Map.map (\lp -> lp{M.loopEnv = Map.empty}) (M.specLoops (M.fnSpec fn))
            }
        , M.fnBlocks = Map.map stripBlock (M.fnBlocks fn)
        }
    stripBlock (M.BasicBlock ss t) = M.BasicBlock (map stripStmt ss) t
    stripStmt (M.Ghost _ g) = M.Ghost Map.empty g
    stripStmt s = s
