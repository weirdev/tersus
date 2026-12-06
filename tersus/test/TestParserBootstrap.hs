module TestParserBootstrap (testParserBootstrap, parserBootstrapGroups, withParserBootstrapFixture, bootstrapOverlapAllowed) where

import Control.Concurrent (MVar, forkFinally, killThread, myThreadId, newEmptyMVar, newMVar, putMVar, readMVar, takeMVar, threadDelay)
import Control.Concurrent.MVar (modifyMVar, swapMVar, tryPutMVar, tryReadMVar)
import Control.Exception (AsyncException (ThreadKilled), IOException, SomeAsyncException, SomeException, bracket, bracket_, displayException, evaluate, finally, fromException, mask, onException, throwIO, try)
import Control.Monad (forM, void, when)
import qualified Data.ByteString as B
import Data.IORef (atomicModifyIORef', newIORef, readIORef)
import Data.List (isInfixOf, isPrefixOf, isSuffixOf, sort)
import GHC.Clock (getMonotonicTime)
import System.Directory (createDirectory, createDirectoryIfMissing, createFileLink, doesFileExist, findExecutable, getTemporaryDirectory, getModificationTime, listDirectory, removeDirectoryRecursive, removeFile, renameFile, setModificationTime)
import System.Environment (getEnvironment, getExecutablePath, lookupEnv, setEnv, unsetEnv)
import System.Exit (ExitCode (..))
import System.Process (CreateProcess (..), StdStream (..), getPid, proc, waitForProcess)
import System.IO (hClose, hGetContents)
import CacheLock (copyFileCloexec, openTempFileCloexec)
import System.IO.Error (isDoesNotExistError)
import System.FilePath ((</>), takeDirectory, takeFileName)
import System.IO.Unsafe (unsafePerformIO)
import System.Mem (performMajorGC)
import System.Posix.Process (getProcessID, getProcessGroupID, getProcessGroupIDOf)
import System.Timeout (timeout)

import qualified AstData
import qualified Bootstrap
import qualified Compile
import qualified ElaboratorTool
import qualified FileParserProtocol as File
import qualified MirPass
import MirData (writeOwnedProgram)
import MirEval (runProgram, MirValue (..))
import Modules (LoadResult (..), resolverFromFiles)
import qualified Modules
import qualified PackageCompile
import MirHousekeeping (listLibrary, prepareBootstrap)
import qualified MirHousekeeping as Housekeeping
import MirLists (lowerLists)
import MirHousekeeping (expandRefWrites, insertOwnership)
import Native (buildExecutable, cacheDirectory, runtimeSeedFile, seedBytes, seedFile, stopOwnedProcess, validSignalTarget, withSpawnedProcess)
import Syntax (Expression (..), Statement (..), Value (..))
import ParsedFile
import qualified ParserSeed
import qualified Pipeline
import PreludeSource (compilerSourceHash, libPackageFiles, stdlibSource, toolPackageFiles, mirPackageFiles)
import Hash (fingerprint)
import Seed (cachedParserSeed, frontendSeedHash, parserSeedHash, parserSeedSha256, runtimeSeedHash, seedHash, compilerSnapshotHash)
import qualified TersusParser
import TestParser (libraryDecls, packageFileDecls, pairedWith)
import TestHarness
import Utils

firstFailure :: [TestResult] -> TestResult
firstFailure results = case [err | Just err <- results] of
    err : _ -> Just err
    [] -> Nothing

withDirectory :: (FilePath -> IO a) -> IO a
withDirectory use = bracket make removeDirectoryRecursive use
  where
    make = do
        tmp <- getTemporaryDirectory
        (home, handle) <- openTempFileCloexec tmp "tersus-parser-bootstrap-test"
        hClose handle
        removeFile home
        createDirectory home
        pure home

data BootstrapFixture = BootstrapFixture
    { fixtureDirectory :: FilePath
    , phasePairResults :: Maybe (MVar (Maybe (TestResult, TestResult, TestResult)))
    , ordinarySource :: Maybe (MVar (Maybe FilePath))
    }

{-# NOINLINE fixtureHome #-}
fixtureHome :: MVar (Maybe BootstrapFixture)
fixtureHome = unsafePerformIO (newMVar Nothing)

-- An isolated group may use two N1 phase workers; a group sharing the runner stays serial.
bootstrapOverlapAllowed :: Bool -> Int -> Int -> [String] -> Bool -> Bool
bootstrapOverlapAllowed child jobs processors names parentDispatch =
    processors >= 2 && names == ["testParserBootstrap:2/2"]
        && (if child then parentDispatch else jobs >= 2)

withParserBootstrapFixture :: String -> Bool -> IO a -> IO a
withParserBootstrapFixture group overlap action = do
    mode <- lookupEnv "TERSUS_PARSER_BOOTSTRAP_WORKER"
    case mode of
        Just name | name `elem` ["emitter-corrupt", "parser-corrupt", "parser-missing", "interpreted-corrupt",
            "clang-missing", "haskell-refused", "cold", "concurrent", "reuse", "snapshot-authority", "repair", "emitter-repair", "fixpoint"] -> action
        Just name -> fail ("unknown parser bootstrap worker: " ++ name)
        Nothing -> withDirectory $ \home -> do
            let ordinary = group == "testParserBootstrap:2/2"
            results <- if overlap && ordinary then Just <$> newMVar Nothing else pure Nothing
            source <- if ordinary then Just <$> newMVar Nothing else pure Nothing
            bracket (swapMVar fixtureHome (Just (BootstrapFixture home results source))) restoreHome $ \_ ->
                bracket (swapMVar coldReuseResults Nothing) restoreResults (const action)
  where
    restoreHome previous = swapMVar fixtureHome previous >> pure ()
    restoreResults previous = swapMVar coldReuseResults previous >> pure ()

coldCacheHome :: IO FilePath
coldCacheHome = do
    fixture <- readMVar fixtureHome
    case fixture of
        Just ready | Nothing <- ordinarySource ready -> pure (fixtureDirectory ready)
        _ -> fail "genuine cold bootstrap fixture is missing"

primingSource :: IO (Either String FilePath)
primingSource = do
    fixture <- readMVar fixtureHome
    case fixture >>= ordinarySource of
        Nothing -> do
            (cold, _, _) <- coldAndReuse
            case cold of
                Just e -> pure (Left ("priming requires a successful cold worker: " ++ e))
                Nothing -> Right . (</> "tersus") <$> coldCacheHome
        Just slot -> modifyMVar slot $ \saved -> case saved of
            Just source -> pure (saved, Right source)
            Nothing -> do
                ready <- timed "ordinary tool-cache preparation (not the genuine cold pair)" $ do
                    prepped <- Housekeeping.prepareColdToolInputs
                    case prepped of
                        Error e -> pure (Left e)
                        Ok () -> do
                            emitter <- Bootstrap.cachedSourceEmitter
                            parser <- TersusParser.runParserTool False ["return 42;"]
                            directory <- cacheDirectory
                            pure $ case (emitter, parser, directory) of
                                (Error e, _, _) -> Left e
                                (_, Left e, _) -> Left e
                                (_, _, Error e) -> Left e
                                (Ok _, Right _, Ok source) -> Right source
                ElaboratorTool.closeAllWorkers
                MirPass.closeAllWorkers
                performMajorGC
                pure (either (const Nothing) Just ready, ready)

worker :: String -> FilePath -> [(String, String)] -> IO (ExitCode, String, String)
worker mode home overrides = timed ("worker " ++ mode) $ do
    self <- getExecutablePath
    inherited <- getEnvironment
    let changed = ("TERSUS_PARSER_BOOTSTRAP_WORKER", mode) : ("XDG_CACHE_HOME", home) : overrides
        environment = changed ++ [(key, value) | (key, value) <- inherited, key `notElem` map fst changed, key /= "TERSUS_PARSER"]
        command = (proc self ["testParserBootstrap", "--child", "+RTS", "-N2", "-qg", "-c", "-A64m", "-n4m", "-RTS"])
            {env = Just environment, create_group = True, std_in = CreatePipe, std_out = CreatePipe, std_err = CreatePipe}
    withSpawnedProcess command $ \(input, output, errors, process) -> mask $ \restore -> (do
        pid <- getPid process >>= maybe (fail "bootstrap worker has no process group") pure
        own <- getProcessID
        ownGroup <- getProcessGroupID
        group <- getProcessGroupIDOf pid
        when (not (validSignalTarget own ownGroup pid) || group /= pid) $ do
            stopOwnedProcess False process
            fail "bootstrap worker did not create an owned private process group"
        let readAll handle = do
                text <- hGetContents handle
                _ <- evaluate (length text)
                pure text
        restore (do
            mapM_ hClose input
            case (output, errors) of
                (Just out, Just err) -> paired (readAll out) (readAll err) $ \readOut readErr -> do
                    status <- waitForProcess process
                    stdoutText <- readOut
                    stderrText <- readErr
                    pure (status, stdoutText, stderrText)
                _ -> fail "bootstrap worker output pipes are missing")) `finally` stopOwnedProcess True process

reportWorkerTimings :: String -> IO ()
reportWorkerTimings output = mapM_ putStrLn
    [line | line <- lines output, any (`isPrefixOf` line)
        ["[BOOT] P0 ", "[BOOT] E1+checker+eraser+ListBox ", "[BOOT] P1 ", "[BOOT] source ", "[BOOT] user package "]]

paired :: IO a -> IO b -> (IO a -> IO b -> IO c) -> IO c
paired first second use = pairedResults first second $ \firstResult secondResult _ ->
    use (result firstResult) (result secondResult)
  where
    result slot = readMVar slot >>= either throwIO pure

-- forkFinally publishes each terminal outcome under its mask. Each result slot
-- has one writer and starts empty; the wake notification is nonblocking/coalesced.
pairedResults :: IO a -> IO b -> (MVar (Either SomeException a) -> MVar (Either SomeException b) -> MVar () -> IO c) -> IO c
pairedResults first second use = do
    firstResult <- newEmptyMVar
    secondResult <- newEmptyMVar
    completed <- newEmptyMVar
    let publish slot answer = do
            putMVar slot answer
            _ <- tryPutMVar completed ()
            pure ()
        start = do
            one <- forkFinally first (publish firstResult)
            two <- forkFinally second (publish secondResult)
                `onException` (killThread one >> readMVar firstResult >> pure ())
            pure (one, two)
        stop (one, two) = do
            killThread one
            killThread two
            _ <- readMVar firstResult
            _ <- readMVar secondResult
            pure ()
    bracket start stop $ \_ -> use firstResult secondResult completed

inFreshWorker :: String -> (FilePath -> IO [(String, String)]) -> IO TestResult -> IO TestResult
inFreshWorker mode setup action = do
    selected <- lookupEnv "TERSUS_PARSER_BOOTSTRAP_WORKER"
    case selected of
        Just active | active == mode -> action
                    | otherwise -> pure Nothing
        Nothing -> withDirectory $ \home -> do
            overrides <- setup home
            (status, out, err) <- worker mode home overrides
            pure $ case status of
                ExitSuccess -> Nothing
                _ -> Just ("fresh " ++ mode ++ " worker: " ++ out ++ err)

inPrimedWorker :: String -> [String] -> IO TestResult -> IO TestResult
inPrimedWorker mode evicted action = do
    selected <- lookupEnv "TERSUS_PARSER_BOOTSTRAP_WORKER"
    case selected of
        Just active | active == mode -> action
                    | otherwise -> pure Nothing
        Nothing -> do
            prepared <- primingSource
            case prepared of
                Left e -> pure (Just e)
                Right source -> primedWorker source mode evicted

primedWorker :: FilePath -> String -> [String] -> IO TestResult
primedWorker source mode evicted = withDirectory $ \home -> do
    let target = home </> "tersus"
    copyBootstrapTools source target
    names <- listDirectory target
    mapM_ (removeFile . (target </>))
        [name | name <- names,
            ('.' `notElem` name || ("tersus-parser-" `isPrefixOf` name && ".ll" `isSuffixOf` name)),
            any (`isPrefixOf` name) evicted]
    (status, out, err) <- worker mode home []
    pure $ case status of
        ExitSuccess -> Nothing
        _ -> Just ("primed " ++ mode ++ " worker: " ++ out ++ err)

copyBootstrapTools :: FilePath -> FilePath -> IO ()
copyBootstrapTools source target = do
    createDirectoryIfMissing True target
    names <- listDirectory source
    mapM_ (\name -> do
        regular <- doesFileExist (source </> name)
        when (regular && not (".lock" `isSuffixOf` name)) $ do
            copyFileCloexec (source </> name) (target </> name)
            modified <- getModificationTime (source </> name)
            setModificationTime (target </> name) modified)
        [name | name <- names, any (`isPrefixOf` name)
            ["parser-seed-", "tersus-parser-", "seed-", "frontend-", "emitter-", "mir-verify-", "mir-erase-", "validator-", "tersus_rt_", "tersus_entry_", "prepared-", "content-key-"]]

wrongSeed :: String -> FilePath -> IO [(String, String)]
wrongSeed variable home = do
    let path = home </> "wrong-seed.ll"
    writeFile path "not a pinned seed\n"
    pure [(variable, path)]

failureCase :: String -> String -> IO TestResult
failureCase mode expected = inFreshWorker mode setup $ do
    result <- if mode `elem` ["haskell-refused", "interpreted-corrupt"]
        then evaluate (either Error (const (Ok ())) (TersusParser.parseFileWith emptyDecls "return 17;"))
        else evaluate (mapResult (const ()) (Pipeline.compileSource "return 17;"))
    pure $ case result of
        Error err -> firstFailure
            [ testAssertErrorContains expected (Error err :: Result () String)
            , testAssertTrue (tool `isPrefixOf` err)
            ]
        Ok _ -> Just "a failed bootstrap was hidden by another parser"
  where
    -- (the tool that fails, in its own words)
    tool = case mode of
        "emitter-corrupt" -> "The emitter bootstrap seed"
        "haskell-refused" -> "Unknown TERSUS_PARSER"
        _ -> "Parser tool failure:"
    setup home = case mode of
        "emitter-corrupt" -> wrongSeed "TERSUS_SEED_FILE" home
        "parser-corrupt" -> wrongSeed "TERSUS_PARSER_SEED_FILE" home
        "parser-missing" -> pure [("TERSUS_PARSER_SEED_FILE", home </> "missing.ll")]
        "interpreted-corrupt" -> (++ [("TERSUS_PARSER", "interpreted")]) <$> wrongSeed "TERSUS_PARSER_SEED_FILE" home
        "haskell-refused" -> pure [("TERSUS_PARSER", "haskell")]
        "clang-missing" -> do
            let bin = home </> "bin"
            createDirectory bin
            mapM_ (\name -> do
                path <- findExecutable name
                case path of
                    Just executable -> createFileLink executable (bin </> name)
                    Nothing -> pure ()) ["sha256sum", "shasum", "curl"]
            parserPath <- seedFile "parser" parserSeedSha256 parserSeedHash "TERSUS_PARSER_SEED_FILE"
            runtimePath <- runtimeSeedFile
            pure $ ("PATH", bin)
                : [("TERSUS_PARSER_SEED_FILE", path) | Ok path <- [parserPath]]
                ++ [("TERSUS_RUNTIME_SEED_FILE", path) | Ok path <- [runtimePath]]
        _ -> fail ("unknown bootstrap control: " ++ mode)

resultToEither :: Result a String -> Either String a
resultToEither (Ok a) = Right a
resultToEither (Error e) = Left e

withSetting :: String -> Maybe String -> IO a -> IO a
withSetting name value action = bracket (lookupEnv name) restore $ \_ -> do
    restore value
    action >>= evaluate
  where
    restore Nothing = unsetEnv name
    restore (Just text) = setEnv name text

retryStages :: IO TestResult
retryStages = sharedPhase (\(_, y, _) -> y) retryStagesRecipe

sharedPhase :: ((TestResult, TestResult, TestResult) -> TestResult) -> IO TestResult -> IO TestResult
sharedPhase select serial = do
    role <- lookupEnv "TERSUS_PARSER_BOOTSTRAP_WORKER"
    fixture <- readMVar fixtureHome
    case (role, fixture >>= phasePairResults) of
        (Nothing, Just slot) -> do
            outcome <- modifyMVar slot (\saved -> case saved of
                Just results -> pure (saved, Right results)
                Nothing -> do
                    prepared <- primingSource
                    answer <- try $ case prepared of
                        Left e -> pure (Just e, Just e, Just e)
                        Right _ -> do
                            ((emitterResult, repairResult), fixpointResult) <- paired (collectPhases emitterRetryStagesRecipe retryStagesRecipe) parserFixpointRecipe (\first second -> (,) <$> first <*> second)
                            pure (emitterResult, repairResult, fixpointResult)
                    let results = case answer of
                            Right values -> values
                            Left ex -> let cancelled = Just ("repair/fixpoint pair interrupted: " ++ displayException (ex :: SomeException)) in (cancelled, cancelled, cancelled)
                    pure (Just results, answer))
            either throwIO (pure . select) outcome
        _ -> serial

-- Observe the guaranteed terminal outcomes, including cancellation after an
-- action finishes; no completion message is sent from inside a phase action.
collectPhases :: IO TestResult -> IO TestResult -> IO (TestResult, TestResult)
collectPhases first second = pairedResults checkedFirst checkedSecond $ \a b completed ->
    let next = do
            firstAnswer <- tryReadMVar a
            secondAnswer <- tryReadMVar b
            firstValue <- traverse verdict firstAnswer
            secondValue <- traverse verdict secondAnswer
            case (firstValue, secondValue) of
                (Just x, Just y) -> pure (x, y)
                _ -> takeMVar completed >> next
     in next
  where
    checkedFirst = first >>= \result -> evaluate (forceTestResult result) >> pure result
    checkedSecond = second >>= \result -> evaluate (forceTestResult result) >> pure result
    verdict (Right result) = pure result
    verdict (Left ex) = case fromException ex :: Maybe SomeAsyncException of
        Just _ -> throwIO ex
        Nothing -> pure (Just (displayException ex))

retryStagesRecipe :: IO TestResult
retryStagesRecipe = inPrimedWorker "repair" ["parser-seed-", "tersus-parser-", "seed-"] $ do
    directory <- cacheDirectory
    case directory of
        Error e -> pure (Just e)
        Ok cache -> withDirectory $ \home -> do
            let missing = home </> "missing-parser.ll"
                bin = home </> "bin"
                sourceValue answer = case answer of
                    Left e -> Just e
                    Right wire -> case AstData.readParsed wire of
                        Error e -> Just e
                        Ok body -> testAssertTrue (not (null body)) <> testAssertEq (last body) (Return (Val (VInt 43)))
                refused label answer = case answer of
                    Left e -> testAssertTrue (ParserSeed.toolFailure e)
                    Right _ -> Just (label ++ ": transient bootstrap error was not refused")
                parsed answer = testAssertEq (fmap fst answer) (Right (ParsedFile [] [Return (Val (VInt 42))]))
            createDirectory bin
            mapM_ (\name -> do
                found <- findExecutable name
                case found of
                    Nothing -> pure ()
                    Just path -> createFileLink path (bin </> name)) ["sha256sum", "shasum"]
            sourceFailed <- withSetting "TERSUS_PARSER_SEED_FILE" (Just missing) (pure (resultToEither (parseStandalone "return 41;")))
            nativeFailed <- withSetting "TERSUS_PARSER_SEED_FILE" (Just missing) (TersusParser.parseFileNative emptyDecls "return 42;")
            clangFailed <- withSetting "PATH" (Just bin) (TersusParser.parseFileNative emptyDecls "return 42;")
            evictEmitterSeed
            emitterFailed <- withSetting "TERSUS_SEED_FILE" (Just (home </> "missing-emitter.ll")) (TersusParser.parseFileNative emptyDecls "return 42;")
            nativeReady <- TersusParser.parseFileNative emptyDecls "return 42;"
            let sourceReady = case parseStandalone "return 43;" `bindResult` AstData.writeParsed of
                    Ok wire -> Right wire
                    Error e -> Left e
            case firstFailure [refused "source P0" sourceFailed, refused "native P0" nativeFailed, refused "clang" clangFailed, refused "emitter E0" emitterFailed, parsed nativeReady, sourceValue sourceReady] of
                Just e -> pure (Just e)
                Nothing -> do
                    executable <- TersusParser.parserExecutable
                    case executable of
                        Error e -> pure (Just e)
                        Ok path -> do
                            removeFile path
                            rebuilt <- TersusParser.parseFileNative emptyDecls "return 42;"
                            present <- doesFileExist path
                            let p0 = cache </> ("parser-seed-" ++ parserSeedHash)
                            interpretedFailed <- bracket (renameFile p0 (p0 ++ ".held"))
                                (\_ -> renameFile (p0 ++ ".held") p0)
                                (\_ -> withSetting "TERSUS_PARSER_SEED_FILE" (Just missing) (TersusParser.parseFileInterpreted emptyDecls "return 42;"))
                            interpretedReady <- TersusParser.parseFileInterpreted emptyDecls "return 42;"
                            pure (firstFailure [parsed rebuilt, testAssertTrue present, refused "interpreted P0" interpretedFailed, parsed interpretedReady])

-- (the first parse builds the emitter seed beside the parser seed, so a step that needs the emitter seed rebuilt from a
-- bad override removes the one an earlier step built)
evictEmitterSeed :: IO ()
evictEmitterSeed = do
    directory <- cacheDirectory
    case directory of
        Ok dir -> do
            let path = dir </> ("seed-" ++ seedHash)
            present <- doesFileExist path
            when present (removeFile path)
        Error _ -> pure ()

emitterRetryStages :: IO TestResult
emitterRetryStages = sharedPhase (\(x, _, _) -> x) emitterRetryStagesRecipe

emitterRetryStagesRecipe :: IO TestResult
emitterRetryStagesRecipe = inPrimedWorker "emitter-repair" ["parser-seed-", "seed-"] $ withDirectory $ \home -> do
    let bin = home </> "bin"
        refused label result = case result of
            Error _ -> Nothing
            Ok _ -> Just (label ++ ": direct emitter bootstrap error was not refused")
    createDirectory bin
    mapM_ (\name -> do
        found <- findExecutable name
        case found of
            Nothing -> pure ()
            Just path -> createFileLink path (bin </> name)) ["sha256sum", "shasum"]
    parserFailed <- withSetting "TERSUS_PARSER_SEED_FILE" (Just (home </> "missing-parser.ll")) Bootstrap.cachedSourceEmitter
    clangFailed <- withSetting "PATH" (Just bin) Bootstrap.cachedSourceEmitter
    evictEmitterSeed
    emitterFailed <- withSetting "TERSUS_SEED_FILE" (Just (home </> "missing-emitter.ll")) Bootstrap.cachedSourceEmitter
    ready <- Bootstrap.cachedSourceEmitter
    case firstFailure [refused "P0" parserFailed, refused "clang" clangFailed, refused "E0" emitterFailed] of
        Just e -> pure (Just e)
        Nothing -> case ready of
            Error e -> pure (Just e)
            Ok _ -> do
                let checked = Compile.lowerSource True "return 42;" `bindResult` \program ->
                        Housekeeping.verifyProgram program `bindResult` \_ -> Housekeeping.eraseGhosts program
                case checked of
                    Error e -> pure (Just e)
                    Ok program -> do
                        library <- listLibrary
                        pure $ case library of
                            Error e -> Just e
                            Ok _ -> testAssertEq (runProgram program) (Ok (Just (MInt 42)))

bootstrapLibraryHash :: IO TestResult
bootstrapLibraryHash = pure $ testAssertEq compilerSnapshotHash
    (fingerprint ([seedHash, parserSeedHash, frontendSeedHash, runtimeSeedHash] ++ concatMap (\(path, text) -> [path, text]) (mirPackageFiles ++ libPackageFiles)
        ++ [stdlibSource, compilerSourceHash]))

timed :: String -> IO a -> IO a
timed name action = do
    start <- getMonotonicTime
    value <- action
    end <- getMonotonicTime
    putStrLn ("[BOOT] " ++ name ++ " " ++ show (end - start) ++ "s")
    pure value

waitForColdPeer :: FilePath -> IO ()
waitForColdPeer cache = do
    participant <- lookupEnv "TERSUS_PARSER_BOOTSTRAP_PARTICIPANT"
    (own, peer) <- case participant of
        Just "A" -> pure ("A", "B")
        Just "B" -> pure ("B", "A")
        _ -> fail "cold bootstrap participant is missing"
    let root = takeDirectory cache
        ready name = root </> ("ready-" ++ name)
        wait = do
            present <- doesFileExist (ready peer)
            if present then pure () else threadDelay 10000 >> wait
    writeFile (ready own) "ready\n"
    complete <- timeout 30000000 wait
    case complete of
        Just () -> pure ()
        Nothing -> fail "cold bootstrap peer did not observe the empty cache"

coldStages :: IO TestResult
coldStages = do
    directory <- cacheDirectory
    case directory of
        Error e -> pure (Just e)
        Ok home -> do
            before <- listDirectory home
            waitForColdPeer home
            _ <- timed "seeds" prepareBootstrap
            seed <- timed "P0" cachedParserSeed
            case ParserSeed.parseImportPrefix userMain of
                Right [Import ["bootstrapprobe", "math"] Nothing (Just ["twice"]) 1 1] -> pure ()
                Left e -> fail e
                Right imports -> fail ("unexpected user-package import metadata: " ++ show imports)
            emitterSlot <- newEmptyMVar
            emitter <- timed "E1+checker+eraser+ListBox" $ do
                _ <- boundedConcurrently 2
                    [ Bootstrap.cachedSourceEmitter >>= putMVar emitterSlot
                    , void Housekeeping.prepareColdToolInputs
                    ]
                takeMVar emitterSlot
            parser <- timed "P1" (TersusParser.parseFileNative emptyDecls "return 42;")
            source <- timed "source" (evaluate (Pipeline.compileSource "return 42;"))
            package <- timed "user package" $ evaluate $ case Pipeline.loadFromEntry (resolver userPackage) "bootstrapprobe/main.tersus" of
                Left e -> Error e
                Right (PackageResult pkg) -> Pipeline.compileModulesValidated (Modules.packageSnapshot pkg)
                Right _ -> Error "the importing user program is not a package"
            let emitterIdentity = case emitter of
                    Error e -> Error e
                    Ok path | "emitter-" `isPrefixOf` takeFileName path -> Ok (drop (length "emitter-") (takeFileName path))
                            | otherwise -> Error ("forced SOURCE returned a non-source emitter: " ++ path)
            parserIdentity <- TersusParser.parserKey
            case (emitterIdentity, parserIdentity) of
                (Ok e, Ok p) -> putStrLn ("[BOOT-KEYS] " ++ e ++ " " ++ p)
                _ -> pure ()
            entries <- listDirectory home
            prepared <- mapM (readFile . (home </>))
                [name | name <- entries, "prepared-" `isPrefixOf` name, not (".lock" `isSuffixOf` name)]
            pure $ firstFailure
                [ if null before then Nothing else Just ("cold worker started with " ++ show before)
                , testAssertTrue (any (any isEmitterType . lines) prepared)
                , case emitter of
                    Ok path -> testAssertTrue (takeFileName path /= "seed-" ++ seedHash)
                    Error e -> Just e
                , case seed of Error e -> Just e; Ok _ -> Nothing
                , case emitter of Error e -> Just e; Ok _ -> Nothing
                , case parser of Left e -> Just e; Right (parsed, _) -> testAssertEq (fileBody parsed) [Return (Val (VInt 42))]
                , case source `bindResult` runProgram of Error e -> Just e; Ok answer -> testAssertEq answer (Just (MInt 42))
                , case package `bindResult` runProgram of Error e -> Just e; Ok answer -> testAssertEq answer (Just (MInt 42))
                , case (emitterIdentity, parserIdentity) of
                    (Ok e, Ok p) -> testAssertTrue (all (`elem` entries)
                        ["parser-seed-" ++ parserSeedHash, "seed-" ++ seedHash, "emitter-" ++ e, "tersus-parser-" ++ p])
                    (Error e, _) -> Just e
                    (_, Error e) -> Just e
                , testAssertTrue (any ("tersus_rt_" `isPrefixOf`) entries && not (any (\prefix -> any (prefix `isPrefixOf`) entries) ["mir-verify-", "mir-erase-"]))
                ]
  where
    resolver = resolverFromFiles
    isEmitterType line = case words line of
        "struct" : name : _ -> "EmitResult\"" `isSuffixOf` name
        _ -> False
    userMain = "import bootstrapprobe::math { twice }; return twice(21);"
    userPackage =
        [ ("bootstrapprobe/package.tersus", "")
        , ("bootstrapprobe/main.tersus", userMain)
        , ("bootstrapprobe/math/math.tersus", "fn twice(x: Int) -> Int ~ { return x + x; };")
        ]

warmStages :: IO TestResult
warmStages = do
    emitter <- Bootstrap.cachedSourceEmitter
    answer <- TersusParser.parseFileNative emptyDecls "return 42;"
    ir <- Bootstrap.tersusLlvm "return 42;"
    pure $ firstFailure [case emitter of Error e -> Just e; Ok _ -> Nothing,
        either Just (const Nothing) answer, case ir of Error e -> Just e; Ok _ -> Nothing]

warmSnapshotParserOverride :: IO TestResult
warmSnapshotParserOverride = withDirectory $ \home -> do
    seed <- seedBytes "parser" parserSeedSha256 parserSeedHash variable
    case seed of
        Error e -> pure (Just e)
        Ok bytes -> do
            let path = home </> "parser.ll"
                entry = home </> "main.tersus"
                capture = fmap (either Error (const (Ok ()))) $
                    Modules.captureSnapshot Modules.defaultLoadOptions entry Nothing
            writeFile entry "return 0;"
            B.writeFile path bytes
            modified <- getModificationTime path
            withSetting variable (Just path) $ do
                before <- capture
                B.writeFile path (B.cons 0 (B.drop 1 bytes))
                setModificationTime path modified
                corrupt <- capture
                removeFile path
                missing <- capture
                B.writeFile path bytes
                repaired <- capture
                pure $ firstFailure
                    [ testAssertEq before (Ok ())
                    , testAssertErrorContains "Parser tool failure:" corrupt
                    , testAssertErrorContains "does not match bootstrap/parser.sha256" corrupt
                    , testAssertErrorContains "Parser tool failure:" missing
                    , testAssertErrorContains "could not read it" missing
                    , testAssertEq repaired (Ok ())
                    ]
  where
    variable = "TERSUS_PARSER_SEED_FILE"

{-# NOINLINE coldReuseResults #-}
coldReuseResults :: MVar (Maybe (TestResult, TestResult, TestResult))
coldReuseResults = unsafePerformIO (newMVar Nothing)

coldAndReuse :: IO (TestResult, TestResult, TestResult)
coldAndReuse = modifyMVar coldReuseResults $ \saved -> case saved of
    Just results -> pure (saved, results)
    Nothing -> do
        home <- coldCacheHome
        results <- paired
            (worker "cold" home [("TERSUS_PARSER_BOOTSTRAP_PARTICIPANT", "A")])
            (worker "concurrent" home [("TERSUS_PARSER_BOOTSTRAP_PARTICIPANT", "B")]) $ \readFirst readSecond -> do
                first <- try readFirst :: IO (Either SomeException (ExitCode, String, String))
                cold <- workerResult "cold A" first
                second <- try readSecond :: IO (Either SomeException (ExitCode, String, String))
                peer <- workerResult "cold B" second
                names <- listDirectory (home </> "tersus")
                let identities outcome = case outcome of
                        Right (ExitSuccess, out, _) -> case [words (drop (length "[BOOT-KEYS] ") line)
                            | line <- lines out, "[BOOT-KEYS] " `isPrefixOf` line] of
                                [[e, p]] -> Ok (e, p)
                                _ -> Error "cold worker did not report its prepared executable identities"
                        _ -> Error "cold worker did not complete"
                    concurrent = firstFailure [cold, peer, case (identities first, identities second) of
                        (Error e, _) -> Just e
                        (_, Error e) -> Just e
                        (Ok a@(e, p), Ok b) -> testAssertEq a b <> testAssertTrue (all (`elem` names)
                            ["parser-seed-" ++ parserSeedHash, "emitter-" ++ e, "tersus-parser-" ++ p])]
                reused <- case cold of
                    Just e -> pure (Just ("cache reuse requires a successful cold worker: " ++ e))
                    Nothing -> do
                        outcome <- try (reuse home) :: IO (Either SomeException TestResult)
                        either synchronousFailure pure outcome
                pure (cold, reused, concurrent)
        pure (Just results, results)
  where
    workerResult label result = case result of
        Left ex -> synchronousFailure ex
        Right (ExitSuccess, out, _) -> reportWorkerTimings out >> pure Nothing
        Right (_, out, err) -> pure (Just (label ++ ": " ++ out ++ err))
    reuse home = do
        let cache = home </> "tersus"
        names <- sort <$> listDirectory cache
        before <- mapM (getModificationTime . (cache </>)) names
        second <- worker "reuse" home []
        afterNames <- sort <$> listDirectory cache
        after <- mapM (getModificationTime . (cache </>)) names
        pure $ case second of
            (ExitSuccess, _, _) -> testAssertEq (afterNames, after) (names, before)
            (_, out, err) -> Just (out ++ err)
    synchronousFailure ex = case fromException ex :: Maybe SomeAsyncException of
        Just _ -> throwIO ex
        Nothing -> pure (Just (displayException ex))

coldWorkerStages :: IO TestResult
coldWorkerStages = do
    result <- coldStages
    case result of
        Just e -> pure (Just e)
        Nothing -> warmStages

coldProcess :: IO TestResult
coldProcess = do
    mode <- lookupEnv "TERSUS_PARSER_BOOTSTRAP_WORKER"
    case mode of
        Just "cold" -> coldWorkerStages
        Just _ -> pure Nothing
        Nothing -> do
            (cold, _, _) <- coldAndReuse
            pure cold

cacheReuse :: IO TestResult
cacheReuse = do
    mode <- lookupEnv "TERSUS_PARSER_BOOTSTRAP_WORKER"
    case mode of
        Just "reuse" -> do
            warmed <- warmStages
            case warmed of
                Just e -> pure (Just e)
                Nothing -> warmSnapshotParserOverride
        Just "snapshot-authority" -> warmSnapshotParserOverride
        Just _ -> pure Nothing
        Nothing -> do
            (_, reused, _) <- coldAndReuse
            pure reused

concurrentCold :: IO TestResult
concurrentCold = do
    mode <- lookupEnv "TERSUS_PARSER_BOOTSTRAP_WORKER"
    case mode of
        Just "concurrent" -> coldWorkerStages
        Just _ -> pure Nothing
        Nothing -> do
            (_, _, concurrent) <- coldAndReuse
            pure concurrent

parserFixpoint :: IO TestResult
parserFixpoint = sharedPhase (\(_, _, z) -> z) parserFixpointRecipe

parserFixpointRecipe :: IO TestResult
parserFixpointRecipe = inPrimedWorker "fixpoint" [] $ do
    emitter <- Bootstrap.cachedSourceEmitter
    expected <- TersusParser.emitParserIr
    compiledInput <- Housekeeping.parserInput
    replies <- newIORef []
    let p0File decls source = case File.writeFileRequest decls source of
            Error e -> pure (Left (ParserSeed.failure e))
            Ok request -> do
                known <- readIORef replies
                case lookup request known of
                    Just answer -> pure answer
                    Nothing -> do
                        answer <- ParserSeed.parseFileNative decls source
                        case answer of
                            Right _ -> atomicModifyIORef' replies (\saved -> ((request, answer) : saved, ()))
                            Left _ -> pure ()
                        pure answer
        package = case Modules.loadFromEntry (resolverFromFiles toolPackageFiles) "lib/parser/parser.tersus" of
            Left e -> Error e
            Right (PackageResult pkg) -> Ok pkg
            Right _ -> Error "parser was not loaded as its current package"
    prepared <- case package of
        Ok pkg -> packageFileDecls p0File pkg
        Error e -> pure (Left e)
    case (emitter, expected, compiledInput, package, (,) <$> libraryDecls <*> prepared) of
        (Ok exe, Ok currentIr, Ok actualInput, Ok pkg, Right (decls, files)) -> do
            let samples = ["return 42;", "s = \"\955\128578\"; return size(s.bytes);", "enum E { A, B }; enum E { C }; return E::C;", "import app::geo as g { Point }; return 0;"]
                parity parsers = fmap firstFailure $ sequence $
                    [pairedWith True parsers declared source | (source, declared) <- files]
                        ++ [pairedWith False parsers (locating decls) source | source <- samples]
            current <- parity [p0File, TersusParser.parseFileNative]
            case current of
                Just e -> pure (Just ("P0/P1 prepared current files differ: " ++ e))
                Nothing -> case ownPackage pkg of
                    Error e -> pure (Just e)
                    Ok owned | owned /= actualInput -> pure (Just "P0/P1 current checking/lowering/MIR differs")
                    Ok owned -> do
                        regenerated <- Bootstrap.emitWith exe owned
                        case regenerated of
                            Error e -> pure (Just e)
                            Ok ir | encodeUtf8 ir /= encodeUtf8 currentIr -> pure (Just "regenerated current P1/P2 IR differs")
                            Ok ir -> withDirectory $ \home -> do
                                let two = home </> "parser-two"
                                built <- buildExecutable two ir
                                case built of
                                    Error e -> pure (Just e)
                                    Ok () -> fmap (fmap ("P1/P2 prepared current files differ: " ++)) (parity [TersusParser.parseFileNative, ParserSeed.parseFileWithTool (pure (Ok two))])
        (Error e, _, _, _, _) -> pure (Just e)
        (_, Error e, _, _, _) -> pure (Just e)
        (_, _, Error e, _, _) -> pure (Just e)
        (_, _, _, Error e, _) -> pure (Just e)
        (_, _, _, _, Left e) -> pure (Just e)
  where
    -- (written as the prepared input is, with the checked ownership facts of the program)
    ownPackage pkg = PackageCompile.compileModulesLinked (Modules.packageSnapshot pkg) `bindResult` \program ->
        Housekeeping.nativeProgram program `bindResult` insertOwnership `bindResult` writeOwnedProgram

overlapControls :: IO TestResult
overlapControls = do
    mode <- lookupEnv "TERSUS_PARSER_BOOTSTRAP_WORKER"
    case mode of
        Just _ -> pure Nothing
        Nothing -> do
            failures <- collectPhases (pure (Just "repair failure")) (ioError (userError "fixpoint failure"))
            firstHome <- newEmptyMVar
            secondHome <- newEmptyMVar
            let isolated own peer = withDirectory $ \home -> do
                    let marker = home </> "retained"
                    writeFile marker "kept"
                    putMVar own home
                    other <- readMVar peer
                    present <- doesFileExist marker
                    pure (firstFailure [testAssertTrue (home /= other), testAssertTrue present])
            isolation <- timeout 5000000 (collectPhases (isolated firstHome secondHome) (isolated secondHome firstHome))
            cancellation <- cancellationControl
            publication <- terminalPublicationControl
            sourceBoundary <- withParserBootstrapFixture "testParserBootstrap:2/2" False $
                try coldCacheHome :: IO (Either SomeException FilePath)
            pure $ firstFailure
                [ testAssertTrue (case sourceBoundary of Left _ -> True; Right _ -> False)
                , testAssertEq (fst failures) (Just "repair failure")
                , testAssertTrue (maybe False ("fixpoint failure" `isInfixOf`) (snd failures))
                , testAssertEq isolation (Just (Nothing, Nothing))
                , cancellation
                , publication
                , firstFailure [testAssertEq (bootstrapOverlapAllowed child jobs processors names marker) expected
                    | (child, jobs, processors, names, marker, expected) <-
                        [(False, 4, 4, ["testParserBootstrap:2/2"], False, True)
                        , (False, 1, 4, ["testParserBootstrap:2/2"], True, False)
                        , (False, 4, 1, ["testParserBootstrap:2/2"], False, False)
                        , (False, 4, 4, ["testParserBootstrap:1/2", "testParserBootstrap:2/2"], True, False)
                        , (False, 4, 4, ["testParserBootstrap:1/2"], True, False)
                        , (True, 1, 4, ["testParserBootstrap:1/2"], True, False)
                        , (False, 4, 4, ["testParserBootstrap", "testParser"], True, False)
                        , (True, 4, 4, ["testParserBootstrap:2/2"], False, False)
                        , (True, 1, 4, ["testParserBootstrap:2/2"], True, True)
                        , (True, 1, 4, ["testParserBootstrap:2/2"], False, False)]]
                ]

-- Fill the coalescing wake slot before terminal publication: neither terminal
-- callback may block, and both guaranteed outcomes remain independently readable.
terminalPublicationControl :: IO TestResult
terminalPublicationControl = do
    release <- newEmptyMVar
    let action = readMVar release >> pure Nothing
    result <- timeout 5000000 $ pairedResults action action $ \a b wake -> do
        putMVar wake ()
        putMVar release ()
        first <- readMVar a
        second <- readMVar b
        pure (either (Just . displayException) id first, either (Just . displayException) id second)
    pure (testAssertEq result (Just (Nothing, Nothing)))

cancellationControl :: IO TestResult
cancellationControl = firstFailure <$> mapM cancellationCase ["parent", "first", "second", "external-first", "external-second"]

cancellationCase :: String -> IO TestResult
cancellationCase trigger = do
    firstStarted <- newEmptyMVar
    secondStarted <- newEmptyMVar
    firstStopped <- newEmptyMVar
    secondStopped <- newEmptyMVar
    block <- newEmptyMVar
    completed <- newEmptyMVar
    firstThread <- newEmptyMVar
    secondThread <- newEmptyMVar
    let held name threadSlot started peer stopped = bracket_ (do
            thread <- myThreadId
            putMVar threadSlot thread
            putMVar started ()) (putMVar stopped ()) $ do
            _ <- readMVar peer
            if trigger == name then throwIO ThreadKilled else takeMVar block
        run = collectPhases (held "first" firstThread firstStarted secondStarted firstStopped) (held "second" secondThread secondStarted firstStarted secondStopped)
    bracket (forkFinally run (putMVar completed)) killThread $ \thread -> do
        ready <- timeout 5000000 (readMVar firstStarted >> readMVar secondStarted)
        case ready of
            Nothing -> pure (Just "paired phases did not both start")
            Just () -> do
                when (trigger == "parent") (killThread thread)
                when (trigger == "external-first") (readMVar firstThread >>= killThread)
                when (trigger == "external-second") (readMVar secondThread >>= killThread)
                cleaned <- timeout 5000000 (readMVar completed >>= \answer -> readMVar firstStopped >> readMVar secondStopped >> pure answer)
                pure $ case cleaned of
                    Just (Left ex) | Just _ <- (fromException ex :: Maybe SomeAsyncException) -> Nothing
                    _ -> Just (trigger ++ ": paired cancellation did not propagate after both phase cleanups")

bootstrapCase :: String -> IO TestResult -> Test
bootstrapCase name action = TestCase name $ do
    mode <- lookupEnv "TERSUS_PARSER_BOOTSTRAP_WORKER"
    case mode of
        Just _ -> action
        Nothing -> timed name $ do
            result <- action
            _ <- evaluate (forceTestResult result)
            pure result

parserBootstrapGroups :: [Test]
parserBootstrapGroups = case testParserBootstrap of
    TestList name tests ->
        [ TestList (name ++ ":" ++ show batch ++ "/2")
            [TestList name [test | (index, test) <- zip [0 :: Int ..] tests,
                (index `elem` [1, 2, 3, 5]) == (batch == 2)]]
        | batch <- [1 .. 2 :: Int]]
    _ -> error "parser bootstrap must retain its original test list"

testParserBootstrap :: Test
testParserBootstrap = TestList "testParserBootstrap"
    -- (each in a worker process with a cache home of its own, so they run side by side on the runner's processors)
    -- (the cold pair, the longest, starts first)
    [ TestParallel "isolated workers"
        [ TestList "genuine cold pair"
            [ bootstrapCase "cold process reaches P0 E1 P1 source and package" coldProcess
            , bootstrapCase "fresh processes reuse every bootstrap cache entry without writes" cacheReuse
            , bootstrapCase "concurrent empty-cache processes converge" concurrentCold
            ]
        , bootstrapCase "corrupt parser seed is an explicit tool failure" (failureCase "parser-corrupt" "bootstrap/parser.sha256")
        , bootstrapCase "missing parser override is an explicit tool failure" (failureCase "parser-missing" "verify the parser bootstrap seed")
        , bootstrapCase "interpreted parser still requires verified native P0" (failureCase "interpreted-corrupt" "bootstrap/parser.sha256")
        , bootstrapCase "no clang is an explicit P0 tool failure" (failureCase "clang-missing" "Could not run clang")
        , bootstrapCase "retired haskell backend is refused" (failureCase "haskell-refused" "expected native or interpreted")
        ]
    , bootstrapCase "default whole Pipeline refuses failed native bootstrap" (failureCase "emitter-corrupt" "bootstrap/emitter.sha256")
    , bootstrapCase "public emitter bootstrap failures repair before tool and library CAF initialization" emitterRetryStages
    , bootstrapCase "same-process transient failures repair without stale library or executable caches" retryStages
    , bootstrapCase "bootstrap fingerprints cover the complete compiler library manifest" bootstrapLibraryHash
    , bootstrapCase "P0 P1 current-source fixpoint regenerates identical IR and P2 behavior" parserFixpoint
    , bootstrapCase "isolated phase overlap retains failure attribution, private homes and cancellation" overlapControls
    ]
