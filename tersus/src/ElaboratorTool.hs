-- The compiler's elaborators: executables of the elaborator written in Tersus (lib/elaborate), each answering one
-- request (ElaborateRequest) on its standard input with the response on its standard output.
module ElaboratorTool
    ( runElaborator
    , runElaboratorText
    , runElaboratorRaw
    , runElaboratorReading
    , nativeElaborator
    , frontendToolFailure
    , toolFailurePrefix
    , bootstrapElaborator
    , sourceElaborator
    , sourceElaboratorExecutable
    , frontendSources
    , noVerdict
    , Loader
    , runLoader
    , nativeLoader
    , bootstrapLoader
    , bootstrapLoaderFor
    , usesFrontendSeed
    , sourceLoader
    , closeAllWorkers
    ) where

import Control.Concurrent.MVar (MVar, modifyMVar, modifyMVar_, newMVar, readMVar)
import Control.Concurrent.QSem (QSem, newQSem, signalQSem, waitQSem)
import Control.Exception (IOException, SomeAsyncException, SomeException, bracketOnError, bracket_, finally, fromException, mask, mask_, onException, throwIO, try)
import qualified Data.ByteString.Char8 as B
import Data.IORef (IORef, atomicModifyIORef', newIORef, readIORef, writeIORef)
import Data.List (dropWhileEnd, isInfixOf)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import System.Environment (lookupEnv)
import System.Exit (ExitCode (..))
import System.IO (BufferMode (..), Handle, IOMode (ReadMode), hClose, hFlush, hPutStrLn, hSetBinaryMode, hSetBuffering, stderr, withBinaryFile)
import System.IO.Unsafe (unsafePerformIO)
import System.Posix.Files (FileStatus, deviceID, fileID, fileSize, getFileStatus, modificationTime, statusChangeTime)
import System.Posix.IO (FdOption (CloseOnExec), closeFd, createPipe, fdToHandle, setFdOption)
import System.Posix.Types (DeviceID, EpochTime, FileID, FileOffset)
import System.Process (CreateProcess (..), ProcessHandle, StdStream (..), proc, waitForProcess, withCreateProcess)
import System.Timeout (timeout)

import BuiltinTable (builtinTableText)
import ElaborateRequest
import {-# SOURCE #-} ElaboratorNative (frontendStage, productionTools)
import Hash (fingerprint)
import Native (availableProcessors, raiseStack, spawnShared, stopOwnedProcess, withPipeReader)
import PreludeSource (elaboratePackageFiles, frontendSeedSources)
import qualified ParserSeed
import Seed (cachedFrontendSeed, cachedParserSeed, cachedParserSeedWith, selectFrontendSeed)
import Utils

data Worker = Worker
    { wIn :: !Handle
    , wOut :: !Handle
    , wErr :: !Handle
    , wProc :: !ProcessHandle
    , wSeen :: !(IORef (Set.Set String))
    }

data ExePool = ExePool
    { epIdle :: !(MVar [Worker])
    , epSlots :: !QSem
    }

type ExeKey = (FilePath, DeviceID, FileID, EpochTime, EpochTime, FileOffset)

isNativeBinary :: FilePath -> IO Bool
isNativeBinary exe = do
    hdr <- try (withBinaryFile exe ReadMode (`B.hGet` 4)) :: IO (Either IOException B.ByteString)
    pure $ case hdr of
        Right bs -> bs == B.pack "\x7f\&ELF"
        Left _ -> False

executableKey :: FilePath -> IO (Maybe ExeKey)
executableKey exe = do
    status <- try (getFileStatus exe) :: IO (Either IOException FileStatus)
    case status of
        Right st | fileSize st >= 4096 -> do
            native <- isNativeBinary exe
            pure $ if native
                then Just (exe, deviceID st, fileID st, modificationTime st, statusChangeTime st, fileSize st)
                else Nothing
        _ -> pure Nothing

{-# NOINLINE workerPools #-}
workerPools :: MVar (Map.Map ExeKey ExePool)
workerPools = unsafePerformIO (newMVar Map.empty)

{-# NOINLINE workerSupport #-}
workerSupport :: MVar (Map.Map ExeKey Bool)
workerSupport = unsafePerformIO (newMVar Map.empty)

{-# NOINLINE logWorkerStats #-}
logWorkerStats :: Bool
logWorkerStats = unsafePerformIO ((== Just "1") <$> lookupEnv "TERSUS_WORKER_STATS")

-- (requests, spawns, blockHits, blockMisses, fallbacks)
{-# NOINLINE workerStats #-}
workerStats :: IORef (Int, Int, Int, Int, Int)
workerStats = unsafePerformIO (newIORef (0, 0, 0, 0, 0))

recordStat :: (Int, Int, Int, Int, Int) -> IO ()
recordStat (dr, ds, dh, dm, df)
    | not logWorkerStats = pure ()
    | otherwise = do
        (r, s, h, m, f) <- atomicModifyIORef' workerStats $ \(r0, s0, h0, m0, f0) ->
            let r1 = r0 + dr
                s1 = s0 + ds
                h1 = h0 + dh
                m1 = m0 + dm
                f1 = f0 + df
             in ((r1, s1, h1, m1, f1), (r1, s1, h1, m1, f1))
        if dr > 0 && (r == 1 || r `mod` 100 == 0)
            then hPutStrLn stderr ("[fe-worker] reqs=" ++ show r ++ " spawns=" ++ show s ++ " hits=" ++ show h ++ " misses=" ++ show m ++ " fallbacks=" ++ show f)
            else pure ()

getExePool :: ExeKey -> IO ExePool
getExePool key = modifyMVar workerPools $ \pools -> case Map.lookup key pools of
    Just pool -> pure (pools, pool)
    Nothing -> do
        procs <- availableProcessors
        idle <- newMVar []
        slots <- newQSem (max 1 procs)
        let pool = ExePool idle slots
        pure (Map.insert key pool pools, pool)

newCloexecPipe :: IO (Handle, Handle)
newCloexecPipe = mask_ $ do
    (rFd, wFd) <- createPipe
    setFdOption rFd CloseOnExec True `onException` (closeFd rFd >> closeFd wFd)
    setFdOption wFd CloseOnExec True `onException` (closeFd rFd >> closeFd wFd)
    rH <- fdToHandle rFd `onException` (closeFd rFd >> closeFd wFd)
    wH <- fdToHandle wFd `onException` (hClose rH >> closeFd wFd)
    hSetBinaryMode rH True
    hSetBinaryMode wH True
    pure (rH, wH)

closeQuietly :: Handle -> IO ()
closeQuietly h = do
    _ <- try (hClose h) :: IO (Either IOException ())
    pure ()

closeWorker :: Worker -> IO ()
closeWorker w = mask_ $ do
    closeQuietly (wIn w)
    closeQuietly (wOut w)
    closeQuietly (wErr w)
    _ <- try (stopOwnedProcess False (wProc w)) :: IO (Either SomeException ())
    pure ()

closeAllWorkers :: IO ()
closeAllWorkers = mask_ $ do
    pools <- modifyMVar workerPools $ \m -> pure (Map.empty, Map.elems m)
    mapM_ (\pool -> modifyMVar (epIdle pool) (\ws -> pure ([], ws)) >>= mapM_ closeWorker) pools

spawnWorker :: FilePath -> IO (Either String Worker)
spawnWorker exe = do
    outcome <- try $
        bracketOnError newCloexecPipe (\(r, w) -> closeQuietly r >> closeQuietly w) $ \(hInR, hInW) ->
            bracketOnError newCloexecPipe (\(r, w) -> closeQuietly r >> closeQuietly w) $ \(hOutR, hOutW) ->
                bracketOnError newCloexecPipe (\(r, w) -> closeQuietly r >> closeQuietly w) $ \(hErrR, hErrW) -> do
                    (_, _, _, ph) <-
                        spawnShared
                            (proc "/bin/sh" ["-c", raiseStack, exe, "worker"])
                                { std_in = UseHandle hInR
                                , std_out = UseHandle hOutW
                                , std_err = UseHandle hErrW
                                }
                    closeQuietly hInR
                    closeQuietly hOutW
                    closeQuietly hErrW
                    hSetBuffering hInW (BlockBuffering Nothing)
                    hSetBuffering hOutR (BlockBuffering Nothing)
                    seenRef <- newIORef Set.empty
                    let w = Worker hInW hOutR hErrR ph seenRef
                    ok <- (try (timeout 5000000 $ do
                        B.hPut hInW (B.pack "tersus-worker-hello 1\n")
                        hFlush hInW
                        line <- B.hGetLine hOutR
                        pure (line == B.pack "tersus-worker-ready 1")) :: IO (Either IOException (Maybe Bool))) `onException` closeWorker w
                    case ok of
                        Right (Just True) -> do
                            recordStat (0, 1, 0, 0, 0)
                            pure (Right w)
                        _ -> do
                            closeWorker w
                            pure (Left "worker mode not supported")
    case outcome :: Either SomeException (Either String Worker) of
        Right res -> pure res
        Left e -> case fromException e :: Maybe SomeAsyncException of
            Just _ -> throwIO e
            Nothing -> pure (Left (show e))

callWorker :: Worker -> B.ByteString -> IO (Either String [B.ByteString])
callWorker w payload = do
    wrote <- try (B.hPut (wIn w) payload >> hFlush (wIn w)) :: IO (Either IOException ())
    case wrote of
        Left e -> pure (Left ("write failed: " ++ show e))
        Right () -> readUntilMarker (wOut w) []
  where
    endOk = B.pack "tersus-worker-end 0"
    endErr = B.pack "tersus-worker-end 1"
    readUntilMarker hout acc = do
        mline <- try (B.hGetLine hout) :: IO (Either IOException B.ByteString)
        case mline of
            Left e -> pure (Left ("read failed: " ++ show e))
            Right line
                | line == endOk -> pure (Right (reverse acc))
                | line == endErr -> pure (Left "worker reported malformed request")
                | otherwise -> readUntilMarker hout (line : acc)

runViaWorker :: FilePath -> [WorkerPart] -> IO (Maybe [B.ByteString])
runViaWorker exe parts = do
    mKey <- executableKey exe
    case mKey of
        Nothing -> recordStat (0, 0, 0, 0, 1) >> pure Nothing
        Just key -> do
            supported <- Map.lookup key <$> readMVar workerSupport
            if supported == Just False
                then recordStat (0, 0, 0, 0, 1) >> pure Nothing
                else do
                    pool <- getExePool key
                    bracket_ (waitQSem (epSlots pool)) (signalQSem (epSlots pool)) $ mask $ \restore -> do
                        mIdle <- modifyMVar (epIdle pool) $ \ws -> case ws of
                            [] -> pure ([], Nothing)
                            w : rest -> pure (rest, Just w)
                        mWorker <- case mIdle of
                            Just w -> pure (Just w)
                            Nothing -> do
                                spawned <- restore (spawnWorker exe)
                                case spawned of
                                    Right w -> do
                                        modifyMVar_ workerSupport (pure . Map.insert key True)
                                        pure (Just w)
                                    Left _ -> do
                                        modifyMVar_ workerSupport (pure . Map.insert key False)
                                        recordStat (0, 0, 0, 0, 1)
                                        pure Nothing
                        case mWorker of
                            Nothing -> pure Nothing
                            Just w -> do
                                seen0 <- readIORef (wSeen w)
                                let (payload, seen1, hits, misses) = renderWorkerPayload seen0 parts
                                res <- restore (callWorker w payload) `onException` closeWorker w
                                case res of
                                    Right linesOut -> do
                                        if B.length payload > 2097152 || length linesOut > 20000
                                            then closeWorker w
                                            else do
                                                writeIORef (wSeen w) seen1
                                                modifyMVar_ (epIdle pool) (pure . (w :))
                                        recordStat (1, 0, hits, misses, 0)
                                        pure (Just linesOut)
                                    Left _ -> do
                                        closeWorker w
                                        recordStat (0, 0, 0, 0, 1)
                                        pure Nothing

runElaborator :: FilePath -> Request -> IO (Result Response String)
runElaborator exe rq
    | not (null (rqLibraries rq)) = singleShot
    | otherwise = do
        prepared <- prepareWorkerRequest rq
        case prepared of
            Error e -> pure (Error e)
            Ok parts -> do
                mOut <- runViaWorker exe parts
                case mOut of
                    Just ls -> pure (readResponseBytes ls `bindResult` transportMatches (rqProtocols rq /= Nothing))
                    Nothing -> singleShot
  where
    singleShot = case writeRequest rq of
        Error e -> pure (Error e)
        Ok text -> (`bindResult` transportMatches (rqProtocols rq /= Nothing)) <$> runElaboratorText exe text

runElaboratorText :: FilePath -> String -> IO (Result Response String)
runElaboratorText exe text = (`bindResult` readResponseBytes) <$> runElaboratorRaw exe text

-- The executable on the request, and the lines of its response
runElaboratorRaw :: FilePath -> String -> IO (Result [B.ByteString] String)
runElaboratorRaw = runElaboratorReading B.hGetContents

-- (the tests read the streams with readers that fail)
runElaboratorReading :: (Handle -> IO B.ByteString) -> FilePath -> String -> IO (Result [B.ByteString] String)
runElaboratorReading readStream exe text = do
    -- (the elaborator recurses over the nesting of expressions, deeper than a default stack allows for a deep one;
    -- the data is ASCII, so it is passed as bytes rather than through the locale's decoding of a String)
    (code, out, err) <- withCreateProcess (proc "/bin/sh" ["-c", raiseStack, exe]){std_in = CreatePipe, std_out = CreatePipe, std_err = CreatePipe} $
        \hin' hout' herr' ph -> case (hin', hout', herr') of
            (Just hin, Just hout, Just herr) -> do
                mapM_ (`hSetBinaryMode` True) [hin, hout, herr]
                withPipeReader ("reading the standard output of the elaborator " ++ exe) hout (readStream hout) $ \waitOut ->
                    withPipeReader ("reading the standard error of the elaborator " ++ exe) herr (readStream herr) $ \waitErr -> do
                        _ <- try (B.hPut hin (B.pack text) `finally` hClose hin) :: IO (Either IOException ())
                        out <- waitOut
                        err <- waitErr
                        code <- waitForProcess ph
                        pure (code, out, err)
            _ -> pure (ExitFailure 1, B.empty, B.pack "no pipes to the elaborator")
    pure $ case code of
        ExitSuccess
            | out == B.pack "1\n" && not (B.null err) -> Error (dropWhileEnd (== '\n') (take 400 (B.unpack err)))
            | otherwise -> Ok (B.lines out)
        ExitFailure n -> Error ("exit " ++ show n ++ ": " ++ take 400 (B.unpack err))

type Loader = LoadRequest -> LoadResponse

runLoader :: FilePath -> LoadRequest -> IO (Result LoadResponse String)
runLoader exe rq = do
    prepared <- prepareWorkerLoadRequest rq
    case prepared of
        Error e -> pure (Error e)
        Ok parts -> do
            mOut <- runViaWorker exe parts
            case mOut of
                Just ls -> pure (readLoadResponseBytes rq ls `bindResult` loadTransportMatches (lrProtocols rq /= Nothing))
                Nothing -> singleShot
  where
    singleShot = case writeLoadRequest rq of
        Error e -> pure (Error e)
        Ok text -> (`bindResult` (\ls -> readLoadResponseBytes rq ls `bindResult` loadTransportMatches (lrProtocols rq /= Nothing))) <$> runElaboratorRaw exe text

-- A load the executable cannot answer refuses it, with a reason that says the tool failed
{-# NOINLINE nativeLoader #-}
nativeLoader :: FilePath -> Loader
nativeLoader exe rq = unsafePerformIO (loaded <$> runLoader exe rq)

loaded :: Result LoadResponse String -> LoadResponse
loaded (Ok response) = response
loaded (Error e) = NotLoaded (toolFailurePrefix ++ e)

bootstrapLoader :: Loader
bootstrapLoader = withStageLoader (stageExecutable 0)

bootstrapLoaderFor :: FilePath -> Loader
bootstrapLoaderFor executable = withStageLoaderUsing (cachedParserSeedWith (pure selected)) (pure selected)
  where selected = Ok executable

-- (a program or package it loads is checked and validated next, with the tools made beforehand, side by side; a tool
-- that fails refuses the load in its own words)
{-# NOINLINE sourceLoader #-}
sourceLoader :: Loader
sourceLoader rq = case lrKind rq of
    LoadPackage -> unsafePerformIO $ do
        ready <- sourceTools
        pure $ case ready of
            Error e -> NotLoaded e
            Ok () -> withStageLoader (stageExecutable sourceStage) rq
    LoadGraph -> withStageLoader graphExecutable rq
  where
    graphExecutable
        | sourceStage == 0 = selectFrontendSeed
        | otherwise = stageExecutable sourceStage

usesFrontendSeed :: Bool
usesFrontendSeed = sourceStage == 0

{-# NOINLINE sourceToolsReady #-}
sourceToolsReady :: MVar Bool
sourceToolsReady = unsafePerformIO (newMVar False)

-- (once per process, and not kept when it fails)
sourceTools :: IO (Result () String)
sourceTools = modifyMVar sourceToolsReady $ \ready ->
    if ready then pure (True, Ok ()) else do
        reader <- cachedParserSeed
        made <- case reader of
            Error e -> pure (Error (ParserSeed.failure e))
            Ok _ -> productionTools
        pure (succeeded made, made)
  where
    succeeded (Ok ()) = True
    succeeded (Error _) = False

{-# NOINLINE withStageLoader #-}
withStageLoader :: IO (Result FilePath String) -> Loader
withStageLoader = withStageLoaderUsing cachedParserSeed

{-# NOINLINE withStageLoaderUsing #-}
withStageLoaderUsing :: IO (Result FilePath String) -> IO (Result FilePath String) -> Loader
withStageLoaderUsing parser selectExecutable rq = unsafePerformIO $ do
    -- (a request carries the builtin table, which P0 reads from lib/stdlib.tersus)
    reader <- parser
    case reader of
        Error e -> pure (NotLoaded (ParserSeed.failure e))
        Ok _ -> do
            exe <- selectExecutable
            case exe of
                Ok path -> loaded <$> runLoader path rq
                Error e -> pure (NotLoaded (toolFailurePrefix ++ e))

-- The executable as the compiler's elaborator. An answer it cannot give refuses the module, with a reason that says
-- the tool failed, rather than being taken for the program's fault or answered by another elaborator.
{-# NOINLINE nativeElaborator #-}
nativeElaborator :: FilePath -> Elaborator
nativeElaborator exe rq = unsafePerformIO (answered <$> runElaborator exe rq)

answered :: Result Response String -> Response
answered (Ok response) = response
answered (Error e) = Refused (toolFailurePrefix ++ e)

toolFailurePrefix :: String
toolFailurePrefix = "Elaborator tool failure: "

frontendToolFailure :: String -> Bool
frontendToolFailure = isInfixOf toolFailurePrefix

-- A refusal that says nothing about the program: the elaborator failed as a tool, or does not handle the program
noVerdict :: String -> Bool
noVerdict message = frontendToolFailure message || "does not handle this" `isInfixOf` message

-- The seed (F0) elaborates the compiler's own code: the host's programs, the compiler libraries and the List and Box
-- helper units, and the elaborator's later stages.
bootstrapElaborator :: Elaborator
bootstrapElaborator = withStage 0

-- The elaborator of the programs and modules the compiler is given: the seed while it was made from the elaborator's
-- sources as they are (testFrontendBootstrap requires that on master), otherwise the elaborator as it is now,
-- elaborated by the seed (stage 1, built once).
sourceElaborator :: Elaborator
sourceElaborator = withStage sourceStage

sourceStage :: Int
sourceStage = if frontendSources == Ok frontendSeedSources then 0 else 1

-- What the seed's behavior depends on besides its own IR: the elaborator's sources, the protocol, and the builtin
-- table every request carries
frontendSources :: Result String String
frontendSources = mapResult (\table -> fingerprint ([requestHeader, responseHeader, table] ++ concatMap (\(path, contents) -> [path, contents]) elaboratePackageFiles)) builtinTableText
  where

-- (the stage is looked up in the cache for each request, as the cache directory can change within a process)
{-# NOINLINE withStage #-}
withStage :: Int -> Elaborator
withStage n rq = unsafePerformIO $ do
    exe <- stageExecutable n
    case exe of
        Ok path -> runElaborator path rq >>= pure . answered
        Error e -> pure (Refused (toolFailurePrefix ++ e))

stageExecutable :: Int -> IO (Result FilePath String)
stageExecutable n = if n <= 0 then cachedFrontendSeed else mapResult fst <$> frontendStage n

sourceElaboratorExecutable :: IO (Result FilePath String)
sourceElaboratorExecutable = stageExecutable sourceStage
