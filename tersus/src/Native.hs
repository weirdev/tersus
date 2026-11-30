module Native
    ( cacheDirectory
    , cacheLock
    , cachedProgram
    , cachedProgramWithArtifacts
    , cachedProgramIfPresent
    , cachedProgramIfPresentWithArtifacts
    , stopOwnedProcess
    , spawnShared
    , withSpawnedProcess
    , readProcessOutput
    , readProcessOutputBytes
    , withPipeReader
    , ReaderFailure (..)
    , runProcessWithInputFull
    , validSignalTarget
    , parallelBuilds
    , availableProcessors
    , buildExecutable
    , buildExecutableWith
    , buildExecutableFast
    , runExecutable
    , runWithInput
    , runWithInputFull
    , runWithInputFullBytes
    , runCommandWithInputFull
    , raiseStack
    ) where

import Control.Concurrent (forkIOWithUnmask, killThread)
import Control.Concurrent.Chan (newChan, readChan, writeChan)
import Control.Concurrent.MVar (MVar, modifyMVar, newEmptyMVar, newMVar, putMVar, readMVar, takeMVar, withMVar)
import Control.Concurrent.QSem (QSem, newQSem, signalQSem, waitQSem)
import Control.Exception (Exception (..), IOException, SomeException, bracket, bracketOnError, bracket_, evaluate, finally, mask, mask_, onException, throwIO, try)
import Control.Monad (forM, forM_, when)
import Data.List (foldl', isInfixOf, isPrefixOf, isSuffixOf, sortOn)
import Data.Maybe (isJust)
import Data.Ord (Down (..))
import GHC.Clock (getMonotonicTime)
import GHC.Conc (getNumProcessors)
import GHC.IO.Encoding (char8)
import System.Directory (XdgDirectory (..), createDirectoryIfMissing, doesFileExist, findExecutable, getTemporaryDirectory, getXdgDirectory, removeFile, renameFile)
import System.Exit (ExitCode (..))
import System.FilePath ((</>))
import System.IO (Handle, IOMode (..), hClose, hGetContents, hIsTerminalDevice, hPutStr, hPutStrLn, hSetEncoding, openFile, stderr, stdin)
import System.IO.Error (ioeGetLocation, ioeSetLocation, isDoesNotExistError, isResourceVanishedError)
import System.Environment (getEnvironment)
import System.Posix.Signals (sigKILL, signalProcess, signalProcessGroup)
import System.Posix.Types (ProcessID)
import System.Posix.Process (getProcessID, getProcessGroupID, getProcessGroupIDOf)
import GHC.IO.Handle.Lock (LockMode (..), hLock)
import System.IO.Unsafe (unsafePerformIO)
import System.Info (os)

import qualified Data.ByteString as B
import qualified Data.Map.Strict as Map
import System.Process (CmdSpec (..), CreateProcess (..), ProcessHandle, StdStream (..), cleanupProcess, createProcess, getPid, proc, waitForProcess)

import CacheLock (openLockHandle, openTempFileCloexec, withSpawnShared)
import Hash (fingerprint)
import EmitterProvenance (emitterBuildInputs)
import LlvmRuntime (runtimeSource)
import Utils

-- Compiles LLVM IR (written by the emitter in Tersus, see Bootstrap) and the runtime to an executable with clang. The two sources are written to files with
-- names no other program has, in the temporary directory, and only those files are removed afterwards.
buildExecutable :: FilePath -> String -> IO (Result () String)
buildExecutable = buildExecutableWith []

-- With more flags for clang (the tests build with -DTERSUS_CHECK, which makes the runtime check its use of memory)
buildExecutableWith :: [String] -> FilePath -> String -> IO (Result () String)
buildExecutableWith = buildWith "-O2"

-- The same without optimizing: an executable that is built to be run once (a test) is made sooner, and does what it does as
-- slowly as it does; what the language defines (the overflow checks of the IR, the checks of the runtime) is the same.
buildExecutableFast :: [String] -> FilePath -> String -> IO (Result () String)
buildExecutableFast = buildWith "-O0"

{-# NOINLINE clangCompileSlots #-}
clangCompileSlots :: QSem
clangCompileSlots = unsafePerformIO (availableProcessors >>= newQSem . max 1)

-- Each ThinLTO link runs --thinlto-jobs=N across all cores, so serialize links to avoid oversubscription.
{-# NOINLINE lldLinkSlot #-}
lldLinkSlot :: QSem
lldLinkSlot = unsafePerformIO (newQSem 1)

{-# NOINLINE hasLld #-}
hasLld :: Bool
hasLld = unsafePerformIO (isJust <$> findExecutable "ld.lld")

buildWith :: String -> [String] -> FilePath -> String -> IO (Result () String)
buildWith opt flags output ir = do
    procs <- availableProcessors
    case (opt == "-O2", hasLld, procs > 1, not (null (drop 200000 ir))) of
        (True, True, True, True) | Just chunks <- splitModuleIr (max 4 procs) ir ->
            buildSplitThinLto procs opt flags output chunks
        _ -> buildSingle opt flags output ir

buildSingle :: String -> [String] -> FilePath -> String -> IO (Result () String)
buildSingle opt flags output ir = do
    tmp <- getTemporaryDirectory
    irFile <- writeTemporary tmp "tersus.ll" ir
    (do
        runtime <- runtimeObject flags
        case runtime of
            Error e -> return (Error e)
            Ok object -> do
                (code, out, err) <- bracket_ (waitQSem clangCompileSlots) (signalQSem clangCompileSlots)
                    (runCommandWithInputFull "clang" ([opt, "-Wno-override-module"] ++ flags ++ ["-o", output, irFile, object]) "")
                return $ case code of
                    ExitSuccess -> Ok ()
                    ExitFailure _ -> Error ("clang failed:\n" ++ out ++ err))
        `finally` removeIfPresent irFile

-- Partition large Tersus-emitted LLVM IR modules into independent translation units and link with
-- ThinLTO (-flto=thin -fuse-ld=lld) so optimization and codegen run across all cores while preserving
-- cross-function inlining speed.
buildSplitThinLto :: Int -> String -> [String] -> FilePath -> [String] -> IO (Result () String)
buildSplitThinLto procs opt flags output chunks = do
    runtime <- runtimeObject flags
    case runtime of
        Error e -> return (Error e)
        Ok object -> do
            tmp <- getTemporaryDirectory
            bracket
                (forM chunks $ \chunk -> do
                    ll <- writeTemporary tmp "tersus_part.ll" chunk
                    return (ll, ll ++ ".o"))
                (\pairs -> forM_ pairs $ \(ll, obj) -> removeIfPresent ll >> removeIfPresent obj)
                (\pairs -> do
                    let compileOne (ll, obj) = bracket_ (waitQSem clangCompileSlots) (signalQSem clangCompileSlots) $ do
                            (code, out, err) <- runCommandWithInputFull "clang" ([opt, "-flto=thin", "-Wno-override-module"] ++ flags ++ ["-c", ll, "-o", obj]) ""
                            return $ case code of
                                ExitSuccess -> Ok obj
                                ExitFailure _ -> Error ("clang failed:\n" ++ out ++ err)
                    outcomes <- runConcurrently (max 1 procs) (map compileOne pairs)
                    case [e | Error e <- outcomes] of
                        e : _ -> return (Error e)
                        [] -> do
                            let objects = [obj | Ok obj <- outcomes]
                                jobs = "-Wl,--thinlto-jobs=" ++ show (max 1 procs)
                            (code, out, err) <- bracket_ (waitQSem lldLinkSlot) (signalQSem lldLinkSlot)
                                (runCommandWithInputFull "clang" ([opt, "-flto=thin", "-fuse-ld=lld", jobs, "-Wno-override-module"] ++ flags ++ ["-o", output] ++ objects ++ [object]) "")
                            return $ case code of
                                ExitSuccess -> Ok ()
                                ExitFailure _ -> Error ("clang failed:\n" ++ out ++ err))

runConcurrently :: Int -> [IO a] -> IO [a]
runConcurrently limit actions = do
    queue <- newMVar (zip [0 :: Int ..] actions)
    results <- newMVar Map.empty
    let worker = do
            next <- modifyMVar queue $ \items -> case items of
                [] -> pure ([], Nothing)
                item : rest -> pure (rest, Just item)
            case next of
                Nothing -> pure ()
                Just (idx, action) -> do
                    val <- action
                    modifyMVar results (\m -> pure (Map.insert idx val m, ()))
                    worker
    doneVars <- forM [1 .. max 1 (min limit (length actions))] $ \_ -> do
        done <- newEmptyMVar
        tid <- forkIOWithUnmask $ \unmask -> do
            r <- try (unmask worker) :: IO (Either SomeException ())
            putMVar done r
        pure (tid, done)
    outcomes <- (forM doneVars (takeMVar . snd)) `onException` forM_ doneVars (killThread . fst)
    case [ex | Left ex <- outcomes] of
        ex : _ -> throwIO ex
        [] -> do
            m <- readMVar results
            pure [m Map.! idx | idx <- [0 .. length actions - 1]]

removeIfPresent :: FilePath -> IO ()
removeIfPresent path = do
    present <- doesFileExist path
    when present (removeFile path)

splitModuleIr :: Int -> String -> Maybe [String]
splitModuleIr maxChunks ir = do
    let (header, funcs) = partitionIr (lines ir)
    if length funcs < 16 || not (all isSafeHeaderLine header) || not (all (isSafeDefLine . head) funcs)
        then Nothing
        else Just (renderChunks (min maxChunks (length funcs)) header funcs)
  where
    partitionIr = go [] []
      where
        go hdr fns [] = (reverse hdr, reverse fns)
        go hdr fns (l : rest)
            | "define " `isPrefixOf` l =
                let (body, after) = break (== "}") rest
                 in case after of
                        "}" : more -> go hdr ((l : body ++ ["}"]) : fns) more
                        _ -> (["@invalid"], [])
            | otherwise = go (l : hdr) fns rest
    isSafeHeaderLine l
        | "@" `isPrefixOf` l = " = private constant " `isInfixOf` l || " = private unnamed_addr constant " `isInfixOf` l
        | otherwise = True
    isSafeDefLine l = ("define internal " `isPrefixOf` l || "define i32 @main(" `isPrefixOf` l) && " {" `isSuffixOf` l
    toHiddenDef l
        | "define internal " `isPrefixOf` l = "define hidden " ++ drop (length "define internal ") l
        | otherwise = l
    toDecl l =
        let sig = take (length l - 2) l
         in if "define internal " `isPrefixOf` sig
                then "declare hidden " ++ drop (length "define internal ") sig
                else "declare " ++ drop (length "define ") sig
    renderChunks k header funcs =
        let sorted = sortOn (Down . length) funcs
            buckets = foldl' place (replicate k (0 :: Int, [])) sorted
            place bs fn =
                let n = length fn
                    idx = snd (minimum [(sz, i) | (i, (sz, _)) <- zip [0 :: Int ..] bs])
                 in [if i == idx then (sz + n, fn : xs) else (sz, xs) | (i, (sz, xs)) <- zip [0 :: Int ..] bs]
            chunkFns = map (reverse . snd) buckets
            declsPerChunk = map (map (toDecl . head)) chunkFns
            headerText = unlines header
         in [ headerText
                ++ unlines (concat [ds | (j, ds) <- zip [0 :: Int ..] declsPerChunk, j /= i])
                ++ unlines (concat [toHiddenDef (head fn) : tail fn | fn <- fns])
            | (i, fns) <- zip [0 :: Int ..] chunkFns
            ]

-- The runtime compiled once for a set of flags, kept in the cache directory of the user under a name made of what it is made
-- of: the temporary directory is shared, and another user could put an object of their own at a name that can be worked out
-- from the runtime and the flags, which would then be linked into a program and run. A build that is cut short leaves its
-- object under another name, and one that is there is used as it is.
runtimeObject :: [String] -> IO (Result FilePath String)
runtimeObject flags = do
    cache <- cacheDirectory
    case cache of
        Error e -> return (Error e)
        Ok dir -> do
            let object = dir </> ("tersus_rt_" ++ fingerprint (runtimeSource : flags ++ emitterBuildInputs) ++ ".o")
            present <- doesFileExist object
            if present
                then return (Ok object)
                else do
                    tmp <- getTemporaryDirectory
                    runtimeFile <- writeTemporary tmp "tersus_rt.c" runtimeSource
                    (partial, handle) <- openTempFileCloexec dir "tersus_rt.tmp"
                    hClose handle
                    removeFile partial
                    (code, out, err) <- runCommandWithInputFull "clang" (["-O2", "-Wno-override-module"] ++ flags ++ ["-c", "-o", partial, runtimeFile]) "" `finally` removeFile runtimeFile
                    case code of
                        ExitSuccess -> renameFile partial object >> return (Ok object)
                        ExitFailure _ -> removeIfExists partial >> return (Error ("clang failed:\n" ++ out ++ err))

-- Where the runtime objects are kept: the cache directory of the user, as for the emitter (see Bootstrap). There is no
-- fallback to a shared directory such as /tmp, where another user could have put an object of their own under the name of
-- one of these, which would be linked into a program and run as this user.
cacheDirectory :: IO (Result FilePath String)
cacheDirectory = do
    cache <- getXdgDirectory XdgCache "tersus"
    made <- try (createDirectoryIfMissing True cache)
    pure $ case made of
        Right () -> Ok cache
        Left e -> Error ("Could not make the cache directory " ++ cache ++ " for the runtime: " ++ show (e :: IOException))

-- Removes a file that may not be there (a compiler that failed before it made its output)
removeIfExists :: FilePath -> IO ()
removeIfExists path = do
    _ <- try (removeFile path) :: IO (Either IOException ())
    return ()

-- Compiles the IR to an executable in the temporary directory, runs it with the input and output of this process, and removes it.
-- Ok holds the exit status of the program, and Error says that it could not be built.
runExecutable :: String -> [String] -> IO (Result ExitCode String)
runExecutable ir args = do
    tmp <- getTemporaryDirectory
    exe <- writeTemporary tmp "tersus_run" ""
    -- (the file only names a place: the linker makes the executable there)
    removeFile exe
    (do
        built <- buildExecutable exe ir
        case built of
            Error e -> return (Error e)
            Ok () -> do
                terminal <- hIsTerminalDevice stdin
                Ok <$> waitOwnedProcess (proc exe args){create_group = not terminal, delegate_ctlc = terminal})
        `finally` (try (removeFile exe) :: IO (Either IOException ()))

-- What the executable at the path writes for the input: its output, or its reason (on the standard error) for refusing it. The bytes are read as they are.
-- The input and the output go through files, not pipes: with the non-threaded runtime a thread that feeds a pipe is never run while the process is
-- waited on, so a program fed through pipes stops both ways (a thread per pipe does not help there, and callers may run programs at the same time either way).
runWithInput :: FilePath -> String -> IO (Result String String)
runWithInput exe input = do
    (code, out, err) <- runWithInputFull exe input
    pure $ case code of
        ExitSuccess
            | out == "1\n" && not (null err) -> Error (dropWhileEnd' (== '\n') (decodeUtf8 err))
            | otherwise -> Ok out
        ExitFailure _ -> Error (dropWhileEnd' (== '\n') (decodeUtf8 err))
  where
    dropWhileEnd' p = reverse . dropWhile p . reverse

-- The same with everything the executable did: its exit status, what it wrote, and what it wrote to the standard error. A program
-- written in Tersus says it refuses its input on the standard error and gives 1 as its value, which the runtime writes and still
-- exits with success, so a caller that has to tell a refusal from an answer reads those, not the status.
runWithInputFull :: FilePath -> String -> IO (ExitCode, String, String)
runWithInputFull exe = runCommandWithInputFull exe []

-- The same for an executable given arguments
runCommandWithInputFull :: FilePath -> [String] -> String -> IO (ExitCode, String, String)
runCommandWithInputFull exe args = runProcessWithInputFull exe (proc exe args)

-- Use the same file-backed transport without expanding bulk output into a String.
runWithInputFullBytes :: FilePath -> String -> IO (ExitCode, B.ByteString, String)
runWithInputFullBytes exe = runProcessWithOutput B.readFile B.empty exe (proc exe [])

runProcessWithInputFull :: String -> CreateProcess -> String -> IO (ExitCode, String, String)
runProcessWithInputFull = runProcessWithOutput readBytes ""

runProcessWithOutput :: (FilePath -> IO a) -> a -> String -> CreateProcess -> String -> IO (ExitCode, a, String)
runProcessWithOutput readOutput empty exe command input = do
    outcome <- tryIO run
    pure $ case outcome of
        Left e -> (ExitFailure 1, empty, "Could not run " ++ exe ++ ": " ++ show e)
        Right done -> done
  where
    tryIO :: IO b -> IO (Either IOException b)
    tryIO = try
    run = withTemporary "tersus-run-in.tmp" $ \(inPath, inHandle) ->
        withTemporary "tersus-run-out.tmp" $ \(outPath, outHandle) ->
            withTemporary "tersus-run-err.tmp" $ \(errPath, errHandle) -> do
                hSetEncoding inHandle char8
                hPutStr inHandle input
                hClose inHandle
                hSetEncoding outHandle char8
                hSetEncoding errHandle char8
                code <- bracket (openFile inPath ReadMode) hClose $ \readHandle -> do
                    hSetEncoding readHandle char8
                    waitOwnedProcess command{std_in = UseHandle readHandle, std_out = UseHandle outHandle,
                        std_err = UseHandle errHandle}
                hClose outHandle
                hClose errHandle
                out <- readOutput outPath
                err <- readBytes errPath
                pure (code, out, err)
    withTemporary name = bracket (getTemporaryDirectory >>= \dir -> openTempFileCloexec dir name) cleanupTemporary

readBytes :: FilePath -> IO String
readBytes path = bracket (openFile path ReadMode) hClose $ \handle -> do
    hSetEncoding handle char8
    contents <- hGetContents handle
    _ <- evaluate (length contents)
    pure contents

spawnShared :: CreateProcess -> IO (Maybe Handle, Maybe Handle, Maybe Handle, ProcessHandle)
spawnShared command = withSpawnShared (createProcess command)

withSpawnedProcess :: CreateProcess -> ((Maybe Handle, Maybe Handle, Maybe Handle, ProcessHandle) -> IO a) -> IO a
withSpawnedProcess command = bracket (spawnShared command) cleanupProcess

readProcessOutput :: CreateProcess -> String -> IO (ExitCode, String, String)
readProcessOutput command input = readProcessOutputWith command (`hPutStr` input)

readProcessOutputBytes :: CreateProcess -> B.ByteString -> IO (ExitCode, String, String)
readProcessOutputBytes command input = readProcessOutputWith command (`B.hPut` input)

readProcessOutputWith :: CreateProcess -> (Handle -> IO ()) -> IO (ExitCode, String, String)
readProcessOutputWith command write =
    withSpawnedProcess command{std_in = CreatePipe, std_out = CreatePipe, std_err = CreatePipe} $ \spawned ->
        case spawned of
            (Just toChild, Just fromChild, Just errors, process) -> do
                out <- hGetContents fromChild
                err <- hGetContents errors
                withPipeReader ("reading the standard output of " ++ program) fromChild (() <$ evaluate (length out)) $ \waitOut ->
                    withPipeReader ("reading the standard error of " ++ program) errors (() <$ evaluate (length err)) $ \waitErr -> do
                        wrote <- try (write toChild `finally` hClose toChild) :: IO (Either IOException ())
                        case wrote of
                            Left e | not (isResourceVanishedError e) -> throwIO e
                            _ -> pure ()
                        waitOut
                        waitErr
                hClose fromChild
                hClose errors
                code <- waitForProcess process
                pure (code, out, err)
            _ -> ioError (userError "the process did not give its pipes")
  where
    program = case cmdspec command of
        RawCommand exe _ -> exe
        ShellCommand line -> line

data ReaderFailure = ReaderFailure String SomeException

instance Show ReaderFailure where
    show (ReaderFailure what e) = what ++ " failed: " ++ displayException e

instance Exception ReaderFailure

-- The reader's thread leaves a result however it ends, so a wait never blocks on a reader that died (as they did under
-- GHC #21561). One that fails closes its pipe, so that a child still writing to it gets EPIPE rather than blocking,
-- and a wait on its other stream ends.
withPipeReader :: String -> Handle -> IO a -> (IO a -> IO b) -> IO b
withPipeReader what handle action use = do
    slot <- newEmptyMVar
    mask $ \restore -> do
        thread <- forkIOWithUnmask $ \unmask ->
            try (unmask action `onException` (try (hClose handle) :: IO (Either IOException ()))) >>= putMVar slot
        let joined = takeMVar slot >>= either (throwIO . readerFailure what) pure
        restore (use joined) `onException` killThread thread

-- (an IOException stays one, so that callers that handle a child's IO errors still do; anything else, an asynchronous
-- exception included, is wrapped, so that a waiter does not take the reader's death for its own cancellation)
readerFailure :: String -> SomeException -> SomeException
readerFailure what e = case fromException e of
    Just io -> toException (ioeSetLocation io (what ++ ": " ++ ioeGetLocation (io :: IOException)))
    Nothing -> toException (ReaderFailure what e)

waitOwnedProcess :: CreateProcess -> IO ExitCode
waitOwnedProcess command = mask $ \restore ->
    withSpawnedProcess command $ \(_, _, _, process) ->
        restore (waitForProcess process) `onException` stopOwnedProcess (create_group command) process

validSignalTarget :: ProcessID -> ProcessID -> ProcessID -> Bool
validSignalTarget own ownGroup target = target > 1 && target /= own && target /= ownGroup

stopOwnedProcess :: Bool -> ProcessHandle -> IO ()
stopOwnedProcess grouped process = mask_ $ do
    live <- getPid process
    case live of
        Nothing -> waitForProcess process >> pure ()
        Just child -> do
            own <- getProcessID
            ownGroup <- getProcessGroupID
            if not (validSignalTarget own ownGroup child)
                then ioError (userError "refusing an unsafe owned-process signal target")
                else do
                    group <- (if grouped then try (getProcessGroupIDOf child) else pure (Right ownGroup)) :: IO (Either IOException ProcessID)
                    let privateGroup = case group of Right actual -> grouped && actual == child && actual /= ownGroup; Left _ -> False
                    sent <- try (if privateGroup then signalProcessGroup sigKILL child else signalProcess sigKILL child) :: IO (Either IOException ())
                    case sent of
                        Left e | not (isDoesNotExistError e) -> throwIO e
                        _ -> pure ()
                    _ <- waitForProcess process
                    if grouped && not privateGroup
                        then ioError (userError "owned child did not retain its distinct process group")
                        else pure ()

cleanupTemporary :: (FilePath, Handle) -> IO ()
cleanupTemporary (path, handle) = do
    _ <- try (hClose handle) :: IO (Either IOException ())
    removeIfExists path

-- A new file named after the template, with its extension kept, that holds the text
writeTemporary :: FilePath -> String -> String -> IO FilePath
writeTemporary dir template text = bracketOnError (openTempFileCloexec dir template) cleanupTemporary $ \(path, handle) -> do
    hPutStr handle text
    hClose handle
    return path

-- Older GHCs count the machine's CPUs rather than the process's Linux affinity.
availableProcessors :: IO Int
availableProcessors
    | os /= "linux" = getNumProcessors
    | otherwise = do
        status <- try (do text <- readFile "/proc/self/status"; _ <- evaluate (length text); pure text) :: IO (Either IOException String)
        case status of
            Right text -> case [drop (length "Cpus_allowed_list:") row | row <- lines text, take (length "Cpus_allowed_list:") row == "Cpus_allowed_list:"] of
                [spec] -> case traverse range (commaParts (filter (`notElem` " \t\r\n") spec)) of
                    Just counts | sum counts > 0 -> pure (sum counts)
                    _ -> getNumProcessors
                _ -> getNumProcessors
            Left _ -> getNumProcessors
  where
    commaParts text = case break (== ',') text of
        (part, []) -> [part]
        (part, _ : rest) -> part : commaParts rest
    number text = case reads text of
        [(n, "")] | n >= 0 -> Just n
        _ -> Nothing
    range text = case break (== '-') text of
        (one, []) -> (const 1) <$> number one
        (low, _ : high) -> do
            a <- number low
            b <- number high
            if b >= a then Just (b - a + 1) else Nothing

-- The capability count stays as the RTS options set it: on GHC 8.10, raising it while another thread waits on a pipe
-- can kill that thread (GHC #21561).
parallelBuilds :: [IO a] -> IO [a]
parallelBuilds actions = do
    completed <- newChan
    let start [] = pure []
        start ((index, action) : rest) = do
            slot <- newEmptyMVar
            thread <- forkIOWithUnmask $ \unmask -> do
                result <- try (unmask action)
                putMVar slot result
                writeChan completed (index, result)
            others <- start rest `onException` stop [(thread, slot)]
            pure ((thread, slot) : others)
        stop running = do
            mapM_ (killThread . fst) running
            mapM_ (readMVar . snd) running
    bracket (start (zip [0 :: Int ..] actions)) stop $ \running -> do
        results <- forM running $ \_ -> do
            (index, result) <- readChan completed
            value <- either (\e -> throwIO (e :: SomeException)) pure result
            pure (index, value)
        pure (Map.elems (Map.fromList results))

-- A program in the cache, named for what it is made of: made by the action if it is not there. It is made under another name and moved, so that a build that is cut
-- short leaves nothing that looks like the program.
-- One build of a cached program at a time in this process: callers that reach a cold cache together (the cases of a
-- parallel test group) would otherwise each build it. A lock for each of them, since building one of them builds the
-- other first (the emitter is made by the seed).
{-# NOINLINE cacheLocks #-}
cacheLocks :: MVar (Map.Map String (MVar ()))
cacheLocks = unsafePerformIO (newMVar Map.empty)

cacheLock :: String -> IO (MVar ())
cacheLock key = modifyMVar cacheLocks $ \locks -> case Map.lookup key locks of
    Just lock -> pure (locks, lock)
    Nothing -> do
        lock <- newMVar ()
        pure (Map.insert key lock locks, lock)

withCachedProgram :: String -> String -> (FilePath -> FilePath -> IO (Result a String)) -> IO (Result a String)
withCachedProgram kind hash use = do
    lock <- cacheLock (kind ++ hash)
    withMVar lock $ \_ -> do
        cache <- cacheDirectory
        case cache of
            Error e -> pure (Error e)
            Ok dir -> do
                let exe = dir </> (kind ++ "-" ++ hash)
                -- Keep the lock file: unlinking it could give waiters different inodes.
                -- Handle locks belong to open descriptions, not the process: independent
                -- build threads must not trigger fcntl's process-level deadlock detection.
                bracket (openLockHandle (exe ++ ".lock")) hClose $ \handle -> do
                    hLock handle ExclusiveLock
                    use dir exe

cachedProgramIfPresent :: String -> String -> IO (Result (Maybe FilePath) String)
cachedProgramIfPresent = cachedProgramIfPresentWithArtifacts []

cachedProgramIfPresentWithArtifacts :: [String] -> String -> String -> IO (Result (Maybe FilePath) String)
cachedProgramIfPresentWithArtifacts artifacts kind hash = withCachedProgram kind hash $ \_ exe -> do
    present <- and <$> mapM doesFileExist (exe : map (exe ++) artifacts)
    pure (Ok (if present then Just exe else Nothing))

cachedProgram :: String -> String -> String -> (FilePath -> IO (Result () String)) -> IO (Result FilePath String)
cachedProgram = cachedProgramWithArtifacts []

cachedProgramWithArtifacts :: [String] -> String -> String -> String -> (FilePath -> IO (Result () String)) -> IO (Result FilePath String)
cachedProgramWithArtifacts artifacts kind hash what build = withCachedProgram kind hash $ \dir exe -> do
    present <- and <$> mapM doesFileExist (exe : map (exe ++) artifacts)
    if present
        then pure (Ok exe)
        else do
            removeIfExists exe
            hPutStrLn stderr ("Building " ++ what ++ " (once, it is kept in the cache)...")
            (partial, handle) <- openTempFileCloexec dir (kind ++ ".tmp")
            hClose handle
            removeFile partial
            started <- getMonotonicTime
            (do
                built <- build partial
                case built of
                    Error e -> pure (Error e)
                    Ok () -> do
                        ready <- and <$> mapM doesFileExist (map (exe ++) artifacts)
                        if ready
                            then do
                                renameFile partial exe
                                finished <- getMonotonicTime
                                hPutStrLn stderr ("Built " ++ what ++ " in " ++ show (round (finished - started) :: Int) ++ "s")
                                pure (Ok exe)
                            else pure (Error "cached program did not publish its required artifacts"))
                `finally` removeIfExists partial

-- Run $0 with the largest stack the system allows (macOS caps it at 64 MB): the validator and the elaborator
-- written in Tersus recurse over the nesting of what they read
raiseStack :: String
raiseStack = "ulimit -s unlimited 2>/dev/null || ulimit -s 65532 2>/dev/null; exec \"$0\""
