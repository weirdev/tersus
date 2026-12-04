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
    , buildFreestanding
    , buildFreestandingFor
    , runFreestanding
    , auditFreestandingBinary
    , NativeTarget (..)
    , hostTarget
    , requireFreestandingTarget
    , runtimeIdentity
    , runtimeSeedUrl
    , runtimeSeedHash
    , runtimeSeedFile
    , assetUrl
    , seedFile
    , readSeedText
    , verifySeedFile
    , runExecutable
    , runWithInput
    , runWithInputFull
    , runWithInputFullBytes
    , runCommandWithInputFull
    , runCommandWithInputBytes
    , raiseStack
    ) where

import Control.Concurrent (forkIOWithUnmask, killThread)
import Control.Concurrent.Chan (newChan, readChan, writeChan)
import Control.Concurrent.MVar (MVar, modifyMVar, modifyMVar_, newEmptyMVar, newMVar, putMVar, readMVar, takeMVar, withMVar)
import Control.Concurrent.QSem (QSem, newQSem, signalQSem, waitQSem)
import Control.Concurrent.QSemN (QSemN, newQSemN, signalQSemN, waitQSemN)
import Control.Exception (Exception (..), IOException, SomeException, bracket, bracketOnError, bracket_, evaluate, finally, mask, mask_, onException, throwIO, try)
import Control.Monad (forM, forM_, when)
import Data.Char (isHexDigit)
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
import System.Environment (lookupEnv)
import System.Posix.Signals (sigKILL, signalProcess, signalProcessGroup)
import System.Posix.Types (ProcessID)
import System.Posix.Process (getProcessID, getProcessGroupID, getProcessGroupIDOf)
import GHC.IO.Handle.Lock (LockMode (..), hLock)
import System.IO.Unsafe (unsafePerformIO)
import System.Info (arch, os)

import qualified Data.ByteString as B
import qualified Data.Map.Strict as Map
import System.Process (CmdSpec (..), CreateProcess (..), ProcessHandle, StdStream (..), cleanupProcess, createProcess, getPid, proc, waitForProcess)

import CacheLock (openLockHandle, openTempFileCloexec, withSpawnShared)
import Hash (fingerprint)
import EmitterProvenance (emitterBuildInputs)
import PreludeSource (runtimeSeedSha256)
import Utils

-- Supported native targets. Linux x86-64 is first; other targets fail closed until their
-- freestanding platform backend exists.
data NativeTarget
    = LinuxX86_64
    | OtherTarget String String
    deriving (Eq, Show)

hostTarget :: NativeTarget
hostTarget = case (os, arch) of
    ("linux", "x86_64") -> LinuxX86_64
    _ -> OtherTarget os arch

requireFreestandingTarget :: NativeTarget -> Result () String
requireFreestandingTarget LinuxX86_64 = Ok ()
requireFreestandingTarget (OtherTarget otherOs otherArch) =
    Error
        ( "Freestanding Tersus runtime currently supports linux-x86_64 only (got "
            ++ otherOs
            ++ "-"
            ++ otherArch
            ++ "); other targets are not supported on the freestanding runtime."
        )

assetUrl :: String -> String -> String
assetUrl name digest = "https://github.com/weirdev/tersus/releases/download/bootstrap-" ++ take 12 digest ++ "/" ++ name ++ ".ll"

runtimeSeedUrl :: String
runtimeSeedUrl = assetUrl "runtime" runtimeSeedSha256

runtimeIdentity :: String
runtimeIdentity =
    fingerprint
        [ runtimeSeedSha256
        , freestandingEntryShimIr False
        , freestandingEntryShimIr True
        , hostedEntryShimIr False
        , hostedEntryShimIr True
        ]

runtimeSeedHash :: String
runtimeSeedHash = fingerprint ([runtimeSeedSha256, runtimeIdentity] ++ emitterBuildInputs)

runtimeSeedFile :: IO (Result FilePath String)
runtimeSeedFile = seedFile "runtime" runtimeSeedSha256 runtimeSeedHash "TERSUS_RUNTIME_SEED_FILE"

freestandingEntryShimIr :: Bool -> String
freestandingEntryShimIr checked =
    unlines
        [ "declare void @tersus_freestanding_start(i64, i64) noreturn"
        , ""
        , "define void @_start() naked noreturn {"
        , "entry:"
        , "    call void asm sideeffect \"movq %rsp, %rdi\\0Aandq $$-16, %rsp\\0Acall tersus_entry_thunk\", \"\"()"
        , "    unreachable"
        , "}"
        , ""
        , "define void @tersus_entry_thunk(i64 %sp) noreturn {"
        , "entry:"
        , "    call void @tersus_freestanding_start(i64 %sp, i64 " ++ (if checked then "1" else "0") ++ ")"
        , "    unreachable"
        , "}"
        , ""
        , "define ptr @memcpy(ptr %dst, ptr %src, i64 %n) nobuiltin {"
        , "entry:"
        , "    %empty = icmp eq i64 %n, 0"
        , "    br i1 %empty, label %done, label %copy"
        , "copy:"
        , "    %r = call { ptr, ptr, i64 } asm sideeffect \"cld\\0Arep movsb\", \"={rdi},={rsi},={rcx},0,1,2,~{memory},~{dirflag},~{fpsr},~{flags}\"(ptr %dst, ptr %src, i64 %n)"
        , "    br label %done"
        , "done:"
        , "    ret ptr %dst"
        , "}"
        , ""
        , "define ptr @memmove(ptr %dst, ptr %src, i64 %n) nobuiltin {"
        , "entry:"
        , "    %empty = icmp eq i64 %n, 0"
        , "    %same = icmp eq ptr %dst, %src"
        , "    %skip = or i1 %empty, %same"
        , "    br i1 %skip, label %done, label %check"
        , "check:"
        , "    %di = ptrtoint ptr %dst to i64"
        , "    %si = ptrtoint ptr %src to i64"
        , "    %end = add i64 %si, %n"
        , "    %lt = icmp ult i64 %di, %si"
        , "    %ge = icmp uge i64 %di, %end"
        , "    %fwd = or i1 %lt, %ge"
        , "    br i1 %fwd, label %forward, label %backward"
        , "forward:"
        , "    %rf = call { ptr, ptr, i64 } asm sideeffect \"cld\\0Arep movsb\", \"={rdi},={rsi},={rcx},0,1,2,~{memory},~{dirflag},~{fpsr},~{flags}\"(ptr %dst, ptr %src, i64 %n)"
        , "    br label %done"
        , "backward:"
        , "    %last = sub i64 %n, 1"
        , "    %dlast = getelementptr i8, ptr %dst, i64 %last"
        , "    %slast = getelementptr i8, ptr %src, i64 %last"
        , "    %rb = call { ptr, ptr, i64 } asm sideeffect \"std\\0Arep movsb\\0Acld\", \"={rdi},={rsi},={rcx},0,1,2,~{memory},~{dirflag},~{fpsr},~{flags}\"(ptr %dlast, ptr %slast, i64 %n)"
        , "    br label %done"
        , "done:"
        , "    ret ptr %dst"
        , "}"
        , ""
        , "define ptr @memset(ptr %dst, i32 %c, i64 %n) nobuiltin {"
        , "entry:"
        , "    %empty = icmp eq i64 %n, 0"
        , "    br i1 %empty, label %done, label %fill"
        , "fill:"
        , "    %b = and i32 %c, 255"
        , "    %r = call { ptr, i64 } asm sideeffect \"cld\\0Arep stosb\", \"={rdi},={rcx},0,{eax},1,~{memory},~{dirflag},~{fpsr},~{flags}\"(ptr %dst, i32 %b, i64 %n)"
        , "    br label %done"
        , "done:"
        , "    ret ptr %dst"
        , "}"
        ]

hostedEntryShimIr :: Bool -> String
hostedEntryShimIr checked =
    unlines
        [ "declare void @tersus_hosted_ctor(i64)"
        , "declare void @tersus_hosted_dtor()"
        , ""
        , "define internal void @tersus_ffi_init() {"
        , "entry:"
        , "    call void @tersus_hosted_ctor(i64 " ++ (if checked then "1" else "0") ++ ")"
        , "    ret void"
        , "}"
        , ""
        , "@llvm.global_ctors = appending global [1 x { i32, ptr, ptr }] [{ i32, ptr, ptr } { i32 65535, ptr @tersus_ffi_init, ptr null }]"
        , "@llvm.global_dtors = appending global [1 x { i32, ptr, ptr }] [{ i32, ptr, ptr } { i32 65535, ptr @tersus_hosted_dtor, ptr null }]"
        ]

-- Detect explicit user `extern fn` declarations (anything declared outside @llvm.* and @tersus_*).
irUsesForeignExtern :: String -> Bool
irUsesForeignExtern ir = any isForeignDecl (lines ir)
  where
    isForeignDecl l = "declare " `isPrefixOf` l && not ("@llvm." `isInfixOf` l || "@tersus_" `isInfixOf` l)

-- Compiles LLVM IR and links it with the pinned freestanding Tersus runtime (zero C runtime / libc / CRT).
-- Programs declaring explicit foreign `extern fn` link against the host libc while keeping all @tersus_*
-- runtime services in pure-Tersus runtime.ll.
buildExecutable :: FilePath -> String -> IO (Result () String)
buildExecutable = buildExecutableWith []

buildExecutableWith :: [String] -> FilePath -> String -> IO (Result () String)
buildExecutableWith = buildWith hostTarget False "-O2"

buildExecutableFast :: [String] -> FilePath -> String -> IO (Result () String)
buildExecutableFast = buildWith hostTarget False "-O0"

buildFreestanding :: Bool -> FilePath -> String -> IO (Result () String)
buildFreestanding = buildFreestandingFor hostTarget

buildFreestandingFor :: NativeTarget -> Bool -> FilePath -> String -> IO (Result () String)
buildFreestandingFor target checked output ir =
    buildWith target True "-O2" (if checked then ["-DTERSUS_CHECK"] else []) output ir

runFreestanding :: Bool -> String -> [String] -> IO (Result ExitCode String)
runFreestanding checked ir args = do
    tmp <- getTemporaryDirectory
    exe <- writeTemporary tmp "tersus_freestanding_run" ""
    removeFile exe
    (do
        built <- buildFreestanding checked exe ir
        case built of
            Error e -> pure (Error e)
            Ok () -> do
                terminal <- hIsTerminalDevice stdin
                Ok <$> waitOwnedProcess (proc exe args){create_group = not terminal, delegate_ctlc = terminal})
        `finally` removeIfExists exe

{-# NOINLINE clangCompileSlotCapacity #-}
clangCompileSlotCapacity :: Int
clangCompileSlotCapacity = unsafePerformIO (max 1 <$> availableProcessors)

{-# NOINLINE clangCompileSlots #-}
clangCompileSlots :: QSemN
clangCompileSlots = unsafePerformIO (newQSemN clangCompileSlotCapacity)

withCompileSlots :: Int -> IO a -> IO a
withCompileSlots n =
    let k = max 1 (min clangCompileSlotCapacity n)
     in bracket_ (waitQSemN clangCompileSlots k) (signalQSemN clangCompileSlots k)

-- Each ThinLTO link runs --thinlto-jobs=N across all cores, so serialize links to avoid oversubscription.
{-# NOINLINE lldLinkSlot #-}
lldLinkSlot :: QSem
lldLinkSlot = unsafePerformIO (newQSem 1)

{-# NOINLINE hasLld #-}
hasLld :: Bool
hasLld = unsafePerformIO (isJust <$> findExecutable "ld.lld")

buildWith :: NativeTarget -> Bool -> String -> [String] -> FilePath -> String -> IO (Result () String)
buildWith target forceFreestanding opt flags output ir = case requireFreestandingTarget target of
    Error e -> pure (Error e)
    Ok () -> do
        let checked = "-DTERSUS_CHECK" `elem` flags
            hosted = not forceFreestanding && irUsesForeignExtern ir
            extraFlags = [f | f <- flags, f /= "-DTERSUS_CHECK", f /= "-DTERSUS_SYSTEM_MALLOC"]
        coreRes <- runtimeCoreObject
        case coreRes of
            Error e -> pure (Error e)
            Ok coreObj -> do
                shimRes <- entryShimObject hosted checked
                case shimRes of
                    Error e -> pure (Error e)
                    Ok shimObj -> do
                        procs <- availableProcessors
                        case (opt == "-O2", opt == "-O0", hasLld, procs > 1, not (null (drop 200000 ir))) of
                            (True, _, True, True, True) | Just chunks <- splitModuleIr (max 4 procs) ir ->
                                buildSplitThinLto procs hosted opt extraFlags coreObj shimObj output chunks
                            (_, True, True, True, True) | Just chunks <- splitModuleIr (max 4 procs) ir ->
                                buildSplitPlain procs hosted "-O0" extraFlags coreObj shimObj output chunks
                            _ -> buildSingle hosted opt extraFlags coreObj shimObj output ir

buildSingle :: Bool -> String -> [String] -> FilePath -> FilePath -> FilePath -> String -> IO (Result () String)
buildSingle hosted opt extraFlags coreObj shimObj output ir = do
    tmp <- getTemporaryDirectory
    irFile <- writeTemporary tmp "tersus.ll" ir
    progObj <- writeTemporary tmp "tersus.o" ""
    (do
        let compileFlags =
                [opt, "-ffreestanding", "-fno-builtin", "-Wno-override-module"]
                    ++ extraFlags
                    ++ ["-c", "-o", progObj, irFile]
        (c1, o1, e1) <- withCompileSlots 1
            (runCommandWithInputFull "clang" compileFlags "")
        case c1 of
            ExitFailure _ -> pure (Error ("clang failed:\n" ++ o1 ++ e1))
            ExitSuccess -> do
                let linkFlags =
                        if hosted
                            then ["-o", output, progObj, coreObj, shimObj]
                            else ["-nostdlib", "-static", "-o", output, progObj, coreObj, shimObj]
                (c2, o2, e2) <- withCompileSlots 1
                    (runCommandWithInputFull "clang" linkFlags "")
                pure $ case c2 of
                    ExitSuccess -> Ok ()
                    ExitFailure _ -> Error ("clang failed:\n" ++ o2 ++ e2))
        `finally` (removeIfExists irFile >> removeIfExists progObj)

-- Partition large Tersus-emitted LLVM IR modules into independent translation units and link with
-- ThinLTO (-flto=thin -fuse-ld=lld) so optimization and codegen run across all cores while preserving
-- cross-function inlining speed.
buildSplitThinLto :: Int -> Bool -> String -> [String] -> FilePath -> FilePath -> FilePath -> [String] -> IO (Result () String)
buildSplitThinLto procs hosted opt extraFlags coreObj shimObj output chunks = do
    tmp <- getTemporaryDirectory
    bracket
        (forM chunks $ \chunk -> do
            ll <- writeTemporary tmp "tersus_part.ll" chunk
            return (ll, ll ++ ".o"))
        (\pairs -> forM_ pairs $ \(ll, obj) -> removeIfPresent ll >> removeIfPresent obj)
        (\pairs -> do
            let compileOne (ll, obj) = withCompileSlots 1 $ do
                    let compileFlags = [opt, "-flto=thin", "-ffreestanding", "-fno-builtin", "-Wno-override-module"] ++ extraFlags ++ ["-c", ll, "-o", obj]
                    (code, out, err) <- runCommandWithInputFull "clang" compileFlags ""
                    return $ case code of
                        ExitSuccess -> Ok obj
                        ExitFailure _ -> Error ("clang failed:\n" ++ out ++ err)
            outcomes <- runConcurrently (max 1 procs) (map compileOne pairs)
            case [e | Error e <- outcomes] of
                e : _ -> return (Error e)
                [] -> do
                    let objects = [obj | Ok obj <- outcomes]
                        jobs = "-Wl,--thinlto-jobs=" ++ show (max 1 procs)
                        linkFlags =
                            ["-flto=thin", "-fuse-ld=lld", jobs, "-Wno-override-module"]
                                ++ extraFlags
                                ++ (if hosted then [] else ["-nostdlib", "-static"])
                                ++ ["-o", output]
                                ++ objects
                                ++ [coreObj, shimObj]
                    (code, out, err) <- bracket_ (waitQSem lldLinkSlot) (signalQSem lldLinkSlot) $
                        withCompileSlots (max 1 procs) $
                            runCommandWithInputFull "clang" linkFlags ""
                    return $ case code of
                        ExitSuccess -> Ok ()
                        ExitFailure _ -> Error ("clang failed:\n" ++ out ++ err))

-- Parallel unoptimized split compile + direct lld link (no ThinLTO pass) for fast test-probe builds.
buildSplitPlain :: Int -> Bool -> String -> [String] -> FilePath -> FilePath -> FilePath -> [String] -> IO (Result () String)
buildSplitPlain procs hosted opt extraFlags coreObj shimObj output chunks = do
    tmp <- getTemporaryDirectory
    bracket
        (forM chunks $ \chunk -> do
            ll <- writeTemporary tmp "tersus_fast_part.ll" chunk
            return (ll, ll ++ ".o"))
        (\pairs -> forM_ pairs $ \(ll, obj) -> removeIfPresent ll >> removeIfPresent obj)
        (\pairs -> do
            let compileOne (ll, obj) = withCompileSlots 1 $ do
                    let compileFlags = [opt, "-ffreestanding", "-fno-builtin", "-Wno-override-module"] ++ extraFlags ++ ["-c", ll, "-o", obj]
                    (code, out, err) <- runCommandWithInputFull "clang" compileFlags ""
                    return $ case code of
                        ExitSuccess -> Ok obj
                        ExitFailure _ -> Error ("clang failed:\n" ++ out ++ err)
            outcomes <- runConcurrently (max 1 procs) (map compileOne pairs)
            case [e | Error e <- outcomes] of
                e : _ -> return (Error e)
                [] -> do
                    let objects = [obj | Ok obj <- outcomes]
                        linkFlags =
                            ["-fuse-ld=lld", "-Wno-override-module"]
                                ++ extraFlags
                                ++ (if hosted then [] else ["-nostdlib", "-static"])
                                ++ ["-o", output]
                                ++ objects
                                ++ [coreObj, shimObj]
                    (code, out, err) <- withCompileSlots 1 $
                        runCommandWithInputFull "clang" linkFlags ""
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

runtimeCoreObject :: IO (Result FilePath String)
runtimeCoreObject = do
    cache <- cacheDirectory
    case cache of
        Error e -> pure (Error e)
        Ok dir -> do
            seedPathRes <- runtimeSeedFile
            case seedPathRes of
                Error e -> pure (Error e)
                Ok seedPath -> do
                    let object = dir </> ("tersus_rt_core_" ++ runtimeSeedHash ++ ".o")
                    present <- doesFileExist object
                    if present
                        then pure (Ok object)
                        else do
                            (partial, handle) <- openTempFileCloexec dir "tersus_rt_core.tmp"
                            hClose handle
                            removeFile partial
                            (code, out, err) <-
                                runCommandWithInputFull
                                    "clang"
                                    ["-O2", "-ffreestanding", "-fno-builtin", "-Wno-override-module", "-c", "-o", partial, seedPath]
                                    ""
                            case code of
                                ExitSuccess -> renameFile partial object >> pure (Ok object)
                                ExitFailure _ -> removeIfExists partial >> pure (Error ("clang failed:\n" ++ out ++ err))

entryShimObject :: Bool -> Bool -> IO (Result FilePath String)
entryShimObject hosted checked = do
    cache <- cacheDirectory
    case cache of
        Error e -> pure (Error e)
        Ok dir -> do
            let shimIr = if hosted then hostedEntryShimIr checked else freestandingEntryShimIr checked
                tag = (if hosted then "ffi_" else "fs_") ++ (if checked then "checked_" else "fast_")
                object = dir </> ("tersus_entry_" ++ tag ++ fingerprint (shimIr : emitterBuildInputs) ++ ".o")
            present <- doesFileExist object
            if present
                then pure (Ok object)
                else do
                    tmp <- getTemporaryDirectory
                    shimFile <- writeTemporary tmp "tersus_entry.ll" shimIr
                    (partial, handle) <- openTempFileCloexec dir "tersus_entry.tmp"
                    hClose handle
                    removeFile partial
                    (code, out, err) <-
                        runCommandWithInputFull
                            "clang"
                            ["-O2", "-ffreestanding", "-fno-builtin", "-Wno-override-module", "-c", "-o", partial, shimFile]
                            ""
                            `finally` removeIfExists shimFile
                    case code of
                        ExitSuccess -> renameFile partial object >> pure (Ok object)
                        ExitFailure _ -> removeIfExists partial >> pure (Error ("clang failed:\n" ++ out ++ err))

-- Verify that a freestanding ELF binary has no dynamic interpreter, no NEEDED shared libraries,
-- no undefined symbols, and no libc/CRT symbols.
auditFreestandingBinary :: FilePath -> IO (Result () String)
auditFreestandingBinary binary = do
    (c1, out1, err1) <- runCommandWithInputFull "readelf" ["-l", "-d", binary] ""
    case c1 of
        ExitFailure _ -> pure (Error ("readelf failed: " ++ out1 ++ err1))
        ExitSuccess -> do
            let badDyn = [l | l <- lines out1, "(NEEDED)" `isInfixOf` l || "INTERP" `isInfixOf` l]
            if not (null badDyn)
                then pure (Error ("Freestanding binary has dynamic dependencies:\n" ++ unlines badDyn))
                else do
                    (c2, out2, err2) <- runCommandWithInputFull "nm" ["-u", binary] ""
                    case c2 of
                        ExitFailure _ -> pure (Error ("nm -u failed: " ++ out2 ++ err2))
                        ExitSuccess ->
                            if not (null (words out2))
                                then pure (Error ("Freestanding binary has undefined symbols:\n" ++ out2))
                                else do
                                    (c3, out3, err3) <- runCommandWithInputFull "nm" [binary] ""
                                    case c3 of
                                        ExitFailure _ -> pure (Error ("nm failed: " ++ out3 ++ err3))
                                        ExitSuccess -> do
                                            let symNames = [last (words l) | l <- lines out3, not (null (words l))]
                                                forbidden = ["__libc_start_main", "malloc", "free", "realloc", "calloc", "printf", "fopen", "exit", "abort"]
                                                found = [s | s <- forbidden, s `elem` symNames]
                                            if not (null found)
                                                then pure (Error ("Freestanding binary links forbidden C runtime symbols: " ++ unwords found))
                                                else pure (Ok ())

-- Seed file lookup, download and SHA-256 verification (shared by runtime.ll, emitter.ll, parser.ll, frontend.ll).
seedFile :: String -> String -> String -> String -> IO (Result FilePath String)
seedFile name digest hash variable = do
    override <- lookupEnv variable
    case override of
        Just path -> verified path
        Nothing -> do
            local <- firstExisting ["bootstrap" </> name ++ ".ll", "tersus" </> "bootstrap" </> name ++ ".ll"]
            case local of
                Just path -> verified path
                Nothing -> cachedFile
  where
    verified path = mapResult (const path) <$> verifySeedFile name digest path
    firstExisting [] = pure Nothing
    firstExisting (path : rest) = do
        present <- doesFileExist path
        if present then pure (Just path) else firstExisting rest
    cachedFile = do
        cache <- cacheDirectory
        case cache of
            Error e -> pure (Error e)
            Ok dir -> do
                let path = dir </> ((if name == "emitter" then "seed-" else name ++ "-seed-") ++ hash ++ ".ll")
                present <- doesFileExist path
                if present
                    then verified path
                    else do
                        fetched <- downloadSeed name digest variable dir path
                        case fetched of
                            Error e -> pure (Error e)
                            Ok () -> verified path

downloadSeed :: String -> String -> String -> FilePath -> FilePath -> IO (Result () String)
downloadSeed name digest variable dir path = do
    (partial, handle) <- openTempFileCloexec dir (name ++ ".ll.tmp")
    hClose handle
    let url = assetUrl name digest
    outcome <- try (readProcessOutput (proc "curl" ["-fsSL", "-o", partial, url]) "") :: IO (Either IOException (ExitCode, String, String))
    case outcome of
        Left e -> removeIfExists partial >> pure (Error ("Could not run curl to fetch the " ++ name ++ " bootstrap seed from " ++ url ++ ": " ++ show e ++ ". Install curl, or set " ++ variable ++ " to a seed file."))
        Right (ExitFailure _, _, err) -> removeIfExists partial >> pure (Error ("Could not fetch the " ++ name ++ " bootstrap seed from " ++ url ++ ": " ++ err ++ "Set " ++ variable ++ " to a seed file to work without a network."))
        Right (ExitSuccess, _, _) -> do
            verified <- verifyFile name digest partial
            case verified of
                Error e -> removeIfExists partial >> pure (Error e)
                Ok () -> renameFile partial path >> pure (Ok ())

readSeedText :: String -> FilePath -> IO (Result String String)
readSeedText name path = do
    read' <- try (readBytes path) :: IO (Either IOException String)
    pure $ case read' of
        Left e -> Error ("Could not read the " ++ name ++ " bootstrap seed " ++ path ++ ": " ++ show e)
        Right text -> Ok text
  where
    readBytes p = do
        handle <- openFile p ReadMode
        hSetEncoding handle char8
        contents <- hGetContents handle
        _ <- evaluate (length contents)
        hClose handle
        pure contents

verifyFile :: String -> String -> FilePath -> IO (Result () String)
verifyFile name digest path = digestVerdict name digest path <$> sha256Of (`readProcessOutput` "") [path]

{-# NOINLINE verifiedSeeds #-}
verifiedSeeds :: MVar (Map.Map (String, FilePath) B.ByteString)
verifiedSeeds = unsafePerformIO (newMVar Map.empty)

verifySeedFile :: String -> String -> FilePath -> IO (Result () String)
verifySeedFile name digest path = do
    read' <- try (B.readFile path) :: IO (Either IOException B.ByteString)
    case read' of
        Left _ -> verifyFile name digest path
        Right bytes -> do
            known <- Map.lookup (digest, path) <$> readMVar verifiedSeeds
            if known == Just bytes
                then digestVerdict name digest path . fmap (const digest) <$> hash B.empty
                else do
                    checked <- digestVerdict name digest path <$> hash bytes
                    case checked of
                        Ok () -> modifyMVar_ verifiedSeeds (pure . Map.insert (digest, path) bytes)
                        Error _ -> pure ()
                    pure checked
  where
    hash bytes = sha256Of (`readProcessOutputBytes` bytes) []

sha256Of :: (CreateProcess -> IO (ExitCode, String, String)) -> [String] -> IO (Maybe String)
sha256Of run arguments = do
    outcome <- try (run (proc "sha256sum" arguments)) :: IO (Either IOException (ExitCode, String, String))
    case outcome of
        Right (ExitSuccess, out, _) -> pure (Just out)
        _ -> do
            fallback <- try (run (proc "shasum" (["-a", "256"] ++ arguments))) :: IO (Either IOException (ExitCode, String, String))
            pure $ case fallback of
                Right (ExitSuccess, out, _) -> Just out
                _ -> Nothing

digestVerdict :: String -> String -> FilePath -> Maybe String -> Result () String
digestVerdict name digest path bySum = case bySum of
    Nothing -> Error ("Could not run sha256sum or shasum to verify the " ++ name ++ " bootstrap seed " ++ path ++ ".")
    Just out
        | takeWhile (/= ' ') out == digest && length digest == 64 && all isHexDigit digest -> Ok ()
        | otherwise -> Error ("The " ++ name ++ " bootstrap seed " ++ path ++ " does not match bootstrap/" ++ name ++ ".sha256 (" ++ digest ++ "): got " ++ takeWhile (/= ' ') out ++ ". Refusing to build it.")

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

runCommandWithInputBytes :: FilePath -> [String] -> B.ByteString -> IO (ExitCode, String, String)
runCommandWithInputBytes exe args input = runProcessWithOutput (`B.hPut` input) readBytes "" exe (proc exe args)

-- Use the same file-backed transport without expanding bulk output into a String.
runWithInputFullBytes :: FilePath -> String -> IO (ExitCode, B.ByteString, String)
runWithInputFullBytes exe input = runProcessWithOutput (`hPutStr` input) B.readFile B.empty exe (proc exe [])

runProcessWithInputFull :: String -> CreateProcess -> String -> IO (ExitCode, String, String)
runProcessWithInputFull exe command input = runProcessWithOutput (`hPutStr` input) readBytes "" exe command

runProcessWithOutput :: (Handle -> IO ()) -> (FilePath -> IO a) -> a -> String -> CreateProcess -> IO (ExitCode, a, String)
runProcessWithOutput writeInput readOutput empty exe command = do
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
                writeInput inHandle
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
raiseStack = "ulimit -s unlimited 2>/dev/null || ulimit -s 65532 2>/dev/null; exec \"$0\" \"$@\""
