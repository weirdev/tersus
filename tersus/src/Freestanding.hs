module Freestanding
    ( NativeTarget (..)
    , hostTarget
    , requireFreestandingTarget
    , freestandingRuntimeIr
    , freestandingRuntimeObject
    , buildFreestanding
    , buildFreestandingFor
    , runFreestanding
    , auditFreestandingBinary
    ) where

import Control.Exception (finally)
import Data.List (isInfixOf, isPrefixOf)
import System.Directory (doesFileExist, getTemporaryDirectory, removeFile, renameFile)
import System.Exit (ExitCode (..))
import System.FilePath ((</>))
import System.IO (hClose, hPutStr)
import System.Info (arch, os)
import System.Process (proc, waitForProcess, withCreateProcess)

import Bootstrap (cachedEmitter)
import CacheLock (openTempFileCloexec)
import Compile (lowerSourceNoPrelude)
import EmitterProvenance (emitterBuildInputs)
import Hash (fingerprint)
import MirHousekeeping (emitFusedWith)
import Native (cacheDirectory, runCommandWithInputFull)
import Pipeline (prepareForNative)
import PreludeSource (libPackageFiles)
import Utils (Result (..), bindResult)

-- Supported freestanding targets. Linux x86-64 is first; other targets fail closed until their
-- platform backend is implemented, preserving the portable C runtime for those targets.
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
            ++ "); other targets use the portable C runtime."
        )

-- Driver that references every runtime entry point in std::sys::runtime so normal MIR pruning keeps
-- the full freestanding runtime surface without pulling in List, Box, or String.
runtimeDriverSource :: String
runtimeDriverSource =
    unlines
        [ "import std::sys::io { rtInitArgs };"
        , "import std::sys::runtime {"
        , "    rtEntryStart, rtEntryFinish, rtSymOverflow,"
        , "    rtSymWriteByte, rtSymWriteError, rtSymReadByte,"
        , "    rtSymArgCount, rtSymArgByte,"
        , "    rtSymPathByte, rtSymFileLoad, rtSymFileByte, rtSymStoreByte, rtSymFileStore,"
        , "    rtSymBoxNew, rtSymBoxFree,"
        , "    rtSymAddrAlloc, rtSymAddrResize, rtSymAddrFree,"
        , "    rtSymMemCopy, rtSymMemSet"
        , "};"
        , "x = 0;"
        , "if x = 1 { d = rtEntryStart(0, 0); };"
        , "if x = 2 { d = rtEntryFinish(0); };"
        , "if x = 3 { d = rtInitArgs(0, 0); };"
        , "if x = 4 { d = rtSymOverflow(); };"
        , "if x = 5 { d = rtSymWriteByte(0); };"
        , "if x = 6 { d = rtSymWriteError(0); };"
        , "if x = 7 { d = rtSymReadByte(); };"
        , "if x = 8 { d = rtSymArgCount(); };"
        , "if x = 9 { d = rtSymArgByte(0, 0); };"
        , "if x = 10 { d = rtSymPathByte(0); };"
        , "if x = 11 { d = rtSymFileLoad(); };"
        , "if x = 12 { d = rtSymFileByte(0); };"
        , "if x = 13 { d = rtSymStoreByte(0); };"
        , "if x = 14 { d = rtSymFileStore(); };"
        , "if x = 15 { d = rtSymBoxNew(1); };"
        , "if x = 16 { d = rtSymBoxFree(0); };"
        , "if x = 17 { d = rtSymAddrAlloc(1, 1); };"
        , "if x = 18 { d = rtSymAddrResize(0, 1, 1); };"
        , "if x = 19 { d = rtSymAddrFree(0); };"
        , "if x = 20 { d = rtSymMemCopy(0, 0, 0); };"
        , "if x = 21 { d = rtSymMemSet(0, 0, 0); };"
        , "return 0;"
        ]

-- Build the LLVM IR of the freestanding Linux x86-64 runtime from lib/std/sys/*.tersus plus the
-- minimal _start entry and ABI forwarding thunks.
freestandingRuntimeIr :: Bool -> IO (Result String String)
freestandingRuntimeIr checked = case lowerSourceNoPrelude True True runtimeDriverSource `bindResult` prepareForNative of
    Error e -> pure (Error ("Freestanding runtime lowering failed: " ++ e))
    Ok lowered -> do
        emitted <- emitFusedWith cachedEmitter lowered
        pure $ case emitted of
            Error e -> Error ("Freestanding runtime emission failed: " ++ e)
            Ok ir -> Ok (assembleRuntimeIr checked ir)

assembleRuntimeIr :: Bool -> String -> String
assembleRuntimeIr checked emittedIr =
    let bodyLines = dropDeclarationsAndEntry (lines emittedIr)
        internalized = map internalizeDefine bodyLines
     in unlines (internalized ++ [""] ++ abiShimLines checked)

-- Strip the dummy @main and @tersus_main from the driver IR and omit extern declarations for the
-- @tersus_* symbols that this module itself defines in abiShimLines.
dropDeclarationsAndEntry :: [String] -> [String]
dropDeclarationsAndEntry = go False
  where
    go _ [] = []
    go True (l : ls)
        | l == "}" = go False ls
        | otherwise = go True ls
    go False (l : ls)
        | "define i32 @main(" `isPrefixOf` l || "define i64 @tersus_main(" `isPrefixOf` l || "define void @tersus_main(" `isPrefixOf` l =
            go True ls
        | "declare " `isPrefixOf` l && "@tersus_" `isInfixOf` l && not ("@tersus_overflow" `isInfixOf` l) =
            go False ls
        | "declare void @tersus_overflow()" `isPrefixOf` l =
            go False ls
        | otherwise = l : go False ls

-- Internalize all std::sys / std::word helper definitions inside the runtime object so user
-- programs that also import std::sys or std::word never hit duplicate-symbol link errors.
internalizeDefine :: String -> String
internalizeDefine line
    | "define internal " `isPrefixOf` line = line
    | "define " `isPrefixOf` line = "define internal " ++ drop 7 line
    | otherwise = line

abiShimLines :: Bool -> [String]
abiShimLines checked =
    [ "declare i32 @main(i32, ptr)"
    , ""
    , "define void @_start() naked noreturn {"
    , "entry:"
    , "    call void asm sideeffect \"movq %rsp, %rdi\\0Aandq $$-16, %rsp\\0Acall tersus_start_main\", \"\"()"
    , "    unreachable"
    , "}"
    , ""
    , "define void @tersus_start_main(i64 %sp) noreturn {"
    , "entry:"
    , "    %d0 = call i64 @\"fn.std$sys$runtime$rtEntryStart\"(i64 %sp, i64 " ++ (if checked then "1" else "0") ++ ")"
    , "    %rc32 = call i32 @main(i32 0, ptr null)"
    , "    %rc = sext i32 %rc32 to i64"
    , "    %d1 = call i64 @\"fn.std$sys$runtime$rtEntryFinish\"(i64 %rc)"
    , "    unreachable"
    , "}"
    , ""
    , "define void @tersus_init(i32 %argc, ptr %argv) {"
    , "entry:"
    , "    %has_argv = icmp ne ptr %argv, null"
    , "    br i1 %has_argv, label %init, label %done"
    , "init:"
    , "    %c = sext i32 %argc to i64"
    , "    %a = ptrtoint ptr %argv to i64"
    , "    %d = call i64 @\"fn.std$sys$io$rtInitArgs\"(i64 %c, i64 %a)"
    , "    br label %done"
    , "done:"
    , "    ret void"
    , "}"
    , ""
    , "define void @tersus_overflow() noreturn {"
    , "entry:"
    , "    %d = call i64 @\"fn.std$sys$runtime$rtSymOverflow\"()"
    , "    unreachable"
    , "}"
    , ""
    , "define i64 @tersus_writeByte(i64 %b) {"
    , "    %r = call i64 @\"fn.std$sys$runtime$rtSymWriteByte\"(i64 %b)"
    , "    ret i64 %r"
    , "}"
    , ""
    , "define i64 @tersus_writeError(i64 %b) {"
    , "    %r = call i64 @\"fn.std$sys$runtime$rtSymWriteError\"(i64 %b)"
    , "    ret i64 %r"
    , "}"
    , ""
    , "define i64 @tersus_readByte() {"
    , "    %r = call i64 @\"fn.std$sys$runtime$rtSymReadByte\"()"
    , "    ret i64 %r"
    , "}"
    , ""
    , "define i64 @tersus_argCount() {"
    , "    %r = call i64 @\"fn.std$sys$runtime$rtSymArgCount\"()"
    , "    ret i64 %r"
    , "}"
    , ""
    , "define i64 @tersus_argByte(i64 %i, i64 %j) {"
    , "    %r = call i64 @\"fn.std$sys$runtime$rtSymArgByte\"(i64 %i, i64 %j)"
    , "    ret i64 %r"
    , "}"
    , ""
    , "define i64 @tersus_pathByte(i64 %b) {"
    , "    %r = call i64 @\"fn.std$sys$runtime$rtSymPathByte\"(i64 %b)"
    , "    ret i64 %r"
    , "}"
    , ""
    , "define i64 @tersus_fileLoad() {"
    , "    %r = call i64 @\"fn.std$sys$runtime$rtSymFileLoad\"()"
    , "    ret i64 %r"
    , "}"
    , ""
    , "define i64 @tersus_fileByte(i64 %i) {"
    , "    %r = call i64 @\"fn.std$sys$runtime$rtSymFileByte\"(i64 %i)"
    , "    ret i64 %r"
    , "}"
    , ""
    , "define i64 @tersus_storeByte(i64 %b) {"
    , "    %r = call i64 @\"fn.std$sys$runtime$rtSymStoreByte\"(i64 %b)"
    , "    ret i64 %r"
    , "}"
    , ""
    , "define i64 @tersus_fileStore() {"
    , "    %r = call i64 @\"fn.std$sys$runtime$rtSymFileStore\"()"
    , "    ret i64 %r"
    , "}"
    , ""
    , "define ptr @tersus_box_new(i64 %bytes) {"
    , "    %a = call i64 @\"fn.std$sys$runtime$rtSymBoxNew\"(i64 %bytes)"
    , "    %p = inttoptr i64 %a to ptr"
    , "    ret ptr %p"
    , "}"
    , ""
    , "define void @tersus_box_free(ptr %p) {"
    , "    %a = ptrtoint ptr %p to i64"
    , "    %d = call i64 @\"fn.std$sys$runtime$rtSymBoxFree\"(i64 %a)"
    , "    ret void"
    , "}"
    , ""
    , "define i64 @tersus_addr_alloc(i64 %count, i64 %bytes) {"
    , "    %r = call i64 @\"fn.std$sys$runtime$rtSymAddrAlloc\"(i64 %count, i64 %bytes)"
    , "    ret i64 %r"
    , "}"
    , ""
    , "define i64 @tersus_addr_resize(i64 %addr, i64 %count, i64 %bytes) {"
    , "    %r = call i64 @\"fn.std$sys$runtime$rtSymAddrResize\"(i64 %addr, i64 %count, i64 %bytes)"
    , "    ret i64 %r"
    , "}"
    , ""
    , "define void @tersus_addr_free(i64 %addr) {"
    , "    %d = call i64 @\"fn.std$sys$runtime$rtSymAddrFree\"(i64 %addr)"
    , "    ret void"
    , "}"
    , ""
    , "define ptr @memcpy(ptr %dst, ptr %src, i64 %n) nobuiltin {"
    , "    %da = ptrtoint ptr %dst to i64"
    , "    %sa = ptrtoint ptr %src to i64"
    , "    %d = call i64 @\"fn.std$sys$runtime$rtSymMemCopy\"(i64 %da, i64 %sa, i64 %n)"
    , "    ret ptr %dst"
    , "}"
    , ""
    , "define ptr @memmove(ptr %dst, ptr %src, i64 %n) nobuiltin {"
    , "    %da = ptrtoint ptr %dst to i64"
    , "    %sa = ptrtoint ptr %src to i64"
    , "    %d = call i64 @\"fn.std$sys$runtime$rtSymMemCopy\"(i64 %da, i64 %sa, i64 %n)"
    , "    ret ptr %dst"
    , "}"
    , ""
    , "define ptr @memset(ptr %dst, i32 %c, i64 %n) nobuiltin {"
    , "    %da = ptrtoint ptr %dst to i64"
    , "    %ci = sext i32 %c to i64"
    , "    %d = call i64 @\"fn.std$sys$runtime$rtSymMemSet\"(i64 %da, i64 %ci, i64 %n)"
    , "    ret ptr %dst"
    , "}"
    ]

freestandingRuntimeObject :: Bool -> IO (Result FilePath String)
freestandingRuntimeObject checked = case requireFreestandingTarget hostTarget of
    Error e -> pure (Error e)
    Ok () -> do
        cache <- cacheDirectory
        case cache of
            Error e -> pure (Error e)
            Ok dir -> do
                let sysFiles = [text | (path, text) <- libPackageFiles, "std/sys/" `isPrefixOf` path || "std/word/" `isPrefixOf` path]
                    modeTag = if checked then "checked" else "fast"
                    key = fingerprint (modeTag : runtimeDriverSource : unlines (abiShimLines checked) : sysFiles ++ emitterBuildInputs)
                    object = dir </> ("tersus_freestanding_rt_" ++ modeTag ++ "_" ++ key ++ ".o")
                present <- doesFileExist object
                if present
                    then pure (Ok object)
                    else do
                        irRes <- freestandingRuntimeIr checked
                        case irRes of
                            Error e -> pure (Error e)
                            Ok rtIr -> do
                                tmp <- getTemporaryDirectory
                                rtFile <- writeTmp tmp "tersus_freestanding_rt.ll" rtIr
                                (partial, handle) <- openTempFileCloexec dir "tersus_freestanding_rt.tmp"
                                hClose handle
                                removeFile partial
                                (code, out, err) <-
                                    runCommandWithInputFull
                                        "clang"
                                        ["-O2", "-ffreestanding", "-fno-builtin", "-Wno-override-module", "-c", "-o", partial, rtFile]
                                        ""
                                        `finally` removeFile rtFile
                                case code of
                                    ExitSuccess -> renameFile partial object >> pure (Ok object)
                                    ExitFailure _ -> do
                                        exists <- doesFileExist partial
                                        if exists then removeFile partial else pure ()
                                        pure (Error ("clang freestanding runtime failed:\n" ++ out ++ err))

buildFreestanding :: Bool -> FilePath -> String -> IO (Result () String)
buildFreestanding = buildFreestandingFor hostTarget

runFreestanding :: Bool -> String -> [String] -> IO (Result ExitCode String)
runFreestanding checked ir args = do
    tmp <- getTemporaryDirectory
    (exe, handle) <- openTempFileCloexec tmp "tersus_freestanding_run"
    hClose handle
    removeIfPresent exe
    (do
        built <- buildFreestanding checked exe ir
        case built of
            Error e -> pure (Error e)
            Ok () -> Ok <$> withCreateProcess (proc exe args) (\_ _ _ ph -> waitForProcess ph))
        `finally` removeIfPresent exe

buildFreestandingFor :: NativeTarget -> Bool -> FilePath -> String -> IO (Result () String)
buildFreestandingFor target checked output ir = case requireFreestandingTarget target of
    Error e -> pure (Error e)
    Ok () -> do
        rtObj <- freestandingRuntimeObject checked
        case rtObj of
            Error e -> pure (Error e)
            Ok object -> do
                tmp <- getTemporaryDirectory
                irFile <- writeTmp tmp "tersus_prog.ll" ir
                objFile <- writeTmp tmp "tersus_prog.o" ""
                (do
                    (c1, o1, e1) <-
                        runCommandWithInputFull
                            "clang"
                            ["-O2", "-ffreestanding", "-fno-builtin", "-Wno-override-module", "-c", "-o", objFile, irFile]
                            ""
                    case c1 of
                        ExitFailure _ -> pure (Error ("clang freestanding compile failed:\n" ++ o1 ++ e1))
                        ExitSuccess -> do
                            (c2, o2, e2) <-
                                runCommandWithInputFull
                                    "clang"
                                    ["-nostdlib", "-static", "-o", output, objFile, object]
                                    ""
                            pure $ case c2 of
                                ExitSuccess -> Ok ()
                                ExitFailure _ -> Error ("clang freestanding link failed:\n" ++ o2 ++ e2))
                    `finally` (removeIfPresent irFile >> removeIfPresent objFile)

-- Verify that a linked freestanding ELF binary has no dynamic interpreter, no NEEDED shared
-- libraries, no undefined symbols, and no libc/CRT symbols.
auditFreestandingBinary :: FilePath -> IO (Result () String)
auditFreestandingBinary binary = do
    (c1, out1, err1) <- runCommandWithInputFull "readelf" ["-l", "-d", binary] ""
    case c1 of
        ExitFailure _ -> pure (Error ("readelf failed: " ++ out1 ++ err1))
        ExitSuccess -> do
            let badDyn =
                    [ l
                    | l <- lines out1
                    , "(NEEDED)" `isInfixOf` l || "INTERP" `isInfixOf` l
                    ]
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

writeTmp :: FilePath -> String -> String -> IO FilePath
writeTmp dir template contents = do
    (path, handle) <- openTempFileCloexec dir template
    hPutStr handle contents
    hClose handle
    pure path

removeIfPresent :: FilePath -> IO ()
removeIfPresent path = do
    exists <- doesFileExist path
    if exists then removeFile path else pure ()
