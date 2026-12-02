-- Phase 6: machine/kernel ABI intrinsics, std::sys zero-container modules, raw-page/fixed allocators,
-- freestanding Linux x86-64 ELF linkage, target-matrix gating, and Checked raw-page memory checks.
module TestFreestanding (testFreestanding) where

import Control.Exception (bracket, finally)
import Data.List (isInfixOf)
import System.Directory (createDirectoryIfMissing, doesFileExist, getTemporaryDirectory, removeDirectoryRecursive, removeFile)
import System.Environment (lookupEnv, setEnv, unsetEnv)
import System.Exit (ExitCode (..))
import System.FilePath ((</>))
import System.IO (hClose)
import System.Process (CreateProcess (..), proc, readCreateProcessWithExitCode)

import Bootstrap (cachedEmitter, cachedSeed, tersusLlvm)
import CacheLock (openTempFileCloexec)
import Cli (Command (..), RuntimeMode (..), parseCliOptions, runSource)
import Compile (lowerSourceNoPrelude)
import Freestanding
    ( NativeTarget (..)
    , auditFreestandingBinary
    , buildFreestanding
    , buildFreestandingFor
    , freestandingRuntimeIr
    , hostTarget
    , requireFreestandingTarget
    )
import MirHousekeeping (cachedParser, emitFusedWith)
import Native (readSeedText, runCommandWithInputFull, runtimeSeedFile)
import Pipeline (prepareForNative)
import Seed (cachedFrontendSeed, cachedParserSeed)
import TestHarness
import Utils (Result (..), bindResult)

compileNoPreludeLlvm :: String -> IO (Result String String)
compileNoPreludeLlvm src = case lowerSourceNoPrelude True True src `bindResult` prepareForNative of
    Error e -> pure (Error e)
    Ok lowered -> emitFusedWith cachedEmitter lowered

withTempBinary :: (FilePath -> IO (Maybe String)) -> IO (Maybe String)
withTempBinary action = do
    tmp <- getTemporaryDirectory
    (path, handle) <- openTempFileCloexec tmp "tersus_fs_test"
    hClose handle
    removeIfPresent path
    action path `finally` removeIfPresent path

removeIfPresent :: FilePath -> IO ()
removeIfPresent p = do
    e <- doesFileExist p
    if e then removeFile p else pure ()

onlyOnLinuxX86_64 :: IO (Maybe String) -> IO (Maybe String)
onlyOnLinuxX86_64 body = case hostTarget of
    LinuxX86_64 -> body
    OtherTarget _ _ -> pure Nothing

expectFreestanding :: Bool -> Bool -> String -> [String] -> String -> (ExitCode -> String -> String -> Maybe String) -> IO (Maybe String)
expectFreestanding noPrelude checked src args stdinData check = onlyOnLinuxX86_64 $ do
    irRes <- if noPrelude then compileNoPreludeLlvm src else tersusLlvm src
    case irRes of
        Error e -> pure (Just ("IR emission failed: " ++ e))
        Ok ir -> withTempBinary $ \bin -> do
            built <- buildFreestanding checked bin ir
            case built of
                Error e -> pure (Just ("freestanding build failed: " ++ e))
                Ok () -> do
                    audited <- auditFreestandingBinary bin
                    case audited of
                        Error e -> pure (Just ("dependency audit failed: " ++ e))
                        Ok () -> do
                            (code, out, err) <- runCommandWithInputFull bin args stdinData
                            pure (check code out err)

testFreestanding :: Test
testFreestanding =
    TestList
        "testFreestanding"
        [ TestList
            "target matrix and CLI flags"
            [ testCase "linux-x86_64 is accepted and non-Linux targets fail closed" $
                testAssertTrue
                    ( requireFreestandingTarget LinuxX86_64 == Ok ()
                        && case requireFreestandingTarget (OtherTarget "darwin" "aarch64") of Error _ -> True; Ok () -> False
                        && case requireFreestandingTarget (OtherTarget "mingw32" "x86_64") of Error _ -> True; Ok () -> False
                    )
            , TestCase "buildFreestandingFor rejects non-Linux targets without touching disk" $ do
                res <- buildFreestandingFor (OtherTarget "darwin" "aarch64") False "/nonexistent/out" ""
                pure $ case res of
                    Error msg | "linux-x86_64 only" `isInfixOf` msg -> Nothing
                    other -> Just ("expected fail-closed non-Linux error, got: " ++ show other)
            , testCase "CLI parses --freestanding and --freestanding-checked and rejects duplicates" $
                testAssertTrue
                    ( case parseCliOptions ["run", "a.tersus"] of Just (PortableRuntime, _, ["run", "a.tersus"]) -> True; _ -> False
                        && case parseCliOptions ["--freestanding", "build", "a.tersus", "-o", "a"] of Just (FreestandingRuntime False, _, ["build", "a.tersus", "-o", "a"]) -> True; _ -> False
                        && case parseCliOptions ["--freestanding-checked", "--no-prelude", "run", "a.tersus"] of Just (FreestandingRuntime True, _, ["run", "a.tersus"]) -> True; _ -> False
                        && parseCliOptions ["--freestanding", "--freestanding-checked", "run", "a.tersus"] == Nothing
                    )
            ]
        , TestList
            "machine and kernel ABI intrinsics"
            [ testCase "bitwise intrinsics evaluate cleanly in MirEval with range proofs" $
                testAssertEq
                    (runSource Interpret "a = intrinsic::bitXor(intrinsic::bitOr(intrinsic::shl(14, 8), 131), 0); b = intrinsic::bitAnd(a, 255); c = intrinsic::lshr(0 - 1, 60); return a + toInt(toByte(b)) + c;")
                    (Ok "3861")
            , testCase "shift count >= 64 is rejected by the validator" $
                case runSource Check "return intrinsic::shl(1, 64);" of
                    Error _ -> Nothing
                    Ok _ -> Just "expected validation failure for shift count 64"
            , testCase "negative shift count is rejected by the validator" $
                case runSource Check "return intrinsic::lshr(1, 0 - 1);" of
                    Error _ -> Nothing
                    Ok _ -> Just "expected validation failure for negative shift count"
            , testCase "effectful kernel intrinsics are rejected in proofs" $
                case runSource Check "fn f() -> Int [{ }] [{ affirm intrinsic::syscall0(39) > 0; }] { return 1; }; return f();" of
                    Error e | "effectful intrinsic" `isInfixOf` e -> Nothing
                    other -> Just ("expected effectful intrinsic proof refusal, got: " ++ show other)
            , testCase "syscalls and raw-memory intrinsics fail closed in MirEval" $
                testAssertTrue
                    ( case runSource Interpret "return intrinsic::syscall0(39);" of Error _ -> True; Ok _ -> False
                        && case runSource Interpret "return intrinsic::runtimeState();" of Error _ -> True; Ok _ -> False
                        && case runSource Interpret "return intrinsic::rawLoadInt(0);" of Error _ -> True; Ok _ -> False
                    )
            ]
        , TestList
            "freestanding Linux x86-64 runtime, allocators and OS services"
            [ TestCase "ordinary program with List, Box, String, HashMap, args, stdin, stdout runs under System and Checked with zero libc/CRT" $ do
                let src =
                        unlines
                            [ "xs = [10, 20, 30];"
                            , "xs = push(xs, 40);"
                            , "b = Box::new(size(xs));"
                            , "m = HashMap::new();"
                            , "m = m.insert(\"alpha\", Box::unbox(b));"
                            , "v = m.lookup(\"alpha\", 0);"
                            , "n = argCount();"
                            , "c = if n > 0 { argByte(0, 0) } else { 0 };"
                            , "ib = readByte();"
                            , "d1 = writeByte(toByte(if c >= 0 && c < 256 { c } else { 63 }));"
                            , "d2 = writeByte(toByte(if ib >= 0 && ib < 256 { ib } else { 63 }));"
                            , "d3 = writeByte(toByte(10));"
                            , "return v * 10 + n;"
                            ]
                    check code out err =
                        if code == ExitSuccess && out == "hZ\n41\n" && null err
                            then Nothing
                            else Just ("unexpected result: " ++ show (code, out, err))
                r1 <- expectFreestanding False False src ["hello"] "Z" check
                case r1 of
                    Just e -> pure (Just ("System mode: " ++ e))
                    Nothing -> expectFreestanding False True src ["hello"] "Z" check
            , TestCase "System, Arena, Fixed allocators and overflow-checked sizing work freestanding" $ do
                let src =
                        unlines
                            [ "import std::word { toByte, toInt };"
                            , "import std::sys::mem { checkedSlotBytes, alignUp, memSet };"
                            , "import std::sys::linux { pageAlloc, pageFree };"
                            , "import std::sys::alloc { systemAlloc, systemResize, systemFree, arenaNew, arenaTryAlloc, arenaFree, arenaTryResize, arenaReset, arenaDestroy, fixedNew, fixedTryAlloc, fixedRemaining, fixedReset };"
                            , "ov = checkedSlotBytes(1000000000000, 1000000000000);"
                            , "neg = checkedSlotBytes(0 - 1, 8);"
                            , "z = checkedSlotBytes(0, 8);"
                            , "okOv = ov = 0 - 1 && neg = 0 - 1 && z = 1 && alignUp(17, 16) = 32;"
                            , "p1 = systemAlloc(24);"
                            , "d0 = memSet(p1, toByte(66), 24);"
                            , "p2 = systemAlloc(24);"
                            , "d1 = systemFree(p2);"
                            , "p3 = systemAlloc(24);"
                            , "p1 = systemResize(p1, 2048);"
                            , "okSys = p3 = p2 && toInt(intrinsic::rawLoadByte(p1)) = 66 && toInt(intrinsic::rawLoadByte(p1 + 23)) = 66;"
                            , "d2 = systemFree(p1);"
                            , "d3 = systemFree(p3);"
                            , "a = arenaNew(4096);"
                            , "a1 = arenaTryAlloc(&mut a, 32);"
                            , "a2 = arenaTryAlloc(&mut a, 32);"
                            , "d4 = arenaFree(&mut a, a2);"
                            , "a3 = arenaTryAlloc(&mut a, 32);"
                            , "a4 = arenaTryResize(&mut a, a3, 32, 64);"
                            , "okArena = a1 != 0 && a3 = a2 && a4 = a3;"
                            , "d5 = arenaReset(&mut a);"
                            , "d6 = arenaDestroy(&mut a);"
                            , "page = pageAlloc(4096);"
                            , "f = fixedNew(page, 48);"
                            , "f1 = fixedTryAlloc(&mut f, 16);"
                            , "f2 = fixedTryAlloc(&mut f, 16);"
                            , "f3 = fixedTryAlloc(&mut f, 16);"
                            , "f4 = fixedTryAlloc(&mut f, 16);"
                            , "okFixed = f1 != 0 && f2 = f1 + 16 && f3 = f2 + 16 && f4 = 0 && fixedRemaining(&f) = 0;"
                            , "d7 = fixedReset(&mut f);"
                            , "okFixed = okFixed && fixedRemaining(&f) = 48;"
                            , "d8 = pageFree(page, 4096);"
                            , "return if okOv && okSys && okArena && okFixed { 1 } else { 0 };"
                            ]
                expectFreestanding True False src [] "" $ \code out err ->
                    if code == ExitSuccess && out == "1\n" && null err
                        then Nothing
                        else Just ("allocator test failed: " ++ show (code, out, err))
            , TestCase "freestanding Checked allocator detects double free (exit 99)" $ do
                let src =
                        unlines
                            [ "import std::sys::alloc { checkedAlloc, checkedFree };"
                            , "p = checkedAlloc(24);"
                            , "d1 = checkedFree(p);"
                            , "d2 = checkedFree(p);"
                            , "return 0;"
                            ]
                expectFreestanding True True src [] "" $ \code _ err ->
                    if code == ExitFailure 99 && "Memory check failed:" `isInfixOf` err
                        then Nothing
                        else Just ("expected exit 99 double-free diagnostic, got: " ++ show (code, err))
            , TestCase "freestanding Checked allocator detects resize after free (exit 99)" $ do
                let src =
                        unlines
                            [ "import std::sys::alloc { checkedAlloc, checkedResize, checkedFree };"
                            , "p = checkedAlloc(24);"
                            , "d1 = checkedFree(p);"
                            , "p2 = checkedResize(p, 64);"
                            , "return 0;"
                            ]
                expectFreestanding True True src [] "" $ \code _ err ->
                    if code == ExitFailure 99 && "freed is grown" `isInfixOf` err
                        then Nothing
                        else Just ("expected exit 99 grow-after-free diagnostic, got: " ++ show (code, err))
            , TestCase "freestanding Checked allocator detects sub-alignment canary overflow (exit 99)" $ do
                let src =
                        unlines
                            [ "import std::word { toByte };"
                            , "import std::sys::alloc { checkedAlloc, checkedFree };"
                            , "p = checkedAlloc(25);"
                            , "d0 = intrinsic::rawStoreByte(p + 25, toByte(1));"
                            , "d1 = checkedFree(p);"
                            , "return 0;"
                            ]
                expectFreestanding True True src [] "" $ \code _ err ->
                    if code == ExitFailure 99 && "buffer overflow" `isInfixOf` err
                        then Nothing
                        else Just ("expected exit 99 canary overflow diagnostic, got: " ++ show (code, err))
            , TestCase "freestanding Checked allocator traps guard-page overflow with hardware SIGSEGV" $ do
                let src =
                        unlines
                            [ "import std::word { toByte };"
                            , "import std::sys::alloc { checkedAlloc };"
                            , "p = checkedAlloc(16);"
                            , "d0 = intrinsic::rawStoreByte(p + 16, toByte(1));"
                            , "return 0;"
                            ]
                expectFreestanding True True src [] "" $ \code _ _ ->
                    if code == ExitFailure (-11) || code == ExitFailure 139
                        then Nothing
                        else Just ("expected hardware SIGSEGV on guard page, got: " ++ show code)
            , TestCase "freestanding Checked allocator traps use-after-free with hardware SIGSEGV" $ do
                let src =
                        unlines
                            [ "import std::word { toInt };"
                            , "import std::sys::alloc { checkedAlloc, checkedFree };"
                            , "p = checkedAlloc(32);"
                            , "d0 = checkedFree(p);"
                            , "b = toInt(intrinsic::rawLoadByte(p));"
                            , "return b;"
                            ]
                expectFreestanding True True src [] "" $ \code _ _ ->
                    if code == ExitFailure (-11) || code == ExitFailure 139
                        then Nothing
                        else Just ("expected hardware SIGSEGV on use-after-free, got: " ++ show code)
            , TestCase "freestanding Checked allocator detects leaks at exit (exit 99)" $ do
                let src =
                        unlines
                            [ "import std::sys::alloc { checkedAlloc };"
                            , "p = checkedAlloc(32);"
                            , "return if p != 0 { 1 } else { 0 };"
                            ]
                expectFreestanding True True src [] "" $ \code _ err ->
                    if code == ExitFailure 99 && "1 values were not freed" `isInfixOf` err
                        then Nothing
                        else Just ("expected exit 99 leak diagnostic, got: " ++ show (code, err))
            , TestCase "freestanding integer overflow diagnostic exits 1 without false leak report" $ do
                let src = "x = 9223372036854775807; return x + 1;"
                expectFreestanding False True src [] "" $ \code _ err ->
                    if code == ExitFailure 1 && "Integer overflow" `isInfixOf` err && not ("were not freed" `isInfixOf` err)
                        then Nothing
                        else Just ("expected clean overflow diagnostic, got: " ++ show (code, err))
            , TestCase "freestanding overflow-sized allocation exits 1 with Out of memory" $ do
                let src =
                        unlines
                            [ "import std::sys::alloc { rtAllocSlots };"
                            , "p = rtAllocSlots(1000000000000, 1000000000000);"
                            , "return p;"
                            ]
                expectFreestanding True True src [] "" $ \code _ err ->
                    if code == ExitFailure 1 && "Out of memory" `isInfixOf` err
                        then Nothing
                        else Just ("expected OOM diagnostic, got: " ++ show (code, err))
            , TestCase "freestanding SHA-256 (buffer and streaming file), env lookup, fs ops and subprocess spawn work end-to-end" $ onlyOnLinuxX86_64 $ do
                tmp <- getTemporaryDirectory
                let dir = tmp </> "tersus_p6_os_test"
                createDirectoryIfMissing True dir
                let payloadFile = dir </> "payload.bin"
                    childBin = dir </> "child_exit42"
                    mainBin = dir </> "os_probe"
                writeFile payloadFile (replicate 5000 'a')
                (do
                    -- Build a tiny freestanding child binary that exits 42 via sysExit(42)
                    let childSrc = "import std::sys::linux { sysExit }; d = sysExit(42); return 0;"
                    cIrRes <- compileNoPreludeLlvm childSrc
                    case cIrRes of
                        Error e -> pure (Just ("child IR failed: " ++ e))
                        Ok cIr -> do
                            cb <- buildFreestanding False childBin cIr
                            case cb of
                                Error e -> pure (Just ("child build failed: " ++ e))
                                Ok () -> do
                                    let probeSrc =
                                            unlines
                                                [ "import std::word { toByte, toInt };"
                                                , "import std::sys::linux { pageAlloc, pageFree, sysMkdir, sysRename, sysUnlink, sysSpawnWait };"
                                                , "import std::sys::console { rtWriteByte, rtFlushStdout };"
                                                , "import std::sys::io { rtArgByte, rtEnvLookup };"
                                                , "import std::sys::sha256 { sha256BufferHex, sha256FileHex };"
                                                , "fn copyArgToCstr(idx: Int, dst: Int) -> Int [{ }] [{ }] ~ {"
                                                , "    j = 0;"
                                                , "    b = rtArgByte(idx, 0);"
                                                , "    while b >= 0 && j < 1000 [{ affirm j >= 0; }] ~ {"
                                                , "        d = intrinsic::rawStoreByte(dst + j, toByte(intrinsic::bitAnd(b, 255)));"
                                                , "        j = j + 1;"
                                                , "        b = rtArgByte(idx, j);"
                                                , "    };"
                                                , "    d2 = intrinsic::rawStoreByte(dst + j, toByte(0));"
                                                , "    return j;"
                                                , "};"
                                                , "fn emitHex(addr: Int) -> Int [{ }] [{ }] ~ {"
                                                , "    i = 0;"
                                                , "    while i < 64 [{ affirm i >= 0; affirm i <= 64; }] shrinks 64 - i {"
                                                , "        d = rtWriteByte(toInt(intrinsic::rawLoadByte(addr + i)));"
                                                , "        i = i + 1;"
                                                , "    };"
                                                , "    d2 = rtWriteByte(10);"
                                                , "    return 0;"
                                                , "};"
                                                , "page = pageAlloc(8192);"
                                                , "pFile = page;"
                                                , "pChild = page + 1024;"
                                                , "pDir = page + 2048;"
                                                , "pMoved = page + 3072;"
                                                , "hexBuf = page + 4096;"
                                                , "envName = page + 4200;"
                                                , "envVal = page + 4300;"
                                                , "argvBuf = page + 4500;"
                                                , "envpBuf = page + 4600;"
                                                , "d0 = copyArgToCstr(0, pFile);"
                                                , "d1 = copyArgToCstr(1, pChild);"
                                                , "d2 = copyArgToCstr(2, pDir);"
                                                , "d3 = copyArgToCstr(3, pMoved);"
                                                , "// 1. SHA-256('abc') and SHA-256(5000*'a' file)"
                                                , "msg = page + 4700;"
                                                , "d4 = intrinsic::rawStoreByte(msg, toByte(97));"
                                                , "d5 = intrinsic::rawStoreByte(msg + 1, toByte(98));"
                                                , "d6 = intrinsic::rawStoreByte(msg + 2, toByte(99));"
                                                , "d7 = sha256BufferHex(msg, 3, hexBuf);"
                                                , "d8 = emitHex(hexBuf);"
                                                , "rcFile = sha256FileHex(pFile, hexBuf);"
                                                , "d9 = emitHex(hexBuf);"
                                                , "// 2. Env lookup of TERSUS_P6_KEY"
                                                , "d10 = intrinsic::rawStoreByte(envName, toByte(84));"
                                                , "d11 = intrinsic::rawStoreByte(envName + 1, toByte(54));"
                                                , "evLen = rtEnvLookup(envName, 2, envVal, 64);"
                                                , "// 3. mkdir + rename + unlink"
                                                , "rcMk = sysMkdir(pDir, 493);"
                                                , "rcRn = sysRename(pFile, pMoved);"
                                                , "rcUn = sysUnlink(pMoved);"
                                                , "// 4. fork + execve + wait4 freestanding child (exits 42)"
                                                , "d12 = intrinsic::rawStoreInt(argvBuf, pChild);"
                                                , "d13 = intrinsic::rawStoreInt(argvBuf + 8, 0);"
                                                , "d14 = intrinsic::rawStoreInt(envpBuf, 0);"
                                                , "childRc = sysSpawnWait(pChild, argvBuf, envpBuf);"
                                                , "d15 = rtFlushStdout();"
                                                , "ok = rcFile = 0 && evLen = 2 && toInt(intrinsic::rawLoadByte(envVal)) = 79 && toInt(intrinsic::rawLoadByte(envVal + 1)) = 75 && rcMk = 0 && rcRn = 0 && rcUn = 0 && childRc = 42;"
                                                , "d16 = pageFree(page, 8192);"
                                                , "return if ok { 1 } else { 0 };"
                                                ]
                                    pIrRes <- compileNoPreludeLlvm probeSrc
                                    case pIrRes of
                                        Error e -> pure (Just ("probe IR failed: " ++ e))
                                        Ok pIr -> do
                                            pb <- buildFreestanding True mainBin pIr
                                            case pb of
                                                Error e -> pure (Just ("probe build failed: " ++ e))
                                                Ok () -> do
                                                    aud <- auditFreestandingBinary mainBin
                                                    case aud of
                                                        Error e -> pure (Just ("probe audit failed: " ++ e))
                                                        Ok () -> do
                                                            let cp = (proc mainBin [payloadFile, childBin, dir </> "sub", dir </> "moved.bin"]){env = Just [("T6", "OK")]}
                                                            (code, out, err) <- readCreateProcessWithExitCode cp ""
                                                            let expectedAbc = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
                                                                expected5000A = "c526c6222044dab5674de9c4ac7f4566ebb5e4d8bf9d8ea34c9cc8a7cc3c869c"
                                                                expectedLines = lines out
                                                            if code == ExitSuccess && null err && expectedLines == [expectedAbc, expected5000A, "1"]
                                                                then pure Nothing
                                                                else pure (Just ("OS services probe failed: " ++ show (code, out, err))))
                    `finally` removeDirectoryRecursive dir
            , TestCase "runtime.ll seed fixpoint matches bootstrap/runtime.sha256" $ onlyOnLinuxX86_64 $ do
                pinnedPathRes <- runtimeSeedFile
                case pinnedPathRes of
                    Error e -> pure (Just ("runtimeSeedFile failed: " ++ e))
                    Ok pinnedPath -> do
                        pinnedTextRes <- readSeedText "runtime" pinnedPath
                        case pinnedTextRes of
                            Error e -> pure (Just ("readSeedText failed: " ++ e))
                            Ok pinnedText -> do
                                emittedRes <- freestandingRuntimeIr
                                pure $ case emittedRes of
                                    Error e -> Just ("freestandingRuntimeIr failed: " ++ e)
                                    Ok emittedText
                                        | emittedText == pinnedText -> Nothing
                                        | otherwise -> Just ("runtime.ll diverged from pinned bootstrap/runtime.sha256 (" ++ show (length emittedText) ++ " vs " ++ show (length pinnedText) ++ " bytes)")
            , TestCase "active compiler seeds and validator binaries pass freestanding ELF audit" $ onlyOnLinuxX86_64 $ do
                let checkTool label getExe = do
                        res <- getExe
                        case res of
                            Error e -> pure (Just (label ++ " build failed: " ++ e))
                            Ok exe -> do
                                aud <- auditFreestandingBinary exe
                                pure $ case aud of
                                    Ok () -> Nothing
                                    Error e -> Just (label ++ " (" ++ exe ++ ") failed freestanding audit:\n" ++ e)
                results <- sequence
                    [ checkTool "emitter-seed" cachedSeed
                    , checkTool "emitter" cachedEmitter
                    , checkTool "parser-seed" cachedParserSeed
                    , checkTool "frontend-seed" cachedFrontendSeed
                    , checkTool "parser" cachedParser
                    ]
                pure $ case [e | Just e <- results] of
                    e : _ -> Just e
                    [] -> Nothing
            , TestCase "runtime seed refuses corrupt override" $ do
                tmp <- getTemporaryDirectory
                (bad, handle) <- openTempFileCloexec tmp "tersus_bad_rt.ll"
                hClose handle
                writeFile bad "not valid runtime IR\n"
                let withOverride action =
                        bracket
                            (lookupEnv "TERSUS_RUNTIME_SEED_FILE")
                            (maybe (unsetEnv "TERSUS_RUNTIME_SEED_FILE") (setEnv "TERSUS_RUNTIME_SEED_FILE"))
                            (\_ -> setEnv "TERSUS_RUNTIME_SEED_FILE" bad >> action)
                res <- withOverride runtimeSeedFile `finally` removeIfPresent bad
                pure $ case res of
                    Error e | "does not match bootstrap/runtime.sha256" `isInfixOf` e -> Nothing
                            | otherwise -> Just ("unexpected runtime seed refusal: " ++ e)
                    Ok p -> Just ("corrupt runtime seed was accepted: " ++ p)
            ]
        ]
