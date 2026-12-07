-- Phase 6: machine/kernel ABI intrinsics, std::sys zero-container modules, raw-page/fixed allocators,
-- freestanding Linux x86-64 ELF linkage, target-matrix gating, and Checked raw-page memory checks.
module TestFreestanding (testFreestanding, testSeedInput) where

import Control.Exception (bracket, finally)
import qualified Data.ByteString as B
import qualified Data.ByteString.Char8 as BC
import Data.List (isInfixOf, sort)
import System.Directory (copyFile, createDirectory, createDirectoryIfMissing, doesDirectoryExist, doesFileExist, findExecutable, getTemporaryDirectory, makeAbsolute, removeDirectoryRecursive, removeFile)
import System.Environment (lookupEnv, setEnv, unsetEnv)
import System.Exit (ExitCode (..))
import System.FilePath ((</>), searchPathSeparator)
import System.IO (IOMode (AppendMode), hClose, hSetFileSize, withBinaryFile)
import System.Posix.Files (setFileMode)
import qualified System.Posix.Files.ByteString as Posix
import System.Posix.Temp (mkdtemp)
import System.Process (CreateProcess (..), StdStream (CreatePipe), proc, readCreateProcessWithExitCode, waitForProcess, withCreateProcess)
import System.Timeout (timeout)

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
import MirHousekeeping (emitFusedWith)
import Native (runCommandWithInputFull, runtimeSeedBytes, runtimeSeedFile, seedBytes)
import Pipeline (compileSourceNoPrelude, prepareForNative, validatedSourceNoPrelude)
import Seed (cachedFrontendSeed)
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

testNativeSeedVerifier :: IO TestResult
testNativeSeedVerifier = onlyOnLinuxX86_64 $ do
    source <- readFile "dev/seed-verify.tersus"
    let program = compileSourceNoPrelude True source `bindResult` prepareForNative
    ir <- case program of
        Error e -> pure (Error e)
        Ok lowered -> emitFusedWith cachedEmitter lowered
    case ir of
        Error e -> pure (Just e)
        Ok text -> withTempBinary $ \exe -> do
            built <- buildFreestanding True exe text
            case built of
                Error e -> pure (Just e)
                Ok () -> do
                    audited <- auditFreestandingBinary exe
                    case audited of
                        Error e -> pure (Just e)
                        Ok () -> bracket newFixture removeFile $ \path -> do
                            let run args = readCreateProcessWithExitCode (proc exe args){env = Just [("PATH", "")]} ""
                                abc = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
                                large = "c526c6222044dab5674de9c4ac7f4566ebb5e4d8bf9d8ea34c9cc8a7cc3c869c"
                            writeFile path "abc"
                            good <- run [abc, path]
                            lastHexMismatch <- run [init abc ++ "0", path]
                            writeFile path "abd"
                            altered <- run [abc, path]
                            let chunkedInput = replicate 5000 'a'
                                snapshot digest input = run [digest, input, "--snapshot"]
                                missing = path ++ ".missing"
                            writeFile path chunkedInput
                            chunked <- run [large, path]
                            captured <- snapshot large path
                            refused <- snapshot abc path
                            absent <- snapshot large missing
                            invalid <- mapM run [[init abc, path], ['B' : tail abc, path], [abc ++ "a", path], [abc], [abc, ""], [abc, missing]]
                            withBinaryFile path AppendMode (\h -> hSetFileSize h (96 * 1024 * 1024 + 1))
                            oversized <- snapshot large path
                            installation <- testSeedInstaller exe abc
                            pure $ testAssertEq (good : lastHexMismatch : altered : chunked : invalid)
                                ([(ExitSuccess, "", ""), (ExitFailure 1, "", ""), (ExitFailure 1, "", ""), (ExitSuccess, "", "")] ++ replicate 6 (ExitFailure 2, "", ""))
                                <> testAssertEq [captured, refused, absent, oversized]
                                    [(ExitSuccess, chunkedInput, ""), (ExitFailure 1, "", ""), (ExitFailure 2, "", ""), (ExitFailure 2, "", "")]
                                <> installation
  where
    newFixture = do
        tmp <- getTemporaryDirectory
        (path, handle) <- openTempFileCloexec tmp "tersus seed fixture"
        hClose handle
        pure path

testSeedInstaller :: FilePath -> String -> IO TestResult
testSeedInstaller verifier digest = withSeedTestDirectory $ \dir -> do
    oldPath <- maybe "" id <$> lookupEnv "PATH"
    let bootstrap = dir </> "bootstrap"
        dev = dir </> "dev"
        bin = dir </> "bin"
        script = dev </> "install-seeds.sh"
        curl = bin </> "curl"
        seeds = ["runtime", "emitter", "frontend"]
        pin name = bootstrap </> name ++ ".sha256"
        seed name = bootstrap </> name ++ ".ll"
        install = readCreateProcessWithExitCode (proc "bash" [script, verifier]){cwd = Just dir} ""
        release = "https://github.com/weirdev/tersus/releases/download/bootstrap-" ++ take 12 digest
        shim frontend = unlines
            [ "#!/bin/bash"
            , "set -eu"
            , "while [[ $1 != --output ]]; do shift; done"
            , "case $3 in"
            , "  " ++ release ++ "/frontend.ll) printf " ++ frontend ++ " > \"$2\" ;;"
            , "  " ++ release ++ "/runtime.ll|" ++ release ++ "/emitter.ll) printf abc > \"$2\" ;;"
            , "  *) exit 99 ;;"
            , "esac"
            ]
    mapM_ (createDirectoryIfMissing True) [bootstrap, dev, bin]
    copyFile "dev/install-seeds.sh" script
    mapM_ (\name -> writeFile (pin name) (digest ++ "\n")) seeds
    writeFile curl (shim "bad")
    setFileMode curl 0o700
    withSeedTestEnv "PATH" (bin ++ [searchPathSeparator] ++ oldPath) $ do
        (badCode, _, badErr) <- install
        published <- mapM (doesFileExist . seed) seeds
        writeFile curl (shim "abc")
        good <- install
        if good /= (ExitSuccess, "", "") then pure (Just ("seed install failed: " ++ show good)) else do
            installed <- mapM (B.readFile . seed) seeds
            writeFile curl "#!/bin/bash\nexit 99\n"
            reused <- install
            pure $ testAssertTrue (badCode == ExitFailure 1 && "Downloaded frontend.ll did not verify" `isInfixOf` badErr)
                <> testAssertEq published (replicate 3 False)
                <> testAssertEq installed (replicate 3 (BC.pack "abc"))
                <> testAssertEq reused (ExitSuccess, "", "")

expectFreestanding :: Bool -> Bool -> String -> [String] -> String -> (ExitCode -> String -> String -> Maybe String) -> IO (Maybe String)
expectFreestanding noPrelude = expectFreestandingIr (if noPrelude then compileNoPreludeLlvm else tersusLlvm)

expectFreestandingIr :: (String -> IO (Result String String)) -> Bool -> String -> [String] -> String -> (ExitCode -> String -> String -> Maybe String) -> IO (Maybe String)
expectFreestandingIr compileIr checked src args stdinData check = onlyOnLinuxX86_64 $ do
    irRes <- compileIr src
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

testStderrPrompt :: IO TestResult
testStderrPrompt = onlyOnLinuxX86_64 $ do
    let prompt = BC.pack "Continue? "
    ir <- tersusLlvm "\"Continue? \".printError(); return readByte();"
    case ir of
        Error e -> pure (Just e)
        Ok text -> withTempBinary $ \exe -> do
            built <- buildFreestanding False exe text
            case built of
                Error e -> pure (Just e)
                Ok () -> withCreateProcess (proc exe []){std_in = CreatePipe, std_out = CreatePipe, std_err = CreatePipe} $ \stdin stdout stderr child ->
                    case (stdin, stdout, stderr) of
                        (Just input, Just output, Just err) -> do
                            result <- timeout (5 * 1000000) $ do
                                actual <- B.hGet err (B.length prompt)
                                B.hPut input (BC.pack "Z")
                                hClose input
                                answer <- B.hGetContents output
                                code <- waitForProcess child
                                pure (actual, answer, code)
                            pure $ case result of
                                Nothing -> Just "stderr prompt did not arrive before input"
                                Just observed -> testAssertEq observed (prompt, BC.pack "90\n", ExitSuccess)
                        _ -> pure (Just "could not create pipes for the interactive program")

testSeedInput :: Test
testSeedInput = TestList "testSeedInput"
    [ TestCase "seed reads preserve NUL, CRLF and high bytes" $ withSeedTestDirectory $ \dir -> do
        let path = dir </> "bytes.ll"
        B.writeFile path seedFixture
        selected <- withSeedTestEnv "TERSUS_TEST_SEED_FILE" path $
            seedBytes "fixture" seedFixtureDigest "fixture" "TERSUS_TEST_SEED_FILE"
        pure (testAssertEq selected (Ok seedFixture))
    , TestCase "transition fetch publishes only a checked seed and reuses its cache path" seedFixtureFetch
    , TestCase "missing override and unavailable hash tools have distinct diagnostics" seedFixtureDiagnostics
    ]

seedFixtureDiagnostics :: IO (Maybe String)
seedFixtureDiagnostics = withSeedTestDirectory $ \dir -> do
    let path = dir </> "bytes.ll"
        missing = dir </> "missing.ll"
        variable = "TERSUS_TEST_SEED_FILE"
        get override = withSeedTestEnv variable override (seedBytes "parser" seedFixtureDigest "fixture" variable)
    B.writeFile path seedFixture
    warm <- get path
    (absent, unhashed) <- withSeedTestEnv "PATH" dir $ (,) <$> get missing <*> get path
    pure $ case (warm, absent, unhashed) of
        (Ok _, Error a, Error b)
            | "verify the parser bootstrap seed" `isInfixOf` a && missing `isInfixOf` a
            , not ("sha256sum" `isInfixOf` a)
            , "Could not run sha256sum or shasum" `isInfixOf` b -> Nothing
        other -> Just ("unexpected seed verification diagnostics: " ++ show other)

seedFixture :: B.ByteString
seedFixture = B.pack [0, 13, 10, 128, 255, 10, 65]

seedFixtureDigest :: String
seedFixtureDigest = "bed4b5ca3e2d619befa0d2d475e22a3ad4eb008f6be30700f2f9e90417c2af53"

seedFixtureFetch :: IO (Maybe String)
seedFixtureFetch = withSeedTestDirectory $ \dir -> do
    oldPath <- maybe "" id <$> lookupEnv "PATH"
    let shim = dir </> "curl"
        fixture = dir </> "fixture"
        cache = dir </> "cache"
        cached = cache </> "tersus" </> "fixture-seed-fixture.ll"
        get = seedBytes "fixture" seedFixtureDigest "fixture" "TERSUS_TEST_FETCH_SEED_FILE"
    writeFile shim $ unlines
        [ "#!/bin/sh"
        , "set -eu"
        , "[ \"$1\" = -fsSL ]"
        , "[ \"$2\" = -o ]"
        , "[ \"$4\" = https://github.com/weirdev/tersus/releases/download/bootstrap-bed4b5ca3e2d/fixture.ll ]"
        , "cp \"${0%/*}/fixture\" \"$3\""
        ]
    setFileMode shim 0o700
    withSeedTestEnv "XDG_CACHE_HOME" cache $
        withSeedTestEnv "PATH" (dir ++ [searchPathSeparator] ++ oldPath) $ do
            B.writeFile fixture B.empty
            refused <- get
            published <- doesFileExist cached
            B.writeFile fixture seedFixture
            fetched <- get
            removeFile fixture
            reused <- get
            pure $ case refused of
                Error e | "does not match bootstrap/fixture.sha256" `isInfixOf` e && not published ->
                    testAssertEq (fetched, reused) (Ok seedFixture, Ok seedFixture)
                other -> Just ("expected corrupt download to be refused without publication, got: " ++ show (other, published))

withSeedTestDirectory :: (FilePath -> IO a) -> IO a
withSeedTestDirectory use = do
    tmp <- getTemporaryDirectory
    bracket (mkdtemp (tmp </> "tersus-seed-test-")) removeDirectoryRecursive use

withSeedTestEnv :: String -> String -> IO a -> IO a
withSeedTestEnv name value action = bracket (lookupEnv name)
    (maybe (unsetEnv name) (setEnv name)) (\_ -> setEnv name value >> action)

reproducibleFreestandingBuild :: IO TestResult
reproducibleFreestandingBuild = do
    first <- build
    second <- build
    pure $ case (first, second) of
        (Error e, _) -> Just e
        (_, Error e) -> Just e
        (Ok a, Ok b) | a == b -> Nothing
        (Ok _, Ok _) -> Just "separate checked freestanding builds produced different ELF bytes"
  where
    build = withSeedTestDirectory $ \dir -> do
        let tmp = dir </> "tmp"
            executable = dir </> "program"
            ir = "define i32 @main(i32 %argc, ptr %argv) { ret i32 0 }\n"
        createDirectory tmp
        withSeedTestEnv "TMPDIR" tmp $
            withSeedTestEnv "XDG_CACHE_HOME" (dir </> "cache") $ do
                result <- buildFreestanding True executable ir
                case result of
                    Error e -> pure (Error e)
                    Ok () -> Ok <$> B.readFile executable

runtimeSeedSnapshot :: IO (Maybe String)
runtimeSeedSnapshot = do
    pinned <- runtimeSeedFile
    compiler <- findExecutable "clang"
    case (pinned, compiler) of
        (Error e, _) -> pure (Just e)
        (_, Nothing) -> pure (Just "clang not found")
        (Ok source, Just clangPath) -> withSeedTestDirectory $ \dir -> do
            realClang <- makeAbsolute clangPath
            oldPath <- maybe "" id <$> lookupEnv "PATH"
            let seed = dir </> "runtime-override"
                replacement = dir </> "replacement"
                bytes = dir </> "pinned.ll"
                shim = dir </> "clang"
                binary = dir </> "program"
                ir = "define i32 @main(i32 %argc, ptr %argv) { ret i32 0 }\n"
            copyFile source bytes
            copyFile bytes seed
            writeFile replacement "not valid runtime IR\n"
            writeFile shim $ unlines
                [ "#!/bin/sh"
                , "set -eu"
                , "dir=${0%/*}"
                , "if [ -f \"$dir/replacement\" ]; then"
                , "    mv \"$dir/replacement\" \"$dir/runtime-override\""
                , "    for input do :; done"
                , "    [ \"${input##*/}\" = runtime.ll ]"
                , "    cmp \"$dir/pinned.ll\" \"$input\" >&2"
                , "fi"
                , "exec \"$TERSUS_TEST_REAL_CLANG\" \"$@\""
                ]
            setFileMode shim 0o700
            withSeedTestEnv "XDG_CACHE_HOME" (dir </> "cache") $
                withSeedTestEnv "TERSUS_RUNTIME_SEED_FILE" seed $
                withSeedTestEnv "TERSUS_TEST_REAL_CLANG" realClang $
                withSeedTestEnv "PATH" (dir ++ [searchPathSeparator] ++ oldPath) $ do
                    built <- buildFreestanding False binary ir
                    case built of
                        Error e -> pure (Just e)
                        Ok () -> do
                            changed <- BC.readFile seed
                            refused <- buildFreestanding False binary ir
                            pure $ case refused of
                                Error e | changed == BC.pack "not valid runtime IR\n"
                                        , "does not match bootstrap/runtime.sha256" `isInfixOf` e -> Nothing
                                other -> Just ("expected replaced override to be refused with a warm runtime object, got: " ++ show other)

directoryEnumeration :: IO (Maybe String)
directoryEnumeration = onlyOnLinuxX86_64 $ do
    tmp <- getTemporaryDirectory
    bracket (mkdtemp (tmp </> "tersus-directory-")) removeDirectoryRecursive $ \fixture -> do
        let regular = fixture </> "reg"
            missing = fixture </> "missing"
            removed = fixture </> "will-remove"
            rawPath name = BC.pack (fixture </> name)
            rawNames = [".hidden", "...", "line\nbreak\255", replicate 255 'x'] ++ map (("file-" ++) . show) [1 .. 60 :: Int]
            otherNames = ["reg", "dir", "link-to-dir", "link-to-file", "dangling", "fifo"]
        writeFile regular ""
        createDirectory (fixture </> "dir")
        createDirectory removed
        Posix.createSymbolicLink (BC.pack "dir") (rawPath "link-to-dir")
        Posix.createSymbolicLink (BC.pack "reg") (rawPath "link-to-file")
        Posix.createSymbolicLink (BC.pack "missing") (rawPath "dangling")
        Posix.createNamedPipe (rawPath "fifo") 0o600
        mapM_ (Posix.createLink (BC.pack regular) . rawPath) rawNames
        classified <- mapM (\name -> do
            isDir <- doesDirectoryExist (fixture </> name)
            isFile <- doesFileExist (fixture </> name)
            pure ((if isDir then 'D' else if isFile then 'F' else 'X') : name)) otherNames
        let expected = sort ("0\n" : classified ++ map ('F' :) rawNames)
        expectFreestandingIr compileValidated True directoryProbe [fixture, missing, regular, removed] "" $ \code out err ->
            if code == ExitSuccess && null err && sort (splitRecords out) == expected
                then Nothing
                else Just ("unexpected directory probe result: " ++ show (code, out, err))
  where
    compileValidated src = case validatedSourceNoPrelude True src `bindResult` prepareForNative of
        Error e -> pure (Error e)
        Ok lowered -> emitFusedWith cachedEmitter lowered
    splitRecords text = case break (== '\0') text of
        (lastRecord, []) -> [lastRecord]
        (record, _ : rest) -> record : splitRecords rest

directoryProbe :: String
directoryProbe = unlines
    [ "import std::word { toByte, toInt };"
    , "import std::sys::linux { pageAlloc, pageFree, sysClose, sysWriteAll };"
    , "import std::sys::io { slotArgv };"
    , "import std::sys::mem { rtLoadWord, memEqual, memSet };"
    , "import std::sys::directory { openDirectory, readDirectoryBatch, readDirectoryEntry, directoryBufferTooSmall, directoryStatBytes };"
    , "fn probe(batch: Int, name: Int, stat: Int, argv: Int) -> Int [{ }] [{ }] ~ {"
    , "    if openDirectory(intrinsic::rawLoadInt(argv + 16)) != 0 - 2 { return 1; };"
    , "    if openDirectory(intrinsic::rawLoadInt(argv + 24)) != 0 - 20 { return 2; };"
    , "    removedPath = intrinsic::rawLoadInt(argv + 32);"
    , "    removedFd = openDirectory(removedPath);"
    , "    if removedFd < 0 { return 14; };"
    , "    if intrinsic::syscall3(263, 0 - 100, removedPath, 512) != 0 { return 15; };" -- unlinkat(AT_FDCWD, path, AT_REMOVEDIR)
    , "    if intrinsic::syscall3(217, removedFd, batch, 512) != 0 - 2 { return 16; };"
    , "    if readDirectoryBatch(removedFd, batch, 512) != 0 || sysClose(removedFd) != 0 { return 17; };"
    , "    fd = openDirectory(intrinsic::rawLoadInt(argv + 8));"
    , "    if fd < 0 || intrinsic::syscall2(72, fd, 1) != 1 { return 3; };" -- fcntl(F_GETFD) == FD_CLOEXEC
    , "    small = directoryBufferTooSmall();"
    , "    if readDirectoryBatch(fd, batch, 1) != small { return 4; };"
    , "    batches = 0;"
    , "    used = readDirectoryBatch(fd, batch, 512);"
    , "    while used > 0 [{ }] ~ {"
    , "        batches = batches + 1;"
    , "        i = 0;"
    , "        d = intrinsic::rawStoreByte(name + 1, toByte(99));"
    , "        retry = readDirectoryEntry(fd, batch, used, &mut i, name + 1, 1, stat);"
    , "        if retry.nameBytes != 0 && (retry.nameBytes != small || i != 0 || toInt(intrinsic::rawLoadByte(name + 1)) != 99) { return 5; };"
    , "        entry = readDirectoryEntry(fd, batch, used, &mut i, name + 1, 256, stat);"
    , "        while entry.nameBytes > 0 [{ }] ~ {"
    , "            n = entry.nameBytes;"
    , "            kind = if entry.isDirectory { 68 } else { if entry.exists { 70 } else { 88 } };"
    , "            d = intrinsic::rawStoreByte(name, toByte(kind));"
    , "            if sysWriteAll(1, name, n + 2) != 0 { return 6; };"
    , "            entry = readDirectoryEntry(fd, batch, used, &mut i, name + 1, 256, stat);"
    , "        };"
    , "        if entry.nameBytes != 0 || i != used { return 7; };"
    , "        used = readDirectoryBatch(fd, batch, 512);"
    , "    };"
    , "    if used != 0 || batches < 2 || readDirectoryBatch(fd, batch, 512) != 0 { return 8; };"
    , "    d = intrinsic::rawStoreInt(batch + 16, 24);" -- d_reclen=24, d_type=DT_UNKNOWN, zeroed d_name
    , "    d = intrinsic::rawStoreByte(batch + 19, toByte(100));"
    , "    d = intrinsic::rawStoreByte(batch + 20, toByte(105));"
    , "    d = intrinsic::rawStoreByte(batch + 21, toByte(114));"
    , "    i = 0;"
    , "    d = intrinsic::rawStoreInt(name + 1, 1234567);"
    , "    short = readDirectoryEntry(fd, batch, 24, &mut i, name + 1, 3, stat);"
    , "    if short.nameBytes != small || i != 0 || intrinsic::rawLoadInt(name + 1) != 1234567 { return 18; };"
    , "    unknown = readDirectoryEntry(fd, batch, 24, &mut i, name + 1, 4, stat);"
    , "    if unknown.nameBytes != 3 || !unknown.exists || !unknown.isDirectory || i != 24 || !memEqual(name + 1, batch + 19, 4) { return 9; };"
    , "    i = 0;"
    , "    d = memSet(batch + 19, toByte(120), 5);"
    , "    malformed = readDirectoryEntry(fd, batch, 24, &mut i, name + 1, 256, stat);"
    , "    if malformed.nameBytes != 0 - 5 || i != 0 { return 10; };"
    , "    if sysClose(fd) != 0 || readDirectoryBatch(fd, batch, 512) != 0 - 9 { return 11; };"
    , "    return 0;"
    , "};"
    , "page = pageAlloc(4096);"
    , "if page = 0 { return 12; };"
    , "ret = probe(page, page + 512, page + 4096 - directoryStatBytes(), rtLoadWord(slotArgv()));"
    , "if pageFree(page, 4096) != 0 { return 13; };"
    , "return ret;"
    ]

testFreestanding :: Test
testFreestanding =
    TestList
        "testFreestanding"
        [ TestCase "independent checked freestanding builds produce identical ELF bytes" $
            onlyOnLinuxX86_64 reproducibleFreestandingBuild
        , TestCase "cold runtime clang consumes checked bytes after extensionless override replacement" $
            onlyOnLinuxX86_64 runtimeSeedSnapshot
        , TestList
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
            , testCase "a dynamic nonnegative bit mask bounds the result" $
                testAssertEq
                    (runSource Check "fn index(h: Int, m: Int) -> Int [{ affirm m >= 0; }] [{ affirm return >= 0; affirm return <= m; }] { return intrinsic::bitAnd(h, m); }; return index(-1, 7);")
                    (Ok "OK")
            , testCase "a negative bit mask does not imply a nonnegative result" $
                case runSource Check "fn index(h: Int, m: Int) -> Int [{ affirm m < 0; }] [{ affirm return >= 0; }] { return intrinsic::bitAnd(h, m); }; return index(-1, -1);" of
                    Error e | "Could not prove" `isInfixOf` e -> Nothing
                    other -> Just ("expected the unproved sign to be refused, got " ++ show other)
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
                        && case runSource Interpret "return intrinsic::atomicLoad64(0, 4);" of Error _ -> True; Ok _ -> False
                        && case runSource Interpret "d1 = intrinsic::atomicFence(4); d2 = intrinsic::spinHint(); return d1 + d2;" of Ok "0" -> True; _ -> False
                    )
            , TestCase "std::atomic and Linux futex/schedYield syscalls work freestanding under System and Checked" $ do
                let src =
                        unlines
                            [ "import std::atomic { AtomicU32, AtomicInt, AtomicBool, Ordering, CmpXchg, fence, spinHint };"
                            , "import std::sys::linux { sysSchedYield, sysFutexWait, sysFutexWaitTimeout, sysFutexWakeOne, sysFutexWakeAll, errAgain, errTimedOut };"
                            , "u = AtomicU32::new(10);"
                            , "if u.load(Ordering::Acquire) != 10 { return 1; };"
                            , "d0 = u.store(20, Ordering::Release);"
                            , "if u.swap(30, Ordering::AcqRel) != 20 { return 2; };"
                            , "if u.fetchAdd(5, Ordering::Relaxed) != 30 { return 3; };"
                            , "if u.fetchSub(3, Ordering::SeqCst) != 35 { return 4; };"
                            , "if u.fetchOr(64, Ordering::Relaxed) != 32 { return 5; };"
                            , "if u.fetchAnd(95, Ordering::Relaxed) != 96 { return 6; };"
                            , "if u.fetchXor(15, Ordering::Relaxed) != 64 { return 7; };"
                            , "c1 = u.compareExchange(79, 100, Ordering::AcqRel, Ordering::Acquire);"
                            , "if !c1.ok || c1.value != 79 { return 8; };"
                            , "c2 = u.compareExchange(79, 200, Ordering::SeqCst, Ordering::Relaxed);"
                            , "if c2.ok || c2.value != 100 { return 9; };"
                            , "a = AtomicInt::new(0 - 50);"
                            , "if a.fetchAdd(100, Ordering::SeqCst) != 0 - 50 { return 10; };"
                            , "if a.load(Ordering::SeqCst) != 50 { return 11; };"
                            , "c3 = a.compareExchange(50, 0 - 999999999999, Ordering::AcqRel, Ordering::Acquire);"
                            , "if !c3.ok || c3.value != 50 { return 12; };"
                            , "if a.load(Ordering::Acquire) != 0 - 999999999999 { return 13; };"
                            , "b = AtomicBool::new(false);"
                            , "if b.load(Ordering::Relaxed) { return 14; };"
                            , "if !b.compareExchange(false, true, Ordering::AcqRel, Ordering::Acquire) { return 15; };"
                            , "if !b.swap(false, Ordering::SeqCst) { return 16; };"
                            , "if b.load(Ordering::Acquire) { return 17; };"
                            , "df = fence(Ordering::SeqCst);"
                            , "dh = spinHint();"
                            , "dy = sysSchedYield();"
                            , "if dy != 0 { return 18; };"
                            , "w1 = sysFutexWakeOne(u.rawAddr());"
                            , "w2 = sysFutexWakeAll(u.rawAddr());"
                            , "if w1 != 0 || w2 != 0 { return 19; };"
                            , "if sysFutexWait(u.rawAddr(), 99) != errAgain() { return 20; };"
                            , "wt = sysFutexWaitTimeout(u.rawAddr(), 100, 1000000);"
                            , "if wt != errTimedOut() && wt != 0 - 4 { return 21; };"
                            , "return u.load(Ordering::Relaxed) + df + dh;"
                            ]
                    check code out err =
                        if code == ExitSuccess && out == "100\n" && null err
                            then Nothing
                            else Just ("unexpected atomic/futex result: " ++ show (code, out, err))
                r1 <- expectFreestanding False False src [] "" check
                case r1 of
                    Just e -> pure (Just ("System mode: " ++ e))
                    Nothing -> expectFreestanding False True src [] "" check
            ]
        , TestList
            "freestanding Linux x86-64 runtime, allocators and OS services"
            [ TestCase "stderr prompt without a newline is visible before stdin input" testStderrPrompt
            , TestCase "validated checked ELF enumerates raw names with stat parity, buffer retries, and unlinked-directory EOF" directoryEnumeration
            , TestCase "ordinary program with List, Box, String, HashMap, args, stdin, stdout runs under System and Checked with zero libc/CRT" $ do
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
            , TestCase "standalone seed verifier checks files without PATH tools" testNativeSeedVerifier
            , TestCase "runtime.ll seed fixpoint matches bootstrap/runtime.sha256" $ onlyOnLinuxX86_64 $ do
                pinned <- runtimeSeedBytes
                case pinned of
                    Error e -> pure (Just ("runtimeSeedBytes failed: " ++ e))
                    Ok bytes -> do
                        emitted <- freestandingRuntimeIr
                        pure $ case emitted of
                            Error e -> Just ("freestandingRuntimeIr failed: " ++ e)
                            Ok ir
                                | ir == BC.unpack bytes -> Nothing
                                | otherwise -> Just ("runtime.ll diverged from pinned bootstrap/runtime.sha256 (" ++ show (length ir) ++ " vs " ++ show (B.length bytes) ++ " bytes)")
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
                    , checkTool "frontend-seed" cachedFrontendSeed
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
