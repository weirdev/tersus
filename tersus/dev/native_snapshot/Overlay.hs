{-# LANGUAGE PatternSynonyms #-}

module Overlay (runOverlay) where

import Control.Exception (bracket, bracket_)
import Control.Monad (forM_, unless, void)
import qualified Data.ByteString.Char8 as Bytes
import Data.List (isInfixOf, isPrefixOf, isSuffixOf)
import qualified GHC.Foreign as Foreign
import qualified Data.Map.Strict as Map
import Seed (cachedFrontendSeed)
import GHC.Clock (getMonotonicTimeNSec)
import GHC.IO.Encoding (getFileSystemEncoding)
import System.Directory (canonicalizePath, createDirectory, doesPathExist, removeDirectoryRecursive, removeFile)
import System.Exit (ExitCode (..))
import System.FilePath ((</>), takeDirectory, takeFileName)
import System.IO (BufferMode (LineBuffering), hSetBuffering, stdout)
import qualified System.Posix.Files.ByteString as Posix
import System.Posix.Temp (mkdtemp)
import System.Timeout (timeout)

import Bootstrap (llvmOfOwned)
import ElaborateRequest (Graph (..), GraphModule (..), LoadKind (..), LoadResponse (..),
    LoadRequest (lrEntry, lrResolver), pattern Accepted, pattern LoadRequest, acceptedOwnership, loadTransportMatches, readLoadResponseBytes, writeLoadRequest)
import ElaboratorTool (bootstrapLoader, sourceElaboratorExecutable)
import LibPackage (compileLibPackageWith)
import Freestanding (auditFreestandingBinary, buildFreestanding)
import Lowering (lowerAccepted)
import qualified Modules as Host
import Native (runCommandWithInputFull)
import PackageCompile (CompiledPackage, compileModulesUsing, lowerCompiledPackage)
import Pipeline (erasedModuleProgram, oneMarkerEach, ownedModuleProgram)
import MirCopies (withoutGeneric)
import Types (OwnershipTransport (..))
import ValidatorNative (validateCompiled, validationRefusals)
import PreludeSource (elaboratePackageFiles)
import Utils (Result (..), bindResult, mapResult)

runOverlay :: Maybe FilePath -> FilePath -> IO ()
runOverlay cli tmp = withOverlay tmp $ \work binary -> do
    packageCases cli work binary
    mappedPackageCases cli work binary
    standaloneStdCases work binary
    graphCases work binary
    providerCounts work binary
    cases work binary

withOverlay :: FilePath -> (FilePath -> FilePath -> IO ()) -> IO ()
withOverlay tmp use = do
    hSetBuffering stdout LineBuffering
    let entry = "lib/elaborate/moduledriver.tersus"
        dev = "dev/native_snapshot"
    adapter <- readFile (dev </> "moduleslice.tersus")
    driver <- readFile (dev </> "moduledriver.tersus")
    capture <- readFile (dev </> "capture.tersus")
    graph <- readFile (dev </> "packagegraph.tersus")
    frontend <- overlayFrontend dev
    let sources = [(entry, driver), ("lib/elaborate/moduleslice.tersus", adapter),
                   ("lib/elaborate/capture.tersus", capture), ("lib/elaborate/packagegraph.tersus", graph)]
        snapshot = Host.Snapshot (Host.resolverFromFiles (sources ++ frontend)) entry False
    started <- getMonotonicTimeNSec
    let phase name = do
            now <- getMonotonicTimeNSec
            putStrLn ("OVERLAY_PHASE " ++ name ++ " elapsed_ms=" ++ show ((now - started) `div` 1000000))
    phase "frontend"
    compiled <- require (compileModulesUsing bootstrapLoader (compileLibPackageWith bootstrapLoader) snapshot)
    phase "link"
    linked <- require (lowerCompiledPackage compiled)
    phase "proof-preparation"
    refused <- validationRefusals (oneMarkerEach linked) >>= require
    phase "proof-complete"
    unless (null refused) (fail ("proof failures: " ++ show (length refused) ++ "\n" ++ unlines refused))
    erased <- require (erasedModuleProgram (withoutGeneric linked))
    owned <- require (ownedModuleProgram erased)
    phase "native-emission"
    ir <- llvmOfOwned owned >>= require
    bracket (mkdtemp (tmp </> "tersus-module-snapshot-")) removeDirectoryRecursive $ \work -> do
        let binary = work </> "probe"
        buildFreestanding True binary ir >>= require
        auditFreestandingBinary binary >>= require
        use work binary

capturePackage :: FilePath -> FilePath -> Host.Snapshot -> IO (LoadRequest, String, LoadResponse)
capturePackage binary root = capturePackageWithRoots binary root Map.empty

capturePackageWithRoots :: FilePath -> FilePath -> Map.Map String FilePath -> Host.Snapshot -> IO (LoadRequest, String, LoadResponse)
capturePackageWithRoots binary root roots snap =
    captureNativePackage binary root "main.tersus" Host.defaultLoadOptions { Host.packageRoots = roots } snap

captureNativePackage :: FilePath -> FilePath -> FilePath -> Host.LoadOptions -> Host.Snapshot -> IO (LoadRequest, String, LoadResponse)
captureNativePackage binary dir entryName options snap = do
    let request = Host.loadRequest LoadPackage snap
        emptyResolver = (Host.resolverFromFiles []) { Host.resolverDirs = Map.empty, Host.resolverOptions = options }
    nativeInput <- require (writeLoadRequest (request { lrEntry = Nothing, lrResolver = emptyResolver }))
    actual <- runPackageCommand "native package request" binary [dir, entryName, "native"] nativeInput
    reply <- require (readLoadResponseBytes request (Bytes.lines (Bytes.pack actual)) `bindResult` loadTransportMatches True)
    pure (request, actual, reply)

runPackageCommand :: String -> FilePath -> [String] -> String -> IO String
runPackageCommand label executable args input = do
    result <- timeout 300000000 (runCommandWithInputFull executable args input)
    case result of
        Just (ExitSuccess, out, "") -> pure out
        Just (code, out, err) -> fail (label ++ ": " ++ show (code, take 240 out, err))
        Nothing -> fail (label ++ ": timed out")

overlayFrontend :: FilePath -> IO [(FilePath, String)]
overlayFrontend dev = do
    let entry = "lib/elaborate/elaborate.tersus"
        provider = "lib/elaborate/sourceprovider.tersus"
        driverCall = "if runElaborator() != 0 { return 1; };\n"
    implementation <- readFile (dev </> "sourceprovider.tersus")
    declarations <- case lookup entry elaboratePackageFiles of
        Just body | driverCall `isSuffixOf` body -> pure (take (length body - length driverCall) body)
        _ -> fail "elaborator entry driver changed"
    pure ((entry, declarations) : (provider, implementation) : filter ((`notElem` [entry, provider]) . fst) elaboratePackageFiles)

compareWire :: FilePath -> FilePath -> FilePath -> LoadRequest -> IO String
compareWire overlay seed frontend request = do
    input <- require (writeLoadRequest request)
    let reply exe args = do
            result <- timeout 30000000 (runCommandWithInputFull exe args input)
            case result of
                Just (ExitSuccess, out, "") -> pure out
                _ -> fail ("wire comparison failed for " ++ exe ++ ": " ++ take 240 (show result))
    old <- reply seed []
    new <- reply frontend []
    dev <- reply overlay ["", "", "wire"]
    unless (old == new && new == dev) (fail "F0, rebuilt frontend, and overlay wire responses differ")
    pure new

nativeLoad :: FilePath -> FilePath -> LoadRequest -> IO (Maybe (ExitCode, String, String))
nativeLoad binary root request = do
    let emptyResolver = (Host.resolverFromFiles []) { Host.resolverDirs = Map.empty }
    input <- require (writeLoadRequest (request { lrEntry = Nothing, lrResolver = emptyResolver }))
    timeout 30000000 (runCommandWithInputFull binary [root, "main.tersus", "native"] input)

nativeReply :: FilePath -> FilePath -> LoadRequest -> IO String
nativeReply binary root request = do
    result <- nativeLoad binary root request
    case result of
        Just (ExitSuccess, out, "") -> pure out
        _ -> fail ("native load intake failed: " ++ take 400 (show result))

require :: Result a String -> IO a
require (Ok value) = pure value
require (Error err) = fail err

cases :: FilePath -> FilePath -> IO ()
cases work binary = do
    let root = work </> "fixture"
        selected = root </> "selected"
        unrelated = root </> "unrelated"
        entry = selected </> "z.tersus"
        poison = unrelated </> "broken.tersus"
        capture path = Host.captureFilesystemInput Host.defaultLoadOptions path Nothing
        assertProbe label dir input answer = do
            out <- timeout 15000000 (runCommandWithInputFull binary [dir] input)
            unless (out == Just answer) (fail (label ++ ": " ++ show out))
            putStrLn ("PASS: " ++ label)
        oracle = do
            (resolver, _, _) <- capture entry >>= either fail pure
            listing <- maybe (fail "host did not list selected module") pure (Host.resolverListDir resolver selected)
            let files = Map.filterWithKey (\file _ -> takeDirectory file == selected) (Host.resolverFiles resolver)
                onlyModule = resolver { Host.resolverDirs = Map.singleton selected listing, Host.resolverFiles = files }
            unless (Map.size files == 3) (fail ("unexpected host file set " ++ show (Map.keys files)))
            request <- require (writeLoadRequest (LoadRequest LoadGraph False onlyModule Nothing []))
            pure (unlines (dropWhile (not . isPrefixOf "noPrelude ") (lines request)))
    mapM_ createDirectory [root, selected, unrelated, selected </> "z-dir", selected </> "a-dir"]
    writeFile (root </> "package.tersus") "noPrelude = true;\n"
    writeFile entry "return 7;\n"
    writeFile (selected </> "caf\233\nsource.tersus") "// \955\r\n"
    writeFile (selected </> "a.tersus") ""
    Bytes.writeFile (selected </> "z-dir" </> "nested.tersus") (Bytes.pack "\255")
    Bytes.writeFile (selected </> "ignore.txt") (Bytes.pack "\255")
    Bytes.writeFile poison (Bytes.pack "\255")
    expected <- oracle
    assertProbe "exact selected Snap maps and ordered Dir entries" selected expected (ExitSuccess, "equal\n", "")
    Bytes.writeFile poison (Bytes.pack "\253\254")
    changed <- oracle
    unless (expected == changed) (fail "host slice changed after unrelated edit")
    assertProbe "unrelated and nested source contents never enter the snapshot" selected changed (ExitSuccess, "equal\n", "")
    assertProbe "missing selected directory fails without partial Snap" (root </> "missing") "" (ExitSuccess, "", "-2\n")
    Bytes.writeFile entry (Bytes.pack "\255")
    refused <- capture entry
    case refused of Left _ -> pure (); Right _ -> fail "host accepted invalid UTF-8"
    assertProbe "invalid selected UTF-8 fails without partial Snap" selected "" (ExitSuccess, "", "-84\n")
    writeFile entry "return 7;\n"
    let listingControl want = do
            (resolver, _, _) <- capture entry >>= either fail pure
            actual <- maybe (fail "host did not list controls") pure (Host.resolverListDir resolver selected)
            unless (actual == want) (fail ("host listing: expected " ++ show want ++ ", got " ++ show actual))
        expectedDirs = ["a-dir", "z-dir"]
        expectedFiles = ["a.tersus", "caf\233\nsource.tersus", "ignore.txt", "pipe.txt", "z.tersus"]
    pipe <- fsBytes (selected </> "pipe.txt")
    Posix.createNamedPipe pipe 0o600
    listingControl (expectedDirs, expectedFiles)
    withPipe <- oracle
    assertProbe "nonregular non-source entry is listed like the host and not read" selected withPipe (ExitSuccess, "equal\n", "")
    dangling <- fsBytes (selected </> "dangling.txt")
    bracket (Posix.createSymbolicLink (Bytes.pack "absent") dangling) (const (Posix.removeLink dangling)) $ \() -> do
        listingControl (expectedDirs, expectedFiles)
        putStrLn "PASS: host omits a dangling symlink and lists the FIFO"
        assertProbe "native refuses unresolved classification instead of silently omitting an entry" selected "" (ExitSuccess, "", "-5\n")
    let backslash = selected </> "zz\\literal.tersus"
    bracket (writeFile backslash "") (const (removeFile backslash)) $ \() ->
        assertProbe "source basename that would alias a normalized key is refused" selected "" (ExitSuccess, "", "-22\n")
    parent <- fsBytes (selected ++ "/")
    existing <- fsBytes entry
    Posix.createLink existing (parent <> Bytes.pack "zz\255.txt")
    writeFile (selected </> "zz\\literal.txt") "not source"
    listingControl (expectedDirs, expectedFiles ++ ["zz\\literal.txt", "zz\xdcff.txt"])
    unless (Host.normalizePath (selected </> "zz\\literal.txt") == selected </> "zz/literal.txt")
        (fail "host resolver no longer normalizes backslash as a separator in keys")
    putStrLn "PASS: host listing preserves backslash and surrogate-escaped raw bytes; key normalization does not preserve backslash"
    assertProbe "native refuses invalid UTF-8 in a listing rather than building incompatible Snap text" selected "" (ExitSuccess, "", "-84\n")

graphCases :: FilePath -> FilePath -> IO ()
graphCases work binary = do
    seed <- cachedFrontendSeed >>= require
    frontend <- sourceElaboratorExecutable >>= require
    let root = work </> "app"
        leaf = root </> "geo"
        entry = root </> "main.tersus"
        marker = root </> "package.tersus"
        compareGraph label expected = do
            snapshot <- Host.captureSnapshot Host.defaultLoadOptions entry Nothing >>= either fail pure
            let request = Host.loadRequest LoadGraph snapshot
            raw <- compareWire binary seed frontend request
            answer <- require (readLoadResponseBytes request (Bytes.lines (Bytes.pack raw)))
            let wire = case answer of
                    LoadedGraph graph -> unlines (("entry " ++ Host.renderModuleId (graphEntryModule graph)) :
                        [unwords ("module" : map Host.renderModuleId (gmId m : gmDependencies m)) | m <- graphModules graph])
                    NotLoaded message -> "notLoaded\n" ++ message ++ "\n"
                    _ -> "unexpected host loader response\n"
            actual <- nativeReply binary root request
            unless (actual == raw) (fail (label ++ ": native graph wire differs from host wire"))
            unless (expected `isInfixOf` wire) (fail (label ++ ": unexpected host graph: " ++ wire))
            putStrLn ("PASS: " ++ label)
        graphRequest = LoadRequest LoadGraph False (Host.resolverFromFiles []) Nothing []
        checkIntake label expected = do
            out <- nativeLoad binary root graphRequest
            unless (out == Just expected) (fail (label ++ ": expected " ++ show expected ++ ", got " ++ show out))
            putStrLn ("PASS: " ++ label)
    mapM_ createDirectory [root, leaf]
    writeFile marker "noPrelude = true;\n"
    writeFile (leaf </> "geo.tersus") "struct Point { x: Int };\n"
    writeFile entry "import app::geo { Point };\nreturn 7;\n"
    compareGraph "fresh native Snap produces the same graph nodes and edges as the host snapshot"
        "entry app\nmodule app::geo\nmodule app app::geo\n"
    writeFile entry "import app::geo { Missing };\nreturn 7;\n"
    compareGraph "native Snap and host snapshot produce the same missing-name refusal"
        "name Missing is not declared there; it declares: Point"
    writeFile entry "import app::absent;\nreturn 7;\n"
    compareGraph "native Snap preserves the missing-module refusal" "\"absent\" is not a module of package app"
    writeFile entry "import app::geo;\nreturn 7;\n"
    bracket_ (writeFile (root </> "geo.tersus") "struct Other { x: Int };\n") (removeFile (root </> "geo.tersus")) $
        compareGraph "native Snap preserves the root-file versus module ambiguity" "ambiguous import: \"geo\""
    let base = root </> "base"
    createDirectory base
    writeFile (leaf </> "geo.tersus") "import app::base;\nstruct Point { x: Int };\n"
    writeFile (base </> "base.tersus") "import app::geo;\nstruct Origin { x: Int };\n"
    compareGraph "native Snap preserves the module-cycle refusal" "module import cycle:"
    writeFile (root </> "package.tersus") "noPrelude = false;\n"
    checkIntake "prelude-enabled packages are outside the capture scope" (ExitSuccess, "1\n", "unsupported package marker\nnot an elaboration request\n")
    writeFile (root </> "package.tersus") "noPrelude = true;\n"
    writeFile entry "import other::geo;\nreturn 7;\n"
    compareGraph "unmapped missing package keeps the ordinary refusal" "package \"other\" not found:"
    writeFile (leaf </> "geo.tersus") "struct Point { x: Int };\n"
    createDirectory (leaf </> "nested")
    writeFile entry "import app::geo::nested;\nreturn 7;\n"
    compareGraph "nested directory keeps the ordinary non-module diagnostic" "deeper nesting is not a module"
    writeFile (leaf </> "nested" </> "package.tersus") "noPrelude = true;\n"
    checkIntake "nested marker is refused by dev capture" (ExitSuccess, "1\n", "unsupported module layout\nnot an elaboration request\n")

packageCases :: Maybe FilePath -> FilePath -> FilePath -> IO ()
packageCases cli work binary = do
    seed <- cachedFrontendSeed >>= require
    hostFrontend <- sourceElaboratorExecutable >>= require
    let root = work </> "package-reply" </> "app"
        leaf = root </> "geo"
        entry = root </> "main.tersus"
        entryModule = Host.ModuleId "app" Nothing
        leafModule = Host.ModuleId "app" (Just "geo")
        baseModule = Host.ModuleId "app" (Just "base")
        base = root </> "base"
        unused = root </> "unused"
        leafSource = "import app::base { pair };\nfn twice(x: Int) -> Int [{ }] [{ }] { return pair(x); };\n"
        run = runPackageCommand
        captureReply = capturePackage binary root
        snapshot = Host.captureSnapshot Host.defaultLoadOptions entry Nothing >>= either fail pure
        compareReply :: String -> (LoadResponse -> IO ()) -> IO ()
        compareReply label verify = do
            snap <- snapshot
            (request, actual, reply) <- captureReply snap
            expected <- compareWire binary seed hostFrontend request
            unless (actual == expected) (fail (label ++ ": unequal package response bytes (host " ++ show (length expected)
                ++ ", native " ++ show (length actual) ++ "); first differing record: "
                ++ show (take 1 (dropWhile (uncurry (==)) (zip (lines expected) (lines actual))))))
            verify reply
            putStrLn ("PASS: " ++ label)
    mapM_ createDirectory [work </> "package-reply", root, leaf, base, unused]
    writeFile (root </> "package.tersus") "noPrelude = true;\n"
    writeFile (base </> "base.tersus") "fn pair(x: Int) -> Int [{ }] [{ }] { return x + x; };\n"
    Bytes.writeFile (unused </> "unused.tersus") (Bytes.pack "\255")
    writeFile (leaf </> "geo.tersus") leafSource
    writeFile entry "import app::geo { twice };\nreturn twice(7);\n"
    compareReply "transitive native and host replies match and lower all three modules without reading the invalid sibling" $ \reply -> case reply of
        LoadedModules [(baseId, [], grandchild@(Accepted (Just _) _ _)), (leafId, leafDeps, child@(Accepted (Just _) _ _)),
                       (rootId, rootDeps, parent@(Accepted (Just _) _ _))]
            | baseId == baseModule && leafId == leafModule && rootId == entryModule
              && leafDeps == [baseModule] && rootDeps == [leafModule, baseModule] ->
                mapM_ (void . require . lowerAccepted) [grandchild, child, parent]
        _ -> fail ("expected three accepted lowering results in dependency order: " ++ take 240 (show reply))
    forM_ cli $ \hostCli -> do
        let hostExe = work </> "host-package"
            nativeExe = work </> "native-package"
            rejectedExe = work </> "rejected-package"
            buildNative output = do
                snap <- snapshot
                (request, _, reply) <- captureReply snap
                buildFromReply snap request reply output
        nativeIr <- buildNative nativeExe >>= require
        hostIr <- run "host CLI llvm" hostCli ["--freestanding-checked", "llvm", entry] ""
        unless (hostIr == nativeIr ++ "\n") (fail "native package reply changed LLVM bytes")
        putStrLn ("PASS: native package reply produces the same " ++ show (length nativeIr) ++ " LLVM bytes as the host CLI")
        buildOutput <- run "host CLI build" hostCli ["--freestanding-checked", "build", entry, "-o", hostExe] ""
        unless (null buildOutput) (fail ("unexpected host build output: " ++ take 80 buildOutput))
        mapM_ (\exe -> auditFreestandingBinary exe >>= require) [nativeExe, hostExe]
        hostRun <- run "host package executable" hostExe [] ""
        nativeRun <- run "native package executable" nativeExe [] ""
        unless (nativeRun == hostRun && nativeRun == "14\n") (fail ("unexpected package outputs: " ++ show (hostRun, nativeRun)))
        putStrLn "PASS: both checked freestanding executables pass the ELF audit and exit 0 with stdout 14"
        bracket_ (writeFile (leaf </> "geo.tersus") "import app::base { pair };\nfn twice(x: Int) -> Int [{ }] [{ affirm return = 13; }] { return pair(x); };\n")
            (writeFile (leaf </> "geo.tersus") leafSource) $ do
                existed <- doesPathExist rejectedExe
                unless (not existed) (fail "invalid-proof output already exists")
                rejected <- buildNative rejectedExe
                published <- doesPathExist rejectedExe
                case rejected of
                    Error err | not published && "Validation failed: Could not prove:" `isPrefixOf` err
                        && "return = 13" `isInfixOf` err -> putStrLn ("PASS: invalid native-reply proof did not publish an executable: " ++ err)
                    _ -> fail ("expected a proof refusal with no executable, got " ++ show published ++ ": " ++ take 240 (show rejected))
    goodSnapshot <- snapshot
    bracket_ (Bytes.writeFile (leaf </> "geo.tersus") (Bytes.pack "\255"))
        (writeFile (leaf </> "geo.tersus") leafSource) $ do
        (request, _, reply) <- capturePackage binary root goodSnapshot
        case compilePackageReply goodSnapshot request reply of
            Error "invalid package source UTF-8" -> putStrLn "PASS: demanded invalid UTF-8 is refused as NotLoaded before output"
            _ -> fail "invalid UTF-8 did not receive the typed native capture refusal"
    writeFile entry "import app::geo { Missing };\nreturn 7;\n"
    compareReply "native and host package responses have the exact resolver refusal" $ \reply -> case reply of
        NotLoaded message | "name Missing is not declared there; it declares: twice" `isInfixOf` message -> pure ()
        _ -> fail ("expected refusal for the missing selected name, got " ++ take 240 (show reply))

mappedPackageCases :: Maybe FilePath -> FilePath -> FilePath -> IO ()
mappedPackageCases cli work binary = do
    f0 <- cachedFrontendSeed >>= require
    let base = work </> "mapped"
        root = base </> "project" </> "app"
        external = base </> "deps" </> "vendor-v1"
        api = external </> "api"
        entry = root </> "main.tersus"
        body = api </> "api.tersus"
        roots = Map.singleton "vendor" external
        source = "import vendor::api { bump };\nreturn bump(4);\n"
        good = "fn bump(x: Int) -> Int [{ }] [{ }] { return x + 1; };\n"
        compareReply label mapping check = do
            (resolver, path, _) <- Host.captureFilesystemInput
                (Host.defaultLoadOptions { Host.packageRoots = mapping }) entry Nothing >>= either fail pure
            let snap = Host.Snapshot resolver path False
            (request, native, reply) <- capturePackageWithRoots binary root mapping snap
            wire <- require (writeLoadRequest request)
            expected <- runPackageCommand "host F0 package request" f0 [] wire
            unless (expected == native) (fail (label ++ ": different package reply at record "
                ++ show (1 + length (takeWhile (uncurry (==)) (zip (lines expected) (lines native))))))
            _ <- check reply
            putStrLn ("PASS: " ++ label ++ " (" ++ show (length native) ++ " reply bytes)")
            pure (snap, request, reply, native)
        refuses part reply = case reply of
            NotLoaded msg | part `isInfixOf` msg -> pure ()
            _ -> fail ("expected " ++ show part ++ ", got " ++ take 350 (show reply))
        accepted reply = case reply of
            LoadedModules [(Host.ModuleId "vendor" (Just "api"), [], imported@(Accepted (Just _) _ _)),
                           (Host.ModuleId "app" Nothing, [Host.ModuleId "vendor" (Just "api")], own@(Accepted (Just _) _ _))] ->
                mapM_ (void . require . lowerAccepted) [imported, own]
            _ -> fail ("expected accepted vendor::api and app, got " ++ take 350 (show reply))
    mapM_ createDirectory [base, base </> "project", root, base </> "deps", external, api, external </> "unused"]
    mapM_ (\dir -> writeFile (dir </> "package.tersus") "noPrelude = true;\n") [root, external]
    writeFile entry source
    writeFile body good
    let poison = external </> "unused" </> "unused.tersus"
    Bytes.writeFile poison (Bytes.pack "\255")
    (snap, request, reply, firstBytes) <- compareReply "mapped external root loads without reading the invalid sibling" roots accepted
    Bytes.writeFile poison (Bytes.pack "\254\255")
    (_, _, _, afterPoison) <- compareReply "changing unread invalid sibling preserves the package reply" roots accepted
    unless (afterPoison == firstBytes) (fail "changing the invalid sibling changed the package reply bytes")
    forM_ cli $ \hostCli -> do
        let exe = base </> "mapped.exe"
            denied = base </> "false.exe"
            args = ["--package-root", "vendor=" ++ external, "--freestanding-checked"]
        ir <- buildFromReply snap request reply exe >>= require
        ordinary <- runPackageCommand "mapped host LLVM" hostCli (args ++ ["llvm", entry]) ""
        unless (ordinary == ir ++ "\n") (fail "mapped native package changed LLVM bytes")
        auditFreestandingBinary exe >>= require
        actual <- runPackageCommand "mapped checked executable" exe [] ""
        unless (actual == "5\n") (fail ("mapped executable returned " ++ show actual))
        putStrLn ("PASS: mapped package matches " ++ show (length ir) ++ " LLVM bytes; audited ELF prints 5")
        bracket_ (writeFile body "fn bump(x: Int) -> Int [{ }] [{ affirm return = 13; }] { return x + 1; };\n")
            (writeFile body good) $ do
            (badSnap, badRequest, badReply, _) <- compareReply "false imported contract keeps exact package reply" roots accepted
            refused <- buildFromReply badSnap badRequest badReply denied
            published <- doesPathExist denied
            let noBuild = case refused of
                    Error msg -> "Validation failed: Could not prove:" `isPrefixOf` msg && "return = 13" `isInfixOf` msg
                    Ok _ -> False
            unless (noBuild && not published) (fail ("false imported proof did not stop publication: " ++ show refused))
            hostRefusal <- timeout 900000000 (runCommandWithInputFull hostCli (args ++ ["build", entry, "-o", denied]) "")
            case (refused, hostRefusal) of
                (Error msg, Just (ExitFailure _, "", err)) | msg ++ "\n" == err -> pure ()
                _ -> fail ("ordinary false imported proof diagnostic differs: " ++ show hostRefusal)
            doesPathExist denied >>= \exists -> unless (not exists) (fail "ordinary false proof published an executable")
            putStrLn "PASS: false imported proof matches the host refusal and publishes nothing"
    void (compareReply "unmapped external root is not eligible" Map.empty (refuses "package \"vendor\" not found:"))
    void (compareReply "missing mapped root keeps the exact requested-root diagnostic" (Map.singleton "vendor" (base </> "missing"))
        (refuses "no package.tersus in requested root"))
    writeFile entry "import vendor::api { Missing };\nreturn 7;\n"
    void (compareReply "mapped missing-name diagnostic is exact" roots (refuses "name Missing is not declared there; it declares: bump"))
    writeFile entry (source ++ "fn origin() -> Int { return 2; };\n")
    writeFile body "import app { origin };\nfn bump(x: Int) -> Int { return origin() + x; };\n"
    void (compareReply "previously loaded app is not eligible from an unrelated importer" roots (refuses "package \"app\" not found:"))
    void (compareReply "explicit mapping back to app preserves the cross-package cycle" (Map.insert "app" root roots) (refuses "module import cycle:"))
    writeFile body good
    let geo = root </> "geo"
    mapM_ createDirectory [geo, geo </> "sub"]
    writeFile (geo </> "geo.tersus") "fn point() -> Int { return 2; };\n"
    Bytes.writeFile (geo </> "sub" </> "sub.tersus") (Bytes.pack "\255")
    writeFile entry "import app::geo::sub;\nreturn 7;\n"
    void (compareReply "nested directory metadata preserves the F0 deeper-nesting refusal" roots (refuses "deeper nesting is not a module"))
    writeFile entry source
    bracket_ (writeFile (external </> "package.tersus") "noPrelude = true;\nList = api::Bump;\n")
        (writeFile (external </> "package.tersus") "noPrelude = true;\n") $ do
        (resolver, path, _) <- Host.captureFilesystemInput
            (Host.defaultLoadOptions { Host.packageRoots = roots }) entry Nothing >>= either fail pure
        (_, _, badMarkerReply) <- capturePackageWithRoots binary root roots (Host.Snapshot resolver path False)
        refuses "unsupported package marker" badMarkerReply
        putStrLn "PASS: ordinary mapped package root still refuses protocol bindings in package.tersus"

standaloneStdCases :: FilePath -> FilePath -> IO ()
standaloneStdCases work binary = do
    f0 <- cachedFrontendSeed >>= require
    entry <- canonicalizePath ("dev" </> "stack-exec" </> "stack-exec.tersus")
    stdRoot <- canonicalizePath ("lib" </> "std")
    let entryDir = takeDirectory entry
        entryName = takeFileName entry
        base = work </> "standalone-std"
        compareStandalone label maybeStd check = do
            let opts = Host.defaultLoadOptions { Host.noPrelude = True, Host.installedStdRoot = maybeStd }
            (resolver, path, _) <- Host.captureFilesystemInput opts entry Nothing >>= either fail pure
            let snap = Host.Snapshot resolver path False
                request = case maybeStd of
                    Just _ -> Host.loadRequest LoadPackage snap
                    Nothing -> LoadRequest LoadPackage False resolver (Just (path, False)) []
                emptyResolver = (Host.resolverFromFiles []) { Host.resolverDirs = Map.empty, Host.resolverOptions = opts }
            nativeInput <- require (writeLoadRequest (request { lrEntry = Nothing, lrResolver = emptyResolver }))
            native <- runPackageCommand "native standalone std request" binary [entryDir, entryName, "native"] nativeInput
            reply <- require (readLoadResponseBytes request (Bytes.lines (Bytes.pack native)) `bindResult` loadTransportMatches True)
            wire <- require (writeLoadRequest request)
            expected <- runPackageCommand "host F0 standalone std request" f0 [] wire
            unless (expected == native) (fail (label ++ ": different package reply at record "
                ++ show (1 + length (takeWhile (uncurry (==)) (zip (lines expected) (lines native))))))
            _ <- check reply
            putStrLn ("PASS: " ++ label ++ " (" ++ show (length native) ++ " reply bytes)")
        refuses part reply = case reply of
            NotLoaded msg | part `isInfixOf` msg -> pure ()
            _ -> fail ("expected " ++ show part ++ ", got " ++ take 350 (show reply))
        wordMod = Host.ModuleId "std" (Just "word")
        sysMod = Host.ModuleId "std" (Just "sys")
        entryMod = Host.ModuleId "" Nothing
    createDirectory base
    compareStandalone "unmodified dev/stack-exec/stack-exec.tersus matches host F0 reply byte-for-byte including nonempty ownership"
        (Just stdRoot) $ \reply -> case reply of
            LoadedModules [(m1, [], r1@(Accepted (Just _) _ _)),
                           (m2, [d2], r2@(Accepted (Just _) _ _)),
                           (m3, d3, r3@(Accepted (Just _) _ _))]
                | m1 == wordMod && m2 == sysMod && d2 == wordMod && m3 == entryMod && d3 == [sysMod, wordMod] -> do
                    let sysOwned = maybe 0 (Map.size . transportOwnership) (acceptedOwnership r2)
                        entryOwned = maybe 0 (Map.size . transportOwnership) (acceptedOwnership r3)
                    unless (sysOwned > 0 && entryOwned > 0)
                        (fail ("expected nonempty ownership facts on std::sys and entry, got " ++ show (sysOwned, entryOwned)))
                    mapM_ (void . require . lowerAccepted) [r1, r2, r3]
                    putStrLn ("PASS: verified nonempty ownership transport at handoff (std::sys=" ++ show sysOwned ++ " types, entry=" ++ show entryOwned ++ " types)")
            _ -> fail ("expected std::word, std::sys, and standalone entry modules, got " ++ take 350 (show reply))
    compareStandalone "unmapped std refuses standalone source with exact host diagnostic"
        Nothing (refuses "package \"std\" is not configured for standalone source")
    compareStandalone "missing std root refuses with exact host diagnostic"
        (Just (base </> "missing-std")) (refuses "no package.tersus in requested root")
    let badSyntax = base </> "std-bad-syntax"
        badBinding = base </> "std-bad-binding"
        preludeStd = base </> "std-prelude"
    mapM_ createDirectory [badSyntax, badBinding, preludeStd]
    writeFile (badSyntax </> "package.tersus") "bogus = 1;\n"
    compareStandalone "malformed std marker syntax matches exact host diagnostic"
        (Just badSyntax) (refuses "package configuration:")
    writeFile (badBinding </> "package.tersus") "noPrelude = true;\nList = missing::List;\n"
    compareStandalone "malformed std protocol binding matches exact host binding diagnostic"
        (Just badBinding) (refuses "the binding of List names missing")
    writeFile (preludeStd </> "package.tersus") "noPrelude = false;\n"
    do
        let opts = Host.defaultLoadOptions { Host.noPrelude = True, Host.installedStdRoot = Just preludeStd }
        (resolver, path, _) <- Host.captureFilesystemInput opts entry Nothing >>= either fail pure
        (_, _, reply) <- captureNativePackage binary entryDir entryName opts (Host.Snapshot resolver path False)
        refuses "unsupported package marker" reply
        putStrLn "PASS: prelude-enabled std marker is refused before directory capture"
    do
        let opts = Host.defaultLoadOptions { Host.noPrelude = True, Host.packageRoots = Map.singleton "std" stdRoot }
        (resolver, path, _) <- Host.captureFilesystemInput
            (Host.defaultLoadOptions { Host.noPrelude = True, Host.installedStdRoot = Just stdRoot }) entry Nothing >>= either fail pure
        let request = Host.loadRequest LoadPackage (Host.Snapshot resolver path False)
            emptyResolver = (Host.resolverFromFiles []) { Host.resolverDirs = Map.empty, Host.resolverOptions = opts }
        wire <- require (writeLoadRequest (request { lrEntry = Nothing, lrResolver = emptyResolver }))
        refused <- timeout 30000000 (runCommandWithInputFull binary [entryDir, entryName, "native"] wire)
        case refused of
            Just (ExitSuccess, "1\n", err) | "not an elaboration request" `isInfixOf` err ->
                putStrLn "PASS: std mapped as general --package-root is refused"
            _ -> fail ("expected malformed refusal for std in packageRoots, got " ++ show refused)

buildFromReply :: Host.Snapshot -> LoadRequest -> LoadResponse -> FilePath -> IO (Result String String)
buildFromReply snap expected reply output = case owned of
    Error err -> pure (Error err)
    Ok program -> do
        emitted <- llvmOfOwned program
        case emitted of
            Error err -> pure (Error err)
            Ok ir -> mapResult (const ir) <$> buildFreestanding True output ir
  where
    owned = compilePackageReply snap expected reply `bindResult` lowerCompiledPackage `bindResult` \linked ->
        case validateCompiled (oneMarkerEach linked) of
            Error err -> Error ("Validation failed: " ++ err)
            Ok () -> erasedModuleProgram (withoutGeneric linked) `bindResult` ownedModuleProgram

compilePackageReply :: Host.Snapshot -> LoadRequest -> LoadResponse -> Result CompiledPackage String
compilePackageReply snap expected reply = compileModulesUsing loader noCatalog snap
  where
    loader request
        | request == expected = reply
        | otherwise = NotLoaded "native package probe: unexpected load request"
    noCatalog = Error "the selected no-prelude package has no std imports"

providerCounts :: FilePath -> FilePath -> IO ()
providerCounts work binary = forM_ [1, 4, 8 :: Int] $ \depth -> do
    let root = work </> ("depth" ++ show depth)
        package = "chain"
        dir = root </> package
        entry = dir </> "main.tersus"
        marker = dir </> "package.tersus"
        modules = ["m" ++ show i | i <- [1 .. depth]]
        paths = entry : [dir </> m </> (m ++ ".tersus") | m <- modules]
    mapM_ createDirectory (root : dir : map (dir </>) modules)
    writeFile marker "noPrelude = true;\n"
    writeFile entry "import chain::m1;\nreturn 7;\n"
    forM_ (zip [1 .. depth] (drop 1 paths)) $ \(i, path) ->
        writeFile path ((if i < depth then "import chain::m" ++ show (i + 1) ++ ";\n" else "") ++ "fn value() -> Int { return 1; };\n")
    (resolver, _, _) <- Host.captureFilesystemInput Host.defaultLoadOptions entry Nothing >>= either fail pure
    unless (Map.keysSet (Host.resolverFiles resolver) == Map.keysSet (Map.fromList [(p, ()) | p <- marker : paths]))
        (fail "unexpected host capture in counter fixture")
    result <- timeout 15000000 (runCommandWithInputFull binary [dir, "main.tersus", "counts"] "")
    unless (result == Just (ExitSuccess, show (length paths) ++ "\n", ""))
        (fail ("unexpected provider source count: " ++ show result))
    putStrLn ("PASS: depth " ++ show depth ++ " captures exactly " ++ show (length paths) ++ " bodies through the typed provider")

fsBytes :: FilePath -> IO Bytes.ByteString
fsBytes path = do
    encoding <- getFileSystemEncoding
    Foreign.withCString encoding path Bytes.packCString
