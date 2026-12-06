{-# LANGUAGE PatternSynonyms #-}

module Main (main) where

import Control.Exception (bracket)
import Control.Monad (forM_, unless)
import Data.List (isInfixOf, isSuffixOf)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import GHC.Clock (getMonotonicTimeNSec)
import System.Directory (canonicalizePath, getTemporaryDirectory, removeDirectoryRecursive)
import System.Exit (ExitCode (..))
import System.FilePath ((</>), takeDirectory, takeFileName)
import System.IO (BufferMode (LineBuffering), hSetBuffering, stdout)
import System.Posix.Temp (mkdtemp)
import System.Timeout (timeout)

import AstData (writeOwnershipFactsLines)
import Bootstrap (llvmOfOwned)
import DataCodec (quote)
import DevToolHarness (parseFramedUnits, require, runTool)
import ElaborateRequest (LoadKind (..), LoadRequest (lrEntry, lrResolver), writeLoadRequest)
import ElaboratorTool (bootstrapLoader)
import Freestanding (auditFreestandingBinary, buildFreestanding)
import LibPackage (compileLibPackageWith, libPackage)
import qualified Mir as M
import MirCopies (withoutGeneric)
import MirCopiesNameProfile (nameProfilePrefix)
import MirData (readCheckedLowered, writeCheckedLowered, writeLowered)
import MirPass (programData)
import qualified Modules as Host
import Native (runCommandWithInputFull)
import PackageCompile (CompiledModule (..), CompiledPackage (..), compileModulesUsing, lowerCompiledPackage, packageLinkInputs)
import Pipeline (erasedModuleProgram, oneMarkerEach, ownedModuleProgram)
import PreludeSource (elaboratePackageFiles, toolPackageFiles)
import Types (OwnershipFacts (..), OwnershipTransport (..))
import Utils (Result (..))
import ValidatorNative (validationRefusals)

main :: IO ()
main = do
    hSetBuffering stdout LineBuffering
    tmp <- getTemporaryDirectory
    bracket (mkdtemp (tmp </> "tersus-ownership-handoff-")) removeDirectoryRecursive $ \work -> do
        let snapBin = work </> "native-snapshot"
            handoffBin = work </> "ownership-handoff"
            movesBin = work </> "mir-moves"
        buildProvenFreestanding "ownership-handoff" True handoffBin =<< ownershipHandoffSources
        buildProvenFreestanding "mir-moves" False movesBin =<< mirMovesSources
        buildProvenFreestanding "native-snapshot" False snapBin =<< nativeSnapshotSources
        liveStackExecDifferential snapBin handoffBin movesBin
        refusalAndSemanticControls handoffBin

buildProvenFreestanding :: String -> Bool -> FilePath -> ([(FilePath, String)], FilePath) -> IO ()
buildProvenFreestanding label checked output (sources, entry) = do
    started <- getMonotonicTimeNSec
    let phase name = do
            now <- getMonotonicTimeNSec
            putStrLn ("BUILD " ++ label ++ " " ++ name ++ " elapsed_ms=" ++ show ((now - started) `div` 1000000))
        snapshot = Host.Snapshot (Host.resolverFromFiles sources) entry False
    phase "frontend"
    compiled <- require (compileModulesUsing bootstrapLoader (compileLibPackageWith bootstrapLoader) snapshot)
    phase "link"
    linked <- require (lowerCompiledPackage compiled)
    phase "proof-preparation"
    refused <- validationRefusals (oneMarkerEach linked) >>= require
    phase "proof-complete"
    unless (null refused) (fail (label ++ " proof failures: " ++ show (length refused) ++ "\n" ++ unlines refused))
    erased <- require (erasedModuleProgram (withoutGeneric linked))
    owned <- require (ownedModuleProgram erased)
    phase "native-emission"
    ir <- llvmOfOwned owned >>= require
    buildFreestanding checked output ir >>= require
    auditFreestandingBinary output >>= require
    putStrLn ("PASS: built, proved (0 refusals), and ELF-audited " ++ label ++ (if checked then " (checked allocator)" else " (freestanding system allocator)"))

nativeSnapshotSources :: IO ([(FilePath, String)], FilePath)
nativeSnapshotSources = do
    let entry = "lib/elaborate/moduledriver.tersus"
        dev = "dev/native_snapshot"
        elEntry = "lib/elaborate/elaborate.tersus"
        elProv = "lib/elaborate/sourceprovider.tersus"
        driverCall = "if runElaborator() != 0 { return 1; };\n"
    adapter <- readFile (dev </> "moduleslice.tersus")
    driver <- readFile (dev </> "moduledriver.tersus")
    capture <- readFile (dev </> "capture.tersus")
    graph <- readFile (dev </> "packagegraph.tersus")
    providerImpl <- readFile (dev </> "sourceprovider.tersus")
    declarations <- case lookup elEntry elaboratePackageFiles of
        Just body | driverCall `isSuffixOf` body -> pure (take (length body - length driverCall) body)
        _ -> fail "elaborator entry driver changed"
    let frontend = (elEntry, declarations) : (elProv, providerImpl) : filter ((`notElem` [elEntry, elProv]) . fst) elaboratePackageFiles
        extra =
            [ (entry, driver)
            , ("lib/elaborate/moduleslice.tersus", adapter)
            , ("lib/elaborate/capture.tersus", capture)
            , ("lib/elaborate/packagegraph.tersus", graph)
            ]
    pure (extra ++ frontend, entry)

ownershipHandoffSources :: IO ([(FilePath, String)], FilePath)
ownershipHandoffSources = do
    let prefix = "lib/handoffprobe/"
    handoff <- readFile ("dev" </> "ownership-handoff" </> "handoff.tersus")
    driver <- readFile ("dev" </> "ownership-handoff" </> "driver.tersus")
    let files = toolPackageFiles ++ [(prefix ++ "package.tersus", ""), (prefix ++ "handoff.tersus", handoff), (prefix ++ "driver.tersus", driver)]
    pure (files, prefix ++ "driver.tersus")

mirMovesSources :: IO ([(FilePath, String)], FilePath)
mirMovesSources = do
    let prefix = "lib/movesprobe/"
    driver <- readFile ("dev" </> "mir-moves" </> "driver.tersus")
    let files = toolPackageFiles ++ [(prefix ++ "package.tersus", ""), (prefix ++ "driver.tersus", driver)]
    pure (files, prefix ++ "driver.tersus")

liveStackExecDifferential :: FilePath -> FilePath -> FilePath -> IO ()
liveStackExecDifferential snapBin handoffBin movesBin = do
    entry <- canonicalizePath ("dev" </> "stack-exec" </> "stack-exec.tersus")
    stdRoot <- canonicalizePath ("lib" </> "std")
    let entryDir = takeDirectory entry
        entryName = takeFileName entry
        opts = Host.defaultLoadOptions { Host.noPrelude = True, Host.installedStdRoot = Just stdRoot }
    -- Host oracle (comparison only): compile from the same unmodified source via ordinary host path
    (hostResolver, hostPath, _) <- Host.captureFilesystemInput opts entry Nothing >>= either fail pure
    let hostSnap = Host.Snapshot hostResolver hostPath False
        request = Host.loadRequest LoadPackage hostSnap
        emptyResolver = (Host.resolverFromFiles []) { Host.resolverDirs = Map.empty, Host.resolverOptions = opts }
    -- Live native capture (empty resolver, real source on disk, zero host snapshot)
    nativeInput <- require (writeLoadRequest (request { lrEntry = Nothing, lrResolver = emptyResolver }))
    liveReply <- runTool "live native-snapshot on dev/stack-exec/stack-exec.tersus" snapBin [entryDir, entryName, "native"] nativeInput
    putStrLn ("PASS: captured live native package reply (" ++ show (length liveReply) ++ " bytes)")

    -- Feed exact live native reply straight into audited native ownership-handoff binary
    handoffOut <- runTool "native ownership-handoff on live reply" handoffBin [] liveReply
    nativeUnits <- parseFramedUnits handoffOut
    unless (length nativeUnits == 3) (fail ("expected 3 checked units, got " ++ show (length nativeUnits)))

    -- Host comparison oracle for checked per-unit MIR before finishLowered and packageLinkInputs after finishLowered
    hostCompiled <- require (compileModulesUsing bootstrapLoader libPackage hostSnap)
    hostLinkUnits <- require (packageLinkInputs hostCompiled)
    let hostMods = compiledModules hostCompiled
    unless (length hostMods == 3 && length hostLinkUnits == 3)
        (fail ("expected 3 host modules, got " ++ show (length hostMods, length hostLinkUnits)))

    forM_ (zip3 nativeUnits hostMods hostLinkUnits) $ \((nMod, nCheckedText), hMod, (hLinkMod, hLinkProg)) -> do
        let modStr = Host.renderModuleId nMod
        unless (nMod == compiledModuleId hMod && nMod == hLinkMod)
            (fail ("module order/id mismatch: " ++ show (nMod, compiledModuleId hMod, hLinkMod)))
        -- 1. Compare exact canonical checked per-unit MIR before finishLowered
        hLowered <- require (compiledLowered hMod)
        hCheckedText <- require (writeCheckedLowered hLowered)
        nLowered <- require (readCheckedLowered nCheckedText)
        nCanonicalChecked <- require (writeCheckedLowered nLowered)
        unless (nLowered == hLowered)
            (fail ("checked Lowered AST mismatch in module " ++ modStr))
        unless (nCanonicalChecked == hCheckedText)
            (fail ("canonical checked MIR3 mismatch in module " ++ modStr))
        unless (nCheckedText == hCheckedText)
            (fail ("raw wire checked MIR3 mismatch in module " ++ modStr))
        let ownCount = maybe (-1) Map.size (M.progOwnership (M.lowProgram nLowered))
            protoCount = Map.size (M.progProtocols (M.lowProgram nLowered))
        putStrLn ("PASS: checked pre-finishLowered MIR3 byte-exact for module " ++ show modStr
            ++ " (" ++ show (length nCheckedText) ++ " bytes, protocols=" ++ show protoCount ++ ", owned=" ++ show ownCount ++ ")")

        -- 2. Feed native checked unit straight into audited native mir-moves (pass finish-lowered)
        let movesReq = "pass finish-lowered\nprogram " ++ show (length (lines nCheckedText)) ++ "\n"
                ++ nCheckedText ++ nameProfilePrefix [nCheckedText]
        nFinishedText <- runTool ("native mir-moves on " ++ show modStr) movesBin [] movesReq
        nFinishedLowered <- require (readCheckedLowered nFinishedText)
        let nFinishedProg = M.lowProgram nFinishedLowered
            captureKeys = Map.keys (M.progCaptureStorage hLinkProg)
        unless (null captureKeys)
            (fail ("unexpected host captureStorage keys on stack-exec unit " ++ modStr ++ ": " ++ show captureKeys))
        unless (nFinishedProg == hLinkProg)
            (fail ("post-finishLowered Program mismatch vs packageLinkInputs in module " ++ modStr))
        nFinishedData <- require (programData nFinishedProg)
        hFinishedData <- require (programData hLinkProg)
        unless (nFinishedData == hFinishedData)
            (fail ("canonical post-finishLowered programData mismatch in module " ++ modStr))
        putStrLn ("PASS: native mir-moves matches packageLinkInputs byte-for-byte for module " ++ show modStr
            ++ " (" ++ show (length nFinishedData) ++ " canonical bytes; host progCaptureStorage=0)")

    -- Explicit check on the 3 stack-exec units' ownership counts (verifying std::sys imported types did NOT leak into entry)
    let unitOwnCounts = [maybe (-1) Map.size (M.progOwnership (M.lowProgram l)) | (_, txt) <- nativeUnits, Ok l <- [readCheckedLowered txt]]
    unless (unitOwnCounts == [0, 4, 0])
        (fail ("expected ownership counts [std::word=0, std::sys=4, entry=0], got " ++ show unitOwnCounts))
    putStrLn "PASS: live ownership filtering verified (std::word=0 checked-empty, std::sys=4 declared, entry=0 no imported leak)"

refusalAndSemanticControls :: FilePath -> IO ()
refusalAndSemanticControls handoffBin = do
    -- Build minimal raw lowered MIR3 units directly via ordinary host oracle for focused refusal controls
    let mkUnit src = do
            let snap = Host.sourceSnapshot (Host.defaultLoadOptions { Host.noPrelude = True }) src
            compiled <- require (compileModulesUsing bootstrapLoader libPackage snap)
            case compiledModules compiled of
                [m] -> do
                    l <- require (compiledLowered m)
                    raw <- require (writeLowered l)
                    pure (l, raw)
                ms -> fail ("expected 1 module in control fixture, got " ++ show (length ms))

    (baseLow, baseRaw) <- mkUnit "struct Local { x: Int };\nreturn 0;\n"
    (_, genRaw) <- mkUnit "struct Boxed<T> { value: T };\nreturn 0;\n"

    let singleReq modName rawMir maybeOwnLines =
            "pass ownership-handoff " ++ quote modName ++ "\n"
                ++ "mir " ++ show (length (lines rawMir)) ++ "\n" ++ rawMir
                ++ case maybeOwnLines of
                    Nothing -> "ownership none\n"
                    Just ls -> "ownership data " ++ show (length ls) ++ "\n" ++ unlines ls
        emptyFacts = OwnershipFacts Nothing Nothing Nothing Nothing
        mkFactsLines protos owns = require (writeOwnershipFactsLines (OwnershipTransport (Map.fromList protos) (Map.fromList owns)))

    -- Control 1: Absent ownership vs checked empty ownership
    let noStructSrc = "return 42;\n"
    (_, emptyRaw) <- mkUnit noStructSrc
    absentOut <- runTool "control absent ownership" handoffBin [] (singleReq "m" emptyRaw Nothing)
    absentLow <- require (readCheckedLowered absentOut)
    unless (M.progOwnership (M.lowProgram absentLow) == Nothing && not ("\nownership " `isInfixOf` absentOut))
        (fail "absent ownership must keep progOwnership = Nothing")
    emptyOwnLines <- mkFactsLines [] []
    checkedEmptyOut <- runTool "control checked-empty ownership" handoffBin [] (singleReq "m" emptyRaw (Just emptyOwnLines))
    checkedEmptyLow <- require (readCheckedLowered checkedEmptyOut)
    unless (M.progOwnership (M.lowProgram checkedEmptyLow) == Just Map.empty && "\nownership 0\n" `isInfixOf` checkedEmptyOut)
        (fail "checked-empty ownership must emit ownership 0 and progOwnership = Just Map.empty")
    putStrLn "PASS: control absent ownership (Nothing) vs checked-empty ownership (Just Map.empty / ownership 0)"

    -- Control 2: Malformed ownership records (version 1, wrong root kind, truncated/bad 6-tuple, unknown role, duplicate keys)
    expectRefusal "malformed version-1 header" handoffBin
        (singleReq "m" emptyRaw (Just ["tersus-ast 1 ownership", "EntriesEnd", "EntriesEnd", "OwnershipFacts 0 1", "root 2"]))
        "AstData: malformed ownership facts"
    expectRefusal "malformed wrong root kind" handoffBin
        (singleReq "m" emptyRaw (Just ["tersus-ast 2 ownership", "EntriesEnd", "root 0"]))
        "AstData: malformed ownership facts"
    expectRefusal "malformed unknown protocol role" handoffBin
        (singleReq "m" emptyRaw (Just
            [ "tersus-ast 2 ownership"
            , "NameEnd", "NamePart \"Bogus\" 0"
            , "NameEnd", "NamePart \"m$Bogus\" 2"
            , "NamesEnd", "NamesCons 3 4"
            , "NamesEntry 1 5", "EntriesEnd", "EntriesCons 6 7"
            , "EntriesEnd", "OwnershipFacts 8 9", "root 10"
            ]))
        "AstData: malformed ownership facts"
    expectRefusal "malformed incomplete ownership 6-tuple" handoffBin
        (singleReq "m" emptyRaw (Just
            [ "tersus-ast 2 ownership"
            , "EntriesEnd"
            , "NameEnd", "NamePart \"Local\" 1"
            , "NamesEnd"
            , "NameEnd", "NamesCons 4 3"
            , "NameEnd", "NamesCons 6 5"
            , "NameEnd", "NamesCons 8 7"
            , "NameEnd", "NamesCons 10 9"
            , "NameEnd", "NamesCons 12 11"
            , "NameEnd", "NamesCons 14 13"
            , "NamesEntry 2 15", "EntriesEnd", "EntriesCons 16 17"
            , "OwnershipFacts 0 18", "root 19"
            ]))
        "AstData: malformed ownership facts"
    expectRefusal "malformed half-populated drop pair" handoffBin
        (singleReq "m" emptyRaw (Just
            [ "tersus-ast 2 ownership"
            , "EntriesEnd"
            , "NameEnd", "NamePart \"Local\" 1"
            , "NamesEnd"
            , "NameEnd", "NamesCons 4 3"
            , "NameEnd", "NamesCons 6 5"
            , "NameEnd", "NamesCons 8 7"
            , "NameEnd", "NamesCons 10 9"
            , "NameEnd", "NamesCons 12 11"
            , "NameEnd", "NamePart \"DropProv\" 14", "NamesCons 15 13"
            , "NameEnd", "NamesCons 17 16"
            , "NamesEntry 2 18", "EntriesEnd", "EntriesCons 19 20"
            , "OwnershipFacts 0 21", "root 22"
            ]))
        "AstData: malformed ownership facts"
    putStrLn "PASS: controls malformed ownership records (v1, wrong root, unknown role, 6-tuple, half-populated pair) refused"

    -- Control 3: Multiple protocol providers
    multiProtoLines <- mkFactsLines [("Drop", ["a$Drop", "b$Drop"])] []
    expectRefusal "multiple protocol providers" handoffBin
        (singleReq "m" emptyRaw (Just multiProtoLines))
        "Type error: the protocol Drop has more than one provider"
    putStrLn "PASS: control multiple protocol providers refused with exact Lowering.withFacts error"

    -- Control 4: Missing local coverage (both concrete struct and generic struct)
    expectRefusal "missing concrete declared type coverage" handoffBin
        (singleReq "modA" baseRaw (Just emptyOwnLines))
        "in module modA: the ownership facts omit the declared types Local"
    expectRefusal "missing generic declared type coverage" handoffBin
        (singleReq "modG" genRaw (Just emptyOwnLines))
        "in module modG: the ownership facts omit the declared types Boxed"
    putStrLn "PASS: controls missing local coverage (concrete Local and generic Boxed) refused with exact PackageCompile error"

    -- Control 5: Imported ownership filtered out while declared, nested, and instance ('<') ownership preserved
    let withNested = baseLow { M.lowNested = Set.insert "Local$Inner" (M.lowNested baseLow) }
    nestedRaw <- require (writeLowered withNested)
    mixedOwnLines <- mkFactsLines
        [("Copy", ["std$core$ownership$Copy"])]
        [ ("Local", emptyFacts)
        , ("Local$Inner", OwnershipFacts (Just "std$core$ownership$Copy") Nothing Nothing Nothing)
        , ("other$Imported", OwnershipFacts (Just "std$core$ownership$Copy") Nothing Nothing Nothing)
        , ("other$Boxed<Int>", OwnershipFacts (Just "std$core$ownership$Copy") Nothing Nothing Nothing)
        ]
    mixedOut <- runTool "control definedHere selection" handoffBin [] (singleReq "modMix" nestedRaw (Just mixedOwnLines))
    mixedLow <- require (readCheckedLowered mixedOut)
    let keptKeys = maybe [] Map.keys (M.progOwnership (M.lowProgram mixedLow))
        keptProtos = Map.toList (M.progProtocols (M.lowProgram mixedLow))
    unless (keptKeys == ["Local", "Local$Inner", "other$Boxed<Int>"] && keptProtos == [("Copy", "std$core$ownership$Copy")])
        (fail ("unexpected definedHere selection: keys=" ++ show keptKeys ++ " protos=" ++ show keptProtos))
    putStrLn "PASS: control definedHere preserves declared/nested/instance rows and drops imported ownership without leaking"

expectRefusal :: String -> FilePath -> String -> String -> IO ()
expectRefusal label bin input expectedSubstr = do
    res <- timeout 60000000 (runCommandWithInputFull bin [] input)
    case res of
        Just (ExitSuccess, "1\n", err) | expectedSubstr `isInfixOf` err -> pure ()
        _ -> fail (label ++ ": expected refusal containing " ++ show expectedSubstr ++ ", got " ++ show res)
