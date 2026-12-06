{-# LANGUAGE PatternSynonyms #-}

module Main (main) where

import Control.Exception (bracket)
import Control.Monad (forM, unless)
import Data.List (isInfixOf, isPrefixOf, isSuffixOf)
import qualified Data.Map.Strict as Map
import GHC.Clock (getMonotonicTimeNSec)
import System.Directory (canonicalizePath, getTemporaryDirectory, removeDirectoryRecursive)
import System.Exit (ExitCode (..))
import System.FilePath ((</>), takeDirectory, takeFileName)
import System.IO (BufferMode (LineBuffering), hSetBuffering, stdout)
import System.Posix.Temp (mkdtemp)
import System.Timeout (timeout)

import Bootstrap (llvmOfOwned)
import DataCodec (quote)
import DevToolHarness (buildReceiptRequest, frameUnit, parseFramedUnits, require, runTool)
import ElaborateRequest (LoadKind (..), LoadRequest (lrEntry, lrResolver), writeLoadRequest)
import ElaboratorTool (bootstrapLoader)
import Freestanding (auditFreestandingBinary, buildFreestanding)
import LibPackage (compileLibPackageWith, libPackage)
import qualified Mir as M
import MirCopies (withoutGeneric)
import MirCopiesNameProfile (nameProfilePrefix)
import MirData (readCheckedLowered)
import MirPass (programData)
import qualified Modules as Host
import Native (runCommandWithInputFull)
import PackageCompile (compileModulesUsing, lowerCompiledPackage)
import Pipeline (erasedModuleProgram, oneMarkerEach, ownedModuleProgram)
import PreludeSource (elaboratePackageFiles, toolPackageFiles)
import Seed (cachedSeed)
import Types (Type (..))
import ValidatorNative (validationRefusals)

main :: IO ()
main = do
    hSetBuffering stdout LineBuffering
    tmp <- getTemporaryDirectory
    bracket (mkdtemp (tmp </> "tersus-link-receipt-")) removeDirectoryRecursive $ \work -> do
        let receiptBin = work </> "link-receipt"
            handoffBin = work </> "ownership-handoff"
            movesBin = work </> "mir-moves"
            snapBin = work </> "native-snapshot"
        buildProvenFreestanding "link-receipt" True receiptBin =<< linkReceiptSources
        buildProvenFreestanding "ownership-handoff" True handoffBin =<< ownershipHandoffSources
        buildProvenFreestanding "mir-moves" False movesBin =<< mirMovesSources
        buildProvenFreestanding "native-snapshot" False snapBin =<< nativeSnapshotSources
        e0Bin <- cachedSeed >>= require
        auditFreestandingBinary e0Bin >>= require
        putStrLn ("PASS: audited pinned E0 (" ++ e0Bin ++ ")")
        (liveFinishedUnits, liveLinkedMir) <- liveStackExecLinkDifferential snapBin handoffBin movesBin e0Bin receiptBin
        negativeReceiptAndSpawnControls receiptBin movesBin liveFinishedUnits liveLinkedMir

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
    putStrLn ("PASS: built, proved (0 refusals), and ELF-audited " ++ label
        ++ (if checked then " (checked allocator)" else " (freestanding system allocator)"))

linkReceiptSources :: IO ([(FilePath, String)], FilePath)
linkReceiptSources = do
    let prefix = "lib/receiptprobe/"
    receipt <- readFile ("dev" </> "link-receipt" </> "receipt.tersus")
    driver <- readFile ("dev" </> "link-receipt" </> "driver.tersus")
    let files = toolPackageFiles ++ [(prefix ++ "package.tersus", ""), (prefix ++ "receipt.tersus", receipt), (prefix ++ "driver.tersus", driver)]
    pure (files, prefix ++ "driver.tersus")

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

liveStackExecLinkDifferential :: FilePath -> FilePath -> FilePath -> FilePath -> FilePath -> IO ([(Host.ModuleId, String)], String)
liveStackExecLinkDifferential snapBin handoffBin movesBin e0Bin receiptBin = do
    entry <- canonicalizePath ("dev" </> "stack-exec" </> "stack-exec.tersus")
    stdRoot <- canonicalizePath ("lib" </> "std")
    let entryDir = takeDirectory entry
        entryName = takeFileName entry
        opts = Host.defaultLoadOptions { Host.noPrelude = True, Host.installedStdRoot = Just stdRoot }
    -- Host oracle (comparison only)
    (hostResolver, hostPath, _) <- Host.captureFilesystemInput opts entry Nothing >>= either fail pure
    let hostSnap = Host.Snapshot hostResolver hostPath False
        request = Host.loadRequest LoadPackage hostSnap
        emptyResolver = (Host.resolverFromFiles []) { Host.resolverDirs = Map.empty, Host.resolverOptions = opts }

    -- Step 1: Live native capture on unmodified dev/stack-exec/stack-exec.tersus + lib/std
    nativeInput <- require (writeLoadRequest (request { lrEntry = Nothing, lrResolver = emptyResolver }))
    liveReply <- runTool "live native-snapshot" snapBin [entryDir, entryName, "native"] nativeInput
    putStrLn ("PASS: step 1 live native-snapshot captured " ++ show (length liveReply) ++ " bytes")

    -- Step 2: Live native ownership handoff
    handoffOut <- runTool "live ownership-handoff" handoffBin [] liveReply
    checkedUnits <- parseFramedUnits handoffOut
    unless (length checkedUnits == 3) (fail ("expected 3 checked units, got " ++ show (length checkedUnits)))
    putStrLn "PASS: step 2 live ownership-handoff produced 3 checked units"

    -- Step 3: Live native mir-moves (pass finish-lowered) per unit
    finishedUnits <- forM checkedUnits $ \(modId, checkedText) -> do
        let req = "pass finish-lowered\nprogram " ++ show (length (lines checkedText)) ++ "\n"
                ++ checkedText ++ nameProfilePrefix [checkedText]
        finishedText <- runTool ("live mir-moves on " ++ show (Host.renderModuleId modId)) movesBin [] req
        pure (modId, finishedText)
    putStrLn "PASS: step 3 live mir-moves finished all 3 units"

    -- Step 4: Live E0 pass link (explicit libCount = 0 because explicit --std-root is not cached installed std)
    let linkReqBody = "merge-copies " ++ show (length finishedUnits) ++ " 0 record\n"
            ++ concatMap frameUnit finishedUnits
        linkReq = "pass link\n" ++ linkReqBody ++ nameProfilePrefix [linkReqBody]
    e0LinkedText <- runTool "live E0 pass link" e0Bin [] linkReq
    putStrLn ("PASS: step 4 live E0 pass link produced " ++ show (length e0LinkedText) ++ " bytes")

    -- Step 5: Live native link-receipt (checkedReceipt + explicit libCount=0 + progCaptureStorage guard)
    let receiptReq = buildReceiptRequest 0 finishedUnits e0LinkedText
    spawnCheckReq <- runTool "live native link-receipt" receiptBin [] receiptReq
    unless ("pass check-spawns\nprogram " `isPrefixOf` spawnCheckReq)
        (fail ("unexpected link-receipt output header: " ++ take 120 spawnCheckReq))
    let firstTwo = take 2 (lines spawnCheckReq)
    unless (length (words (firstTwo !! 1)) == 2)
        (fail ("expected zero thread library functions for libCount=0, got: " ++ show (firstTwo !! 1)))
    putStrLn "PASS: step 5 live link-receipt verified checkedReceipt, explicit libCount=0, and capture-storage guard"

    -- Step 6: Live native mir-moves (pass check-spawns)
    finalLinkedText <- runTool "live native mir-moves check-spawns" movesBin [] (spawnCheckReq ++ nameProfilePrefix [spawnCheckReq])
    finalLowered <- require (readCheckedLowered finalLinkedText)
    let finalProg = M.lowProgram finalLowered
    finalCanonical <- require (programData finalProg)

    -- Oracle comparison against ordinary host lowerCompiledPackage (stop before proof/erasure/emission/publication)
    hostCompiled <- require (compileModulesUsing bootstrapLoader libPackage hostSnap)
    hostLinkedProg <- require (lowerCompiledPackage hostCompiled)
    hostCanonical <- require (programData hostLinkedProg)
    unless (Map.null (M.progCaptureStorage hostLinkedProg))
        (fail ("unexpected non-empty host progCaptureStorage on stack-exec: " ++ show (Map.keys (M.progCaptureStorage hostLinkedProg))))
    unless (finalProg == hostLinkedProg)
        (fail "linked M.Program AST mismatch vs ordinary host lowerCompiledPackage")
    unless (finalCanonical == hostCanonical)
        (fail "canonical linked MIR3 mismatch vs ordinary host lowerCompiledPackage")
    let ownCount = maybe (-1) Map.size (M.progOwnership finalProg)
        protoCount = Map.size (M.progProtocols finalProg)
    putStrLn ("PASS: step 6 post-link check-spawns + canonical linked MIR3 matches host lowerCompiledPackage byte-for-byte ("
        ++ show (length finalCanonical) ++ " bytes, protocols=" ++ show protoCount ++ ", owned=" ++ show ownCount
        ++ ", host progCaptureStorage=0; stopped before proof/erasure/emission/publication)")
    pure (finishedUnits, e0LinkedText)

negativeReceiptAndSpawnControls :: FilePath -> FilePath -> [(Host.ModuleId, String)] -> String -> IO ()
negativeReceiptAndSpawnControls receiptBin movesBin liveFinishedUnits liveLinkedMir = do
    -- Control 1: Lost checked ownership on real linked stack-exec MIR3
    liveLinkedLow <- require (readCheckedLowered liveLinkedMir)
    let lostOwnProg = (M.lowProgram liveLinkedLow) { M.progOwnership = Nothing }
    lostOwnMir <- require (programData lostOwnProg)
    expectRefusal "lost checked ownership" receiptBin
        (buildReceiptRequest 0 liveFinishedUnits lostOwnMir)
        "the linker changed checked ownership transport"
    putStrLn "PASS: control lost checked ownership refused with zero MIR forwarded"

    -- Control 2: Invented checked ownership when inputs are unchecked
    let baseUnitProg = M.Program
            { M.progTypes = Map.empty
            , M.progFunctions = Map.empty
            , M.progMain = emptyMain
            , M.progGenerics = Map.empty
            , M.progInvariants = Map.empty
            , M.progBounded = Map.empty
            , M.progInstances = Map.empty
            , M.progCaptureStorage = Map.empty
            , M.progProtocols = Map.empty
            , M.progOwnership = Nothing
            }
        uncheckedMirRes = programData baseUnitProg
        checkedEmptyMirRes = programData (baseUnitProg { M.progOwnership = Just Map.empty })
    uncheckedMir <- require uncheckedMirRes
    checkedEmptyMir <- require checkedEmptyMirRes
    expectRefusal "invented checked ownership" receiptBin
        (buildReceiptRequest 0 [(Host.ModuleId "u" Nothing, uncheckedMir)] checkedEmptyMir)
        "the linker changed checked ownership transport"
    putStrLn "PASS: control invented checked ownership refused with zero MIR forwarded"

    -- Control 3: Altered protocol provider and dropped protocol provider
    let withCopy prov = baseUnitProg { M.progProtocols = Map.singleton "Copy" prov, M.progOwnership = Just Map.empty }
    inCopyMir <- require (programData (withCopy "std$core$ownership$Copy"))
    alteredCopyMir <- require (programData (withCopy "evil$Copy"))
    expectRefusal "altered protocol provider" receiptBin
        (buildReceiptRequest 0 [(Host.ModuleId "u" Nothing, inCopyMir)] alteredCopyMir)
        "the linker changed checked protocol providers"
    expectRefusal "dropped protocol provider" receiptBin
        (buildReceiptRequest 0 [(Host.ModuleId "u" Nothing, inCopyMir)] checkedEmptyMir)
        "the linker changed checked protocol providers"
    putStrLn "PASS: controls altered and dropped protocol providers refused with zero MIR forwarded"

    -- Control 4: Left-biased Map.unions protocol precedence (first input wins)
    inFirstMir <- require (programData (withCopy "first$Copy"))
    inSecondMir <- require (programData (withCopy "second$Copy"))
    expectRefusal "wrong protocol union precedence" receiptBin
        (buildReceiptRequest 0 [(Host.ModuleId "a" Nothing, inFirstMir), (Host.ModuleId "b" Nothing, inSecondMir)] inSecondMir)
        "the linker changed checked protocol providers"
    goodUnionOut <- runTool "left-biased protocol union acceptance" receiptBin []
        (buildReceiptRequest 0 [(Host.ModuleId "a" Nothing, inFirstMir), (Host.ModuleId "b" Nothing, inSecondMir)] inFirstMir)
    unless ("pass check-spawns\n" `isPrefixOf` goodUnionOut)
        (fail "expected left-biased protocol union to pass")
    putStrLn "PASS: control left-biased protocol union precedence matches Map.unions"

    -- Control 5: Explicit cached std::thread triggers failed spawn validation in mir-moves (zero MIR forwarded)
    let spawnName = "<std$thread$thread$Thread>::spawn"
        threadUnitProg = baseUnitProg
            { M.progBounded = Map.singleton spawnName (M.BoundedFn [] [] [] [] [])
            , M.progOwnership = Just Map.empty
            }
        badSpawnFn = M.Function
            { M.fnName = spawnName ++ "[bad]"
            , M.fnParams = [M.Local 1]
            , M.fnReturns = Just TInt
            , M.fnLocals = Map.fromList
                [ (M.Local 0, M.LocalDecl TInt Nothing)
                , (M.Local 1, M.LocalDecl (TRef TInt) (Just "r"))
                ]
            , M.fnBlocks = Map.singleton (M.BlockId 0)
                (M.BasicBlock [M.Assign (M.Local 0) (M.Use (M.Const (M.CInt 0)))] M.Return)
            , M.fnSizeParams = []
            , M.fnTypeParams = []
            , M.fnBorrowed = []
            , M.fnMutBorrowed = []
            , M.fnFrom = []
            , M.fnSpec = M.emptySpec
            }
        badSpawnLinked = baseUnitProg
            { M.progFunctions = Map.singleton (M.fnName badSpawnFn) badSpawnFn
            , M.progOwnership = Just Map.empty
            }
    threadUnitMir <- require (programData threadUnitProg)
    badSpawnLinkedMir <- require (programData badSpawnLinked)
    spawnReq <- runTool "receipt with explicit cached std::thread (libCount=1)" receiptBin []
        (buildReceiptRequest 1 [(Host.ModuleId "std" (Just "thread"), threadUnitMir)] badSpawnLinkedMir)
    unless (quote spawnName `isInfixOf` (lines spawnReq !! 1))
        (fail ("expected spawn library function in check-spawns header, got: " ++ show (lines spawnReq !! 1)))
    expectRefusal "failed post-link spawn validation" movesBin
        (spawnReq ++ nameProfilePrefix [spawnReq])
        "Move error: Thread::spawn is given a &Int, which can hold a reference: a thread cannot hold a reference"
    putStrLn "PASS: control explicit cached std::thread (libCount=1) triggers mir-moves check-spawns refusal with zero MIR forwarded"

    -- Control 6: Module named std::thread in own (libCount=0) does NOT confer trusted library status
    untrustedReq <- runTool "receipt with std::thread in own (libCount=0)" receiptBin []
        (buildReceiptRequest 0 [(Host.ModuleId "std" (Just "thread"), threadUnitMir)] badSpawnLinkedMir)
    unless (length (words (lines untrustedReq !! 1)) == 2)
        (fail ("module name std::thread in own (libCount=0) must NOT confer library status; got: " ++ show (lines untrustedReq !! 1)))
    putStrLn "PASS: control module name std::thread in own (libCount=0) does not confer trusted library status"

    -- Control 7: Cached std::core + packclosure refuses rather than silently dropping progCaptureStorage
    let packMain = emptyMain
            { M.fnLocals = Map.fromList
                [ (M.Local 0, M.LocalDecl TInt Nothing)
                , (M.Local 1, M.LocalDecl TInt (Just "env"))
                , (M.Local 2, M.LocalDecl TInt (Just "c"))
                ]
            , M.fnBlocks = Map.singleton (M.BlockId 0)
                (M.BasicBlock
                    [ M.Assign (M.Local 1) (M.Use (M.Const (M.CInt 0)))
                    , M.Assign (M.Local 2) (M.PackClosure (M.Copy (M.Local 1)) "thunk")
                    , M.Assign (M.Local 0) (M.Use (M.Const (M.CInt 0)))
                    ]
                    M.Return)
            }
        packLinked = baseUnitProg { M.progMain = packMain, M.progOwnership = Just Map.empty }
    packLinkedMir <- require (programData packLinked)
    expectRefusal "cached std::core with packclosure capture-storage guard" receiptBin
        (buildReceiptRequest 1 [(Host.ModuleId "std" (Just "core"), checkedEmptyMir)] packLinkedMir)
        "cached std::core capture-storage metadata is not carried on MIR3 wire"
    putStrLn "PASS: control cached std::core + packclosure refuses instead of silently dropping progCaptureStorage"

emptyMain :: M.Function
emptyMain = M.Function
    { M.fnName = "main"
    , M.fnParams = []
    , M.fnReturns = Just TInt
    , M.fnLocals = Map.singleton (M.Local 0) (M.LocalDecl TInt Nothing)
    , M.fnBlocks = Map.singleton (M.BlockId 0)
        (M.BasicBlock [M.Assign (M.Local 0) (M.Use (M.Const (M.CInt 0)))] M.Return)
    , M.fnSizeParams = []
    , M.fnTypeParams = []
    , M.fnBorrowed = []
    , M.fnMutBorrowed = []
    , M.fnFrom = []
    , M.fnSpec = M.emptySpec
    }

expectRefusal :: String -> FilePath -> String -> String -> IO ()
expectRefusal label bin input expectedSubstr = do
    res <- timeout 60000000 (runCommandWithInputFull bin [] input)
    case res of
        Just (ExitSuccess, "1\n", err) | expectedSubstr `isInfixOf` err -> pure ()
        _ -> fail (label ++ ": expected refusal containing " ++ show expectedSubstr ++ " with stdout \"1\\n\", got " ++ show res)
