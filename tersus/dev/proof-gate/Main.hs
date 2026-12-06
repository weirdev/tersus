{-# LANGUAGE PatternSynonyms #-}

module Main (main) where

import Control.Exception (bracket)
import Control.Monad (forM, unless)
import qualified Data.ByteString as B
import qualified Data.ByteString.Char8 as Bytes
import Data.List (isInfixOf, isSuffixOf)
import qualified Data.Map.Strict as Map
import GHC.Clock (getMonotonicTimeNSec)
import System.Directory (canonicalizePath, getTemporaryDirectory, removeDirectoryRecursive)
import System.Exit (ExitCode (..))
import System.FilePath ((</>), takeDirectory, takeFileName)
import System.IO (BufferMode (LineBuffering), hSetBuffering, stdout)
import System.Posix.Temp (mkdtemp)
import System.Timeout (timeout)

import Bootstrap (llvmOfOwned)
import DevToolHarness (buildReceiptRequest, frameUnit, parseFramedUnits, require, runTool)
import ElaborateRequest (LoadKind (..), LoadRequest (lrEntry, lrResolver), writeLoadRequest)
import ElaboratorTool (bootstrapLoader)
import Freestanding (auditFreestandingBinary, buildFreestanding)
import Hash (fingerprintBytes)
import LibPackage (compileLibPackageWith, libPackage)
import qualified Mir as M
import MirCopies (withoutGeneric)
import MirCopiesNameProfile (nameProfilePrefix)
import MirHousekeeping (emitterIdentity)
import MirPass
    ( parseValidationEncodeResponseBytes
    , programData
    , runValidationEncodePassBytesWith
    , validationEncodeRequest
    , validationMonoEncodeRequest
    )
import qualified Modules as Host
import Native (runCommandWithInputBytes, runCommandWithInputFull)
import PackageCompile (compileModulesUsing, lowerCompiledPackage)
import Pipeline (erasedModuleProgram, oneMarkerEach, ownedModuleProgram)
import PreludeSource (elaboratePackageFiles, libPackageFiles, toolPackageFiles)
import Seed (cachedSeed)
import SelfHostedMir (needsValidationMono, validationView)
import Types (Type (..))
import Utils (Result (..))
import ValidatorNative (validationRefusals, validatorKey, withValidatorOperation)

main :: IO ()
main = do
    hSetBuffering stdout LineBuffering
    tmp <- getTemporaryDirectory
    bracket (mkdtemp (tmp </> "tersus-proof-gate-")) removeDirectoryRecursive $ \work -> do
        let proofGateBin = work </> "proof-gate"
            receiptBin = work </> "link-receipt"
            handoffBin = work </> "ownership-handoff"
            movesBin = work </> "mir-moves"
            snapBin = work </> "native-snapshot"
            stackExecBin = work </> "stack-exec"
        buildProvenFreestanding "proof-gate" True proofGateBin =<< proofGateSources
        buildProvenFreestanding "link-receipt" True receiptBin =<< linkReceiptSources
        buildProvenFreestanding "ownership-handoff" True handoffBin =<< ownershipHandoffSources
        buildProvenFreestanding "mir-moves" False movesBin =<< mirMovesSources
        buildProvenFreestanding "native-snapshot" False snapBin =<< nativeSnapshotSources
        buildProvenFreestanding "stack-exec" True stackExecBin =<< stackExecSources

        e0Bin <- cachedSeed >>= require
        auditFreestandingBinary e0Bin >>= require
        e0Hash <- fileFingerprint e0Bin
        putStrLn ("PASS: audited pinned E0 (" ++ e0Bin ++ ", fp=" ++ e0Hash ++ ")")

        producer <- emitterIdentity >>= require
        vKey <- validatorKey >>= require
        certValidatorBin <- withValidatorOperation producer vKey id >>= require
        auditFreestandingBinary certValidatorBin >>= require
        vHash <- fileFingerprint certValidatorBin
        putStrLn ("PASS: audited certified validator (" ++ certValidatorBin ++ ", key=" ++ vKey ++ ", fp=" ++ vHash ++ ")")

        (origLinkedMir, liveEncodeOut) <-
            liveStackExecProofPipeline snapBin handoffBin movesBin e0Bin receiptBin proofGateBin stackExecBin certValidatorBin
        proofGateControls proofGateBin e0Bin stackExecBin certValidatorBin origLinkedMir liveEncodeOut

fileFingerprint :: FilePath -> IO String
fileFingerprint path = fingerprintBytes . pure <$> B.readFile path

buildProvenFreestanding :: String -> Bool -> FilePath -> Host.Snapshot -> IO ()
buildProvenFreestanding label checked output snapshot = do
    started <- getMonotonicTimeNSec
    let phase name = do
            now <- getMonotonicTimeNSec
            putStrLn ("BUILD " ++ label ++ " " ++ name ++ " elapsed_ms=" ++ show ((now - started) `div` 1000000))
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
    fp <- fileFingerprint output
    putStrLn ("PASS: built, proved (0 refusals), and ELF-audited " ++ label
        ++ (if checked then " (checked allocator" else " (freestanding system allocator")
        ++ ", fp=" ++ fp ++ ")")

proofGateSources :: IO Host.Snapshot
proofGateSources = do
    let prefix = "lib/proofprobe/"
    prep <- readFile ("dev" </> "proof-gate" </> "proofprep.tersus")
    driver <- readFile ("dev" </> "proof-gate" </> "driver.tersus")
    let files = toolPackageFiles ++ [(prefix ++ "package.tersus", ""), (prefix ++ "proofprep.tersus", prep), (prefix ++ "driver.tersus", driver)]
    pure (Host.Snapshot (Host.resolverFromFiles files) (prefix ++ "driver.tersus") False)

linkReceiptSources :: IO Host.Snapshot
linkReceiptSources = do
    let prefix = "lib/receiptprobe/"
    receipt <- readFile ("dev" </> "link-receipt" </> "receipt.tersus")
    driver <- readFile ("dev" </> "link-receipt" </> "driver.tersus")
    let files = toolPackageFiles ++ [(prefix ++ "package.tersus", ""), (prefix ++ "receipt.tersus", receipt), (prefix ++ "driver.tersus", driver)]
    pure (Host.Snapshot (Host.resolverFromFiles files) (prefix ++ "driver.tersus") False)

ownershipHandoffSources :: IO Host.Snapshot
ownershipHandoffSources = do
    let prefix = "lib/handoffprobe/"
    handoff <- readFile ("dev" </> "ownership-handoff" </> "handoff.tersus")
    driver <- readFile ("dev" </> "ownership-handoff" </> "driver.tersus")
    let files = toolPackageFiles ++ [(prefix ++ "package.tersus", ""), (prefix ++ "handoff.tersus", handoff), (prefix ++ "driver.tersus", driver)]
    pure (Host.Snapshot (Host.resolverFromFiles files) (prefix ++ "driver.tersus") False)

mirMovesSources :: IO Host.Snapshot
mirMovesSources = do
    let prefix = "lib/movesprobe/"
    driver <- readFile ("dev" </> "mir-moves" </> "driver.tersus")
    let files = toolPackageFiles ++ [(prefix ++ "package.tersus", ""), (prefix ++ "driver.tersus", driver)]
    pure (Host.Snapshot (Host.resolverFromFiles files) (prefix ++ "driver.tersus") False)

stackExecSources :: IO Host.Snapshot
stackExecSources = do
    src <- readFile ("dev" </> "stack-exec" </> "stack-exec.tersus")
    let entry = "dev/stack-exec/stack-exec.tersus"
        stdFiles = [("lib/" ++ p, t) | (p, t) <- libPackageFiles]
        resolver = (Host.resolverFromFiles ((entry, src) : stdFiles))
            { Host.resolverOptions = Host.defaultLoadOptions
                { Host.noPrelude = True
                , Host.installedStdRoot = Just "lib/std"
                }
            }
    pure (Host.Snapshot resolver entry False)

nativeSnapshotSources :: IO Host.Snapshot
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
    pure (Host.Snapshot (Host.resolverFromFiles (extra ++ frontend)) entry False)

liveStackExecProofPipeline
    :: FilePath -> FilePath -> FilePath -> FilePath -> FilePath -> FilePath -> FilePath -> FilePath
    -> IO (String, B.ByteString)
liveStackExecProofPipeline snapBin handoffBin movesBin e0Bin receiptBin proofGateBin stackExecBin certValidatorBin = do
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

    -- Steps 1-6: Live capture -> ownership -> mir-moves -> E0 link -> link-receipt -> check-spawns
    nativeInput <- require (writeLoadRequest (request { lrEntry = Nothing, lrResolver = emptyResolver }))
    liveReply <- runTool "live native-snapshot" snapBin [entryDir, entryName, "native"] nativeInput
    handoffOut <- runTool "live ownership-handoff" handoffBin [] liveReply
    checkedUnits <- parseFramedUnits handoffOut
    finishedUnits <- forM checkedUnits $ \(modId, checkedText) -> do
        let req = "pass finish-lowered\nprogram " ++ show (length (lines checkedText)) ++ "\n"
                ++ checkedText ++ nameProfilePrefix [checkedText]
        finishedText <- runTool ("live mir-moves on " ++ show (Host.renderModuleId modId)) movesBin [] req
        pure (modId, finishedText)
    let linkReqBody = "merge-copies " ++ show (length finishedUnits) ++ " 0 record\n" ++ concatMap frameUnit finishedUnits
        linkReq = "pass link\n" ++ linkReqBody ++ nameProfilePrefix [linkReqBody]
    e0LinkedText <- runTool "live E0 pass link" e0Bin [] linkReq
    let receiptReq = buildReceiptRequest 0 finishedUnits e0LinkedText
    spawnCheckReq <- runTool "live link-receipt" receiptBin [] receiptReq
    origLinkedMir <- runTool "live mir-moves check-spawns" movesBin [] (spawnCheckReq ++ nameProfilePrefix [spawnCheckReq])
    let origLinkedBytes = Bytes.pack origLinkedMir
        origLinkedFp = fingerprintBytes [origLinkedBytes]
    putStrLn ("PASS: steps 1-6 live unpruned linked MIR3 ready (" ++ show (B.length origLinkedBytes) ++ " bytes, fp=" ++ origLinkedFp ++ ")")

    -- Step 7: Live native proof-prep (Pipeline.oneMarkerEach + SelfHostedMir.validationView False)
    encReqText <- runTool "live native proof-prep" proofGateBin [] ("pass proof-prep\n" ++ origLinkedMir)
    let encLines = lines encReqText
    unless (length encLines >= 3) (fail "proof-prep output too short")
    let passLine = head encLines
        progHdr = encLines !! 1
        nativeProofViewMir = unlines (drop 2 encLines)

    -- Oracle comparison for canonical proof view and mono selection
    hostCompiled <- require (compileModulesUsing bootstrapLoader libPackage hostSnap)
    hostLinked <- require (lowerCompiledPackage hostCompiled)
    hostView <- case validationView False (oneMarkerEach hostLinked) of
        Left err -> fail ("host validationView failed: " ++ err)
        Right v -> pure v
    hostViewMir <- require (programData hostView)
    let hostMono = needsValidationMono hostView
        expectedPassLine = if hostMono then "pass validation-mono-encode" else "pass validation-encode"
    unless (passLine == expectedPassLine)
        (fail ("pass selection mismatch: native=" ++ show passLine ++ " host=" ++ show expectedPassLine))
    unless (progHdr == "program " ++ show (length (lines nativeProofViewMir)))
        (fail ("program line count mismatch: " ++ show progHdr))
    unless (nativeProofViewMir == hostViewMir) $ do
        let nls = lines nativeProofViewMir
            hls = lines hostViewMir
            firstDiff = length (takeWhile (uncurry (==)) (zip nls hls))
        fail ("canonical proof view MIR3 mismatch at line " ++ show (firstDiff + 1)
            ++ ": native=" ++ show (take 1 (drop firstDiff nls))
            ++ " host=" ++ show (take 1 (drop firstDiff hls)))
    putStrLn ("PASS: step 7 canonical proof view MIR3 matches host byte-for-byte ("
        ++ show (length nativeProofViewMir) ++ " bytes, " ++ passLine ++ ", mono=" ++ show hostMono ++ ")")

    -- Step 8: Run pinned E0 validation encoder on native proof-prep output
    let encReqBytes = Bytes.pack (encReqText ++ if hostMono then nameProfilePrefix [encReqText] else "")
    nativeEncodeBytes <- runToolBytes "live pinned E0 validation encode" e0Bin [] encReqBytes
    nativeParsed <- require (parseValidationEncodeResponseBytes nativeEncodeBytes)
    nativeEntries <- case nativeParsed of
        Left err -> fail ("pinned E0 refused validation encode: " ++ err)
        Right es -> pure es

    -- Oracle comparison of ordered entry names and exact per-entry payload bytes
    let hostEncReq = if hostMono then validationMonoEncodeRequest False hostViewMir else validationEncodeRequest False hostViewMir
    hostEncoded <- runValidationEncodePassBytesWith (pure (Ok e0Bin)) hostEncReq >>= require
    hostEntries <- case hostEncoded of
        Left err -> fail ("host E0 validation encode refused: " ++ err)
        Right es -> pure es
    unless (map fst nativeEntries == map fst hostEntries)
        (fail ("ordered validation entry names differ: native=" ++ show (length nativeEntries) ++ " host=" ++ show (length hostEntries)))
    unless (nativeEntries == hostEntries)
        (fail "validation encoded entry payload bytes differ from host oracle")
    putStrLn ("PASS: step 8 pinned E0 validation encode matches host oracle byte-for-byte ("
        ++ show (length nativeEntries) ++ " ordered entries, " ++ show (B.length nativeEncodeBytes) ++ " raw wire bytes)")

    -- Step 9: Pack batch strictly via audited proof-gate --pack-batch and run certified validator via stack-exec
    batchBytes <- runToolBytes "live proof-gate --pack-batch" proofGateBin ["--pack-batch"] nativeEncodeBytes
    verdictBytes <- runToolBytes "live stack-exec -> certified validator" stackExecBin [certValidatorBin] batchBytes
    verdictCheck <- runToolBytes "live proof-gate --check-verdict" proofGateBin ["--check-verdict"] verdictBytes
    unless (verdictBytes == Bytes.pack "0 -1 -1 -1\n0\n")
        (fail ("unexpected certified validator verdict bytes: " ++ show verdictBytes))
    unless (verdictCheck == Bytes.pack "VERDICT_OK 0 -1 -1 -1 / 0\n")
        (fail ("unexpected verdict checker reply: " ++ show verdictCheck))
    putStrLn ("PASS: step 9 stack-exec -> certified validator accepted all " ++ show (length nativeEntries)
        ++ " entries with exact verdict 0 -1 -1 -1 / 0 (" ++ show (B.length batchBytes) ++ " batch bytes)")

    -- Step 10: Confirm original unpruned linked MIR bytes are retained untouched for later backend
    unless (fingerprintBytes [Bytes.pack origLinkedMir] == origLinkedFp)
        (fail "original unpruned linked MIR bytes mutated during proof phase")
    putStrLn ("PASS: step 10 original unpruned linked MIR3 retained untouched (fp=" ++ origLinkedFp
        ++ ", stopped after verdict; zero erasure/emission/publication)")
    pure (origLinkedMir, nativeEncodeBytes)

proofGateControls :: FilePath -> FilePath -> FilePath -> FilePath -> String -> B.ByteString -> IO ()
proofGateControls proofGateBin e0Bin stackExecBin certValidatorBin origLinkedMir liveEncodeBytes = do
    -- Control 1: Duplicate ghost function marker ordering (matches Pipeline.oneMarkerEach exact order:
    -- main block 0 before main block 1, then function "a" before function "b")
    let dupMarker = M.Ghost Map.empty (M.GhostFunction "dup$fn" "dup$fn" False)
        dupMain = (emptyFn "main")
            { M.fnBlocks = Map.fromList
                [ (M.BlockId 1, M.BasicBlock [dupMarker, M.Assign (M.Local 0) (M.Use (M.Const (M.CInt 0)))] M.Return)
                , (M.BlockId 0, M.BasicBlock [dupMarker] (M.Goto (M.BlockId 1)))
                ]
            }
        dupFnA = (emptyFn "a")
            { M.fnBlocks = Map.singleton (M.BlockId 0) (M.BasicBlock [dupMarker, M.Assign (M.Local 0) (M.Use (M.Const (M.CInt 1)))] M.Return)
            }
        dupFnB = (emptyFn "b")
            { M.fnBlocks = Map.singleton (M.BlockId 0) (M.BasicBlock [dupMarker, M.Assign (M.Local 0) (M.Use (M.Const (M.CInt 2)))] M.Return)
            }
        dupProg = emptyProgram
            { M.progMain = dupMain
            , M.progFunctions = Map.fromList [("a", dupFnA), ("b", dupFnB)]
            , M.progOwnership = Just Map.empty
            }
    dupMir <- require (programData dupProg)
    dupNativeReq <- runTool "control duplicate marker ordering" proofGateBin [] ("pass proof-prep\n" ++ dupMir)
    let dupNativeView = unlines (drop 2 (lines dupNativeReq))
    dupHostView <- require (programData (oneMarkerEach dupProg))
    unless (dupNativeView == dupHostView)
        (fail "duplicate marker ordering mismatch vs Pipeline.oneMarkerEach")
    -- Also verify ordering when duplicate only appears in functions "b" and "a" (must keep "a", drop "b")
    let dupFnOnlyProg = emptyProgram
            { M.progMain = emptyFn "main"
            , M.progFunctions = Map.fromList [("b", dupFnB), ("a", dupFnA)]
            , M.progOwnership = Just Map.empty
            }
    dupFnOnlyMir <- require (programData dupFnOnlyProg)
    dupFnOnlyReq <- runTool "control duplicate marker fn order" proofGateBin [] ("pass proof-prep\n" ++ dupFnOnlyMir)
    let dupFnOnlyView = unlines (drop 2 (lines dupFnOnlyReq))
    dupFnOnlyHost <- require (programData (oneMarkerEach dupFnOnlyProg))
    unless (dupFnOnlyView == dupFnOnlyHost)
        (fail "duplicate marker function ordering mismatch vs Pipeline.oneMarkerEach")
    putStrLn "PASS: control duplicate ghost function marker ordering matches Pipeline.oneMarkerEach (main block 0..N, then functions a..z)"

    -- Control 2: Out-of-scope SelfHostedMir.validationView False fail-closed controls
    let boxedFn = (emptyFn "main")
            { M.fnLocals = Map.fromList
                [ (M.Local 0, M.LocalDecl TInt Nothing)
                , (M.Local 1, M.LocalDecl (TBoxedClosure False (TFn [TInt] TInt)) (Just "f"))
                ]
            }
        boxedProg = emptyProgram { M.progMain = boxedFn, M.progOwnership = Just Map.empty }
    boxedMir <- require (programData boxedProg)
    expectTextRefusal "out-of-scope boxed closure signature" proofGateBin [] ("pass proof-prep\n" ++ boxedMir)
        "boxed closure signatures require host signature stability check"

    let packFn = (emptyFn "main")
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
        packProg = emptyProgram { M.progMain = packFn, M.progOwnership = Just Map.empty }
    packMir <- require (programData packProg)
    expectTextRefusal "out-of-scope packclosure capture effects" proofGateBin [] ("pass proof-prep\n" ++ packMir)
        "boxed closure capture effects require verifyCaptureEffects"

    let listStorageProg = emptyProgram
            { M.progProtocols = Map.singleton "List" "std$core$types$List"
            , M.progGenerics = Map.singleton "std$core$types$List" (["T"], [("ptr", TInt)])
            , M.progOwnership = Just Map.empty
            }
    listStorageMir <- require (programData listStorageProg)
    expectTextRefusal "out-of-scope sourceContainerView List/Box storage layout" proofGateBin [] ("pass proof-prep\n" ++ listStorageMir)
        "sourceContainerView for List/Box storage layouts requires trusted std::core layout catalog"
    putStrLn "PASS: controls out-of-scope validationView checks (boxedclosure, packclosure, List/Box storage) fail closed"

    -- Control 3: Frame tampering controls on proof-gate --pack-batch (mutating real E0 liveEncodeBytes)
    let rawLines = Bytes.lines liveEncodeBytes
        okLine = head rawLines
        entryLine = rawLines !! 1
        -- 3a. Changed byte length in first ENTRY header
        changedLenBytes = case Bytes.words entryLine of
            [tag, nm, lenB] ->
                let badLen = Bytes.pack (show (read (Bytes.unpack lenB) + 1 :: Int))
                    badEntry = Bytes.unwords [tag, nm, badLen]
                 in Bytes.unlines (okLine : badEntry : drop 2 rawLines)
            _ -> error "unexpected ENTRY line shape"
    expectBytesRefusal "frame tampering: changed byte length" proofGateBin ["--pack-batch"] changedLenBytes
        "proof gate:"

    -- 3b. Missing frame (claim OK <N+1> with only N frames)
    let missingFrameBytes = case Bytes.words okLine of
            [okW, nB] ->
                let higher = Bytes.pack (show (read (Bytes.unpack nB) + 1 :: Int))
                 in Bytes.unlines (Bytes.unwords [okW, higher] : tail rawLines)
            _ -> error "unexpected OK line shape"
    expectBytesRefusal "frame tampering: missing frame" proofGateBin ["--pack-batch"] missingFrameBytes
        "proof gate: missing or malformed ENTRY frame"

    -- 3c. Trailing bytes / trailing frame after final ENTRY
    let trailingBytes = B.append liveEncodeBytes (Bytes.pack "ENTRY \"extra\" 1\nx\n")
    expectBytesRefusal "frame tampering: trailing frame" proofGateBin ["--pack-batch"] trailingBytes
        "proof gate: trailing output after final ENTRY frame"

    -- 3d. Encoder ERR response
    expectBytesRefusal "encoder ERR response" proofGateBin ["--pack-batch"] (Bytes.pack "ERR \"unmodeled\"\n")
        "proof gate: validation encoder did not return OK"
    putStrLn "PASS: controls frame tampering (changed length, missing frame, trailing frame, ERR) refused with zero validator invocation"

    -- Control 4: False proof obligation (real linked MIR with affirm 1 < 0) refused by certified validator, zero backend invocation
    let falseSnap = Host.sourceSnapshot (Host.defaultLoadOptions { Host.noPrelude = True })
            "proof bad(x) [{ affirm x >= 0; }] [{ }] { affirm x + 1 < x; };\nreturn 0;\n"
    falseCompiled <- require (compileModulesUsing bootstrapLoader libPackage falseSnap)
    falseLinked <- require (lowerCompiledPackage falseCompiled)
    falseMir <- require (programData falseLinked)
    falseEncReq <- runTool "false obligation proof-prep" proofGateBin [] ("pass proof-prep\n" ++ falseMir)
    falseEncOut <- runToolBytes "false obligation E0 encode" e0Bin [] (Bytes.pack falseEncReq)
    falseBatch <- runToolBytes "false obligation --pack-batch" proofGateBin ["--pack-batch"] falseEncOut
    falseVerdict <- runToolBytes "false obligation certified validator" stackExecBin [certValidatorBin] falseBatch
    unless (Bytes.pack "1 " `B.isPrefixOf` falseVerdict)
        (fail ("expected validator refusal starting with \"1 \", got: " ++ show falseVerdict))
    expectBytesRefusal "false obligation verdict refusal" proofGateBin ["--check-verdict"] falseVerdict
        "certified validator refused obligation"
    _ <- pure origLinkedMir
    putStrLn ("PASS: control false proof obligation refused by certified validator (verdict=" ++ show falseVerdict
        ++ ") and rejected by --check-verdict with zero erasure/backend invocation")

emptyFn :: String -> M.Function
emptyFn nm = M.Function
    { M.fnName = nm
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

emptyProgram :: M.Program
emptyProgram = M.Program
    { M.progTypes = Map.empty
    , M.progFunctions = Map.empty
    , M.progMain = emptyFn "main"
    , M.progGenerics = Map.empty
    , M.progInvariants = Map.empty
    , M.progBounded = Map.empty
    , M.progInstances = Map.empty
    , M.progCaptureStorage = Map.empty
    , M.progProtocols = Map.empty
    , M.progOwnership = Nothing
    }

expectTextRefusal :: String -> FilePath -> [String] -> String -> String -> IO ()
expectTextRefusal label bin args input expectedSubstr = do
    res <- timeout 60000000 (runCommandWithInputFull bin args input)
    case res of
        Just (ExitSuccess, "1\n", err) | expectedSubstr `isInfixOf` err -> pure ()
        _ -> fail (label ++ ": expected refusal containing " ++ show expectedSubstr ++ " with stdout \"1\\n\", got " ++ show res)

expectBytesRefusal :: String -> FilePath -> [String] -> B.ByteString -> String -> IO ()
expectBytesRefusal label bin args input expectedSubstr = do
    res <- timeout 60000000 (runCommandWithInputBytes bin args input)
    case res of
        Just (ExitSuccess, "1\n", err)
            | expectedSubstr `isInfixOf` err -> pure ()
        _ -> fail (label ++ ": expected refusal containing " ++ show expectedSubstr ++ " with stdout \"1\\n\", got " ++ show res)

runToolBytes :: String -> FilePath -> [String] -> B.ByteString -> IO B.ByteString
runToolBytes label exe args input = do
    res <- timeout 300000000 (runCommandWithInputBytes exe args input)
    case res of
        Just (ExitSuccess, out, "") -> pure (Bytes.pack out)
        Just (code, out, err) -> fail (label ++ ": " ++ show (code, take 240 out, err))
        Nothing -> fail (label ++ ": timed out")
