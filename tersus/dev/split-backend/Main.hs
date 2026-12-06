{-# LANGUAGE PatternSynonyms #-}

module Main (main) where

import Control.Exception (bracket)
import Control.Monad (forM, unless)
import qualified Data.ByteString as B
import qualified Data.ByteString.Char8 as Bytes
import Data.List (isInfixOf, isPrefixOf, isSuffixOf)
import qualified Data.Map.Strict as Map
import GHC.Clock (getMonotonicTimeNSec)
import System.Directory (canonicalizePath, createDirectory, getTemporaryDirectory, removeDirectoryRecursive)
import System.Environment (getArgs)
import System.Exit (ExitCode (..))
import System.FilePath ((</>), takeDirectory, takeFileName)
import System.IO (BufferMode (LineBuffering), hSetBuffering, stdout)
import System.Posix.Files (setFileMode)
import System.Posix.Temp (mkdtemp)
import System.Process (CreateProcess (..), proc)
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
import MirHousekeeping (emitterIdentity, nativeProgram)
import MirPass (programData)
import qualified Modules as Host
import Native (cachedProgram, runCommandWithInputBytes, runCommandWithInputFull, readProcessOutput)
import PackageCompile (compileModulesUsing, lowerCompiledPackage)
import Pipeline (erasedModuleProgram, oneMarkerEach, ownedModuleProgram)
import PreludeSource (elaboratePackageFiles, libPackageFiles, toolPackageFiles)
import Seed (cachedSeed)
import Types (Size (SizeAny), Type (..))
import Utils (Result (..))
import ValidatorNative (validationRefusals, validatorKey, withValidatorOperation)

data PipelineTools = PipelineTools
    { ptSnap :: FilePath
    , ptHandoff :: FilePath
    , ptMoves :: FilePath
    , ptE0 :: FilePath
    , ptReceipt :: FilePath
    , ptProofGate :: FilePath
    , ptStackExec :: FilePath
    , ptValidator :: FilePath
    , ptSplitBackend :: FilePath
    , ptSeedVerify :: FilePath
    , ptRuntimeLl :: FilePath
    , ptCheckedShimLl :: FilePath
    , ptTraceDir :: FilePath
    }

main :: IO ()
main = do
    hSetBuffering stdout LineBuffering
    args <- getArgs
    (runtimeLl, checkedShimLl, traceDir) <- case args of
        [rt, shim, tr] -> pure (rt, shim, tr)
        _ -> fail "usage: split-backend-test /abs/runtime.ll /abs/tersus_entry_checked.ll /abs/traces-dir"
    tmp <- getTemporaryDirectory
    bracket (mkdtemp (tmp </> "tersus-split-backend-run-")) removeDirectoryRecursive $ \work -> do
        let splitBin = work </> "split-backend"

        -- Always build, prove (0 refusals), and ELF-audit our new split-backend tool freshly
        buildProvenFreestanding "split-backend" True splitBin =<< splitBackendSources
        -- Build, prove (0 refusals), cache privately by content key, and independently ELF-audit the 7 upstream tools
        proofGateBin <- buildOrReuseProvenTool "proof-gate" True =<< proofGateSources
        receiptBin <- buildOrReuseProvenTool "link-receipt" True =<< linkReceiptSources
        handoffBin <- buildOrReuseProvenTool "ownership-handoff" True =<< ownershipHandoffSources
        movesBin <- buildOrReuseProvenTool "mir-moves" False =<< mirMovesSources
        snapBin <- buildOrReuseProvenTool "native-snapshot" False =<< nativeSnapshotSources
        stackExec0Bin <- buildOrReuseProvenTool "stack-exec-gen0" True =<< stackExecSources
        seedVerifyBin <- buildOrReuseProvenTool "seed-verify" True =<< seedVerifySources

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

        let tools0 = PipelineTools
                { ptSnap = snapBin
                , ptHandoff = handoffBin
                , ptMoves = movesBin
                , ptE0 = e0Bin
                , ptReceipt = receiptBin
                , ptProofGate = proofGateBin
                , ptStackExec = stackExec0Bin
                , ptValidator = certValidatorBin
                , ptSplitBackend = splitBin
                , ptSeedVerify = seedVerifyBin
                , ptRuntimeLl = runtimeLl
                , ptCheckedShimLl = checkedShimLl
                , ptTraceDir = traceDir
                }

        -- Generation 1: full live from-source rebuild of dev/stack-exec/stack-exec.tersus using predecessor stack-exec-gen0
        gen1Dir <- pure (work </> "gen1")
        createDirectory gen1Dir
        setFileMode gen1Dir 0o700
        (gen1Ir, gen1Elf, hostIr, hostElf) <- runFromSourceRebuild "gen1" tools0 gen1Dir True

        -- Compare gen1 ELF against host-built stack-exec-gen0 (same platform flags + runtime.ll + checked shim)
        gen1ElfBytes <- B.readFile gen1Elf
        hostElfBytes <- B.readFile hostElf
        gen0ElfBytes <- B.readFile stackExec0Bin
        putStrLn ("INFO: ELF sizes gen1=" ++ show (B.length gen1ElfBytes)
            ++ " host=" ++ show (B.length hostElfBytes)
            ++ " gen0=" ++ show (B.length gen0ElfBytes)
            ++ " gen1==host:" ++ show (gen1ElfBytes == hostElfBytes)
            ++ " gen1==gen0:" ++ show (gen1ElfBytes == gen0ElfBytes))
        unless (gen1ElfBytes == hostElfBytes)
            (fail "gen1 candidate ELF bytes differ from host-built stack-exec ELF with identical platform flags")
        putStrLn ("PASS: gen1 candidate ELF matches host-built stack-exec byte-for-byte ("
            ++ show (B.length gen1ElfBytes) ++ " bytes, fp=" ++ fingerprintBytes [gen1ElfBytes] ++ ")")

        -- Run existing behavioral test suite dev/stack-exec/test.py privately against audited gen1 candidate
        runBehavioralTests gen1Elf

        -- Generation 2: Self-substitution re-run replacing ONLY stack-exec with audited gen1 candidate in a fresh output dir
        gen2Dir <- pure (work </> "gen2")
        createDirectory gen2Dir
        setFileMode gen2Dir 0o700
        let tools1 = tools0 { ptStackExec = gen1Elf }
        (gen2Ir, gen2Elf, _, _) <- runFromSourceRebuild "gen2-self-sub" tools1 gen2Dir False
        gen2ElfBytes <- B.readFile gen2Elf
        unless (gen2Ir == gen1Ir && gen2Ir == hostIr)
            (fail "gen2 self-substituted IR bytes differ from gen1 / host IR")
        unless (gen2ElfBytes == gen1ElfBytes && gen2ElfBytes == hostElfBytes)
            (fail "gen2 self-substituted ELF bytes differ from gen1 / host ELF")
        putStrLn ("PASS: self-substitution gen2 matches gen1 and host byte-for-byte (IR="
            ++ show (length gen2Ir) ++ "B, ELF=" ++ show (B.length gen2ElfBytes)
            ++ "B, fp=" ++ fingerprintBytes [gen2ElfBytes] ++ ")")

        -- Controls: false proof cannot invoke split-backend/erase/emitter/Clang, plus out-of-scope backend guards
        controls tools0

runFromSourceRebuild :: String -> PipelineTools -> FilePath -> Bool -> IO (String, FilePath, String, FilePath)
runFromSourceRebuild tag tools outDir compareHost = do
    entry <- canonicalizePath ("dev" </> "stack-exec" </> "stack-exec.tersus")
    stdRoot <- canonicalizePath ("lib" </> "std")
    let entryDir = takeDirectory entry
        entryName = takeFileName entry
        opts = Host.defaultLoadOptions { Host.noPrelude = True, Host.installedStdRoot = Just stdRoot }

    (hostResolver, hostPath, _) <- Host.captureFilesystemInput opts entry Nothing >>= either fail pure
    let hostSnap = Host.Snapshot hostResolver hostPath False
        request = Host.loadRequest LoadPackage hostSnap
        emptyResolver = (Host.resolverFromFiles []) { Host.resolverDirs = Map.empty, Host.resolverOptions = opts }

    -- Steps 1-6: live capture -> ownership -> mir-moves -> E0 pass link -> link-receipt -> check-spawns
    nativeInput <- require (writeLoadRequest (request { lrEntry = Nothing, lrResolver = emptyResolver }))
    liveReply <- runTool (tag ++ " native-snapshot") (ptSnap tools) [entryDir, entryName, "native"] nativeInput
    handoffOut <- runTool (tag ++ " ownership-handoff") (ptHandoff tools) [] liveReply
    checkedUnits <- parseFramedUnits handoffOut
    finishedUnits <- forM checkedUnits $ \(modId, checkedText) -> do
        let req = "pass finish-lowered\nprogram " ++ show (length (lines checkedText)) ++ "\n"
                ++ checkedText ++ nameProfilePrefix [checkedText]
        finishedText <- runTool (tag ++ " mir-moves " ++ Host.renderModuleId modId) (ptMoves tools) [] req
        pure (modId, finishedText)
    let linkReqBody = "merge-copies " ++ show (length finishedUnits) ++ " 0 record\n" ++ concatMap frameUnit finishedUnits
        linkReq = "pass link\n" ++ linkReqBody ++ nameProfilePrefix [linkReqBody]
    e0LinkedText <- runTool (tag ++ " E0 pass link") (ptE0 tools) [] linkReq
    spawnCheckReq <- runTool (tag ++ " link-receipt") (ptReceipt tools) [] (buildReceiptRequest 0 finishedUnits e0LinkedText)
    origLinkedMir <- runTool (tag ++ " mir-moves check-spawns") (ptMoves tools) [] (spawnCheckReq ++ nameProfilePrefix [spawnCheckReq])
    let origLinkedFp = fingerprintBytes [Bytes.pack origLinkedMir]

    -- Steps 7-9: proof-prep -> E0 encode -> --pack-batch -> stack-exec -> certified validator -> --check-verdict
    encReqText <- runTool (tag ++ " proof-prep") (ptProofGate tools) [] ("pass proof-prep\n" ++ origLinkedMir)
    encOutBytes <- runToolBytes (tag ++ " E0 validation-encode") (ptE0 tools) [] (Bytes.pack encReqText)
    batchBytes <- runToolBytes (tag ++ " --pack-batch") (ptProofGate tools) ["--pack-batch"] encOutBytes
    verdictBytes <- runToolBytes (tag ++ " stack-exec -> validator") (ptStackExec tools) [ptValidator tools] batchBytes
    verdictCheck <- runToolBytes (tag ++ " --check-verdict") (ptProofGate tools) ["--check-verdict"] verdictBytes
    unless (verdictBytes == Bytes.pack "0 -1 -1 -1\n0\n" && verdictCheck == Bytes.pack "VERDICT_OK 0 -1 -1 -1 / 0\n")
        (fail (tag ++ ": unexpected certified verdict: " ++ show (verdictBytes, verdictCheck)))
    unless (fingerprintBytes [Bytes.pack origLinkedMir] == origLinkedFp)
        (fail (tag ++ ": original linked MIR mutated before backend"))
    putStrLn ("PASS: " ++ tag ++ " certified verdict 0 -1 -1 -1 / 0 (using " ++ takeFileName (ptStackExec tools)
        ++ "; retained origLinkedMir fp=" ++ origLinkedFp ++ ")")

    -- Step 10 (Split Backend): ONLY from retained origLinkedMir (never proof view or host MIR!)
    -- 10a. withoutGeneric/ABI/storage scope check + writeProgramWithGhosts -> E0 pass erase -> mergeErased -> E0 prune
    eraseReq <- runTool (tag ++ " split-erase-prep") (ptSplitBackend tools) [] ("pass split-erase-prep\n" ++ origLinkedMir)
    erasedMir1 <- runTool (tag ++ " E0 pass erase") (ptE0 tools) [] eraseReq
    let mergeHdr = "pass split-merge-erased " ++ show (length (lines origLinkedMir)) ++ " " ++ show (length (lines erasedMir1)) ++ "\n"
    pruneErasedReq <- runTool (tag ++ " split-merge-erased") (ptSplitBackend tools) [] (mergeHdr ++ origLinkedMir ++ erasedMir1)
    prunedErasedMir3 <- runTool (tag ++ " E0 prune erased") (ptE0 tools) [] pruneErasedReq

    -- 10b. expand + storage decision -> E0 prune-expand / prune
    expandReq <- runTool (tag ++ " split-expand-and-storage") (ptSplitBackend tools) [] ("pass split-expand-and-storage\n" ++ prunedErasedMir3)
    expandedMir3 <- runTool (tag ++ " E0 expand/prune") (ptE0 tools) [] expandReq

    -- 10c. ownership prep -> E0 pass ownership -> restoreOwnership -> verify prep -> E0 pass verify (strict OK\n) -> final E0 prune
    ownPrepReq <- runTool (tag ++ " split-ownership-prep") (ptSplitBackend tools) [] ("pass split-ownership-prep\n" ++ expandedMir3)
    ownedMir2 <- runTool (tag ++ " E0 pass ownership") (ptE0 tools) [] ownPrepReq
    let restoreHdr = "pass split-restore-ownership " ++ show (length (lines expandedMir3)) ++ " " ++ show (length (lines ownedMir2)) ++ "\n"
    restoredOwnedMir3 <- runTool (tag ++ " split-restore-ownership") (ptSplitBackend tools) [] (restoreHdr ++ expandedMir3 ++ ownedMir2)
    verifyReq <- runTool (tag ++ " split-verify-prep") (ptSplitBackend tools) [] ("pass split-verify-prep\n" ++ restoredOwnedMir3)
    verifyOut <- runTool (tag ++ " E0 pass verify") (ptE0 tools) [] verifyReq
    unless (verifyOut == "OK\n") (fail (tag ++ ": E0 pass verify did not return OK: " ++ show verifyOut))
    finalOwnedMir3 <- runTool (tag ++ " E0 final prune") (ptE0 tools) [] ("pass link\nprune\n" ++ restoredOwnedMir3)

    -- 10d. writeOwnedProgram -> plain E0 LLVM emission (strict output validation!)
    emitMir1 <- runTool (tag ++ " split-emit-prep") (ptSplitBackend tools) [] ("pass split-emit-prep\n" ++ finalOwnedMir3)
    emittedIr <- runTool (tag ++ " E0 plain emit") (ptE0 tools) [] emitMir1
    unless (not (null emittedIr) && emittedIr /= "1\n"
            && (";" `isPrefixOf` emittedIr || "target " `isPrefixOf` emittedIr || "define " `isPrefixOf` emittedIr || "declare " `isPrefixOf` emittedIr))
        (fail (tag ++ ": strict emitter output validation failed: " ++ take 120 emittedIr))

    -- Out-of-band host oracle comparison across canonical stages + LLVM
    (hostIr, hostElf) <- if compareHost
        then do
            hostCompiled <- require (compileModulesUsing bootstrapLoader libPackage hostSnap)
            hostLinked <- require (lowerCompiledPackage hostCompiled)
            hostErased <- require (erasedModuleProgram (withoutGeneric hostLinked))
            hostErasedData <- require (programData hostErased)
            unless (prunedErasedMir3 == hostErasedData) (failDiff (tag ++ ": canonical erased+pruned MIR3 mismatch") prunedErasedMir3 hostErasedData)
            putStrLn ("PASS: " ++ tag ++ " split erase+merge+prune matches host erasedModuleProgram byte-for-byte ("
                ++ show (length prunedErasedMir3) ++ " bytes)")

            hostExpanded <- require (nativeProgram hostErased)
            hostExpandedData <- require (programData hostExpanded)
            unless (expandedMir3 == hostExpandedData) (failDiff (tag ++ ": canonical expand+storage MIR3 mismatch") expandedMir3 hostExpandedData)
            putStrLn ("PASS: " ++ tag ++ " split expand+storage matches host nativeProgram byte-for-byte ("
                ++ show (length expandedMir3) ++ " bytes)")

            hostOwned <- require (ownedModuleProgram hostErased)
            hostOwnedData <- require (programData hostOwned)
            unless (finalOwnedMir3 == hostOwnedData) (failDiff (tag ++ ": canonical final owned+verified+pruned MIR3 mismatch") finalOwnedMir3 hostOwnedData)
            putStrLn ("PASS: " ++ tag ++ " split ownership+verify+prune matches host ownedModuleProgram byte-for-byte ("
                ++ show (length finalOwnedMir3) ++ " bytes, verify=OK)")

            hIr <- llvmOfOwned hostOwned >>= require
            unless (emittedIr == hIr) (failDiff (tag ++ ": emitted LLVM IR differs from host Bootstrap.llvmOfOwned") emittedIr hIr)
            putStrLn ("PASS: " ++ tag ++ " split plain E0 LLVM IR matches host Bootstrap.llvmOfOwned byte-for-byte ("
                ++ show (length emittedIr) ++ " bytes, fp=" ++ fingerprintBytes [Bytes.pack emittedIr] ++ ")")

            let hElf = outDir </> "host-oracle-stack-exec.elf"
            buildFreestanding True hElf hIr >>= require
            auditFreestandingBinary hElf >>= require
            pure (hIr, hElf)
        else pure ("", "")

    -- Step 11: Private link via seed-verify --link-seed under unshare -Urn + PATH=/nonexistent + strace -f
    let irFile = outDir </> "program.ll"
        linkDir = outDir </> "link"
        traceFile = ptTraceDir tools </> (tag ++ "-link.trace")
    createDirectory linkDir
    setFileMode linkDir 0o700
    writeFile irFile emittedIr
    irSha <- sha256File irFile
    rtSha <- sha256File (ptRuntimeLl tools)
    shimSha <- sha256File (ptCheckedShimLl tools)
    let linkCmd = (proc "/usr/bin/unshare"
            [ "-Urn", "/usr/bin/env", "-i", "PATH=/nonexistent", "HOME=" ++ outDir, "TMPDIR=" ++ linkDir, "LC_ALL=C"
            , "/usr/bin/strace", "--kill-on-exit", "-qq", "-f", "-s", "200", "-e", "trace=execve,execveat,%network", "-o", traceFile
            , ptSeedVerify tools, irSha, irFile, "--link-seed"
            , rtSha, ptRuntimeLl tools, shimSha, ptCheckedShimLl tools, "/usr/bin/clang"
            ]) { cwd = Just linkDir }
    (lCode, lOut, lErr) <- readProcessOutput linkCmd ""
    unless (lCode == ExitSuccess && null lOut && null lErr)
        (fail (tag ++ ": seed-verify --link-seed failed: " ++ show (lCode, lOut, lErr)))
    let candidateElf = linkDir </> "seed.elf"
    -- Independent ELF audit BEFORE executing candidate!
    auditFreestandingBinary candidateElf >>= require
    candSha <- sha256File candidateElf
    putStrLn ("PASS: " ++ tag ++ " private seed-verify --link-seed + independent ELF audit passed (sha256="
        ++ candSha ++ ", trace=" ++ traceFile ++ ")")
    pure (emittedIr, candidateElf, hostIr, hostElf)

runBehavioralTests :: FilePath -> IO ()
runBehavioralTests candidateElf = do
    let cmd = proc "/usr/bin/python3" ["dev/stack-exec/test.py", candidateElf]
    (code, out, err) <- readProcessOutput cmd ""
    unless (code == ExitSuccess)
        (fail ("dev/stack-exec/test.py failed on audited candidate: " ++ show (code, out, err)))
    putStrLn ("PASS: dev/stack-exec/test.py passed on audited private candidate (" ++ show (length (lines out)) ++ " output lines)")

controls :: PipelineTools -> IO ()
controls tools = do
    -- Control 1: False proof stops at proof-gate --check-verdict with ZERO split-backend/erase/emitter/Clang invocation
    let falseSnap = Host.sourceSnapshot (Host.defaultLoadOptions { Host.noPrelude = True })
            "proof bad(x) [{ affirm x >= 0; }] [{ }] { affirm x + 1 < x; };\nreturn 0;\n"
    falseCompiled <- require (compileModulesUsing bootstrapLoader libPackage falseSnap)
    falseLinked <- require (lowerCompiledPackage falseCompiled)
    falseMir <- require (programData falseLinked)
    falseEncReq <- runTool "false proof-prep" (ptProofGate tools) [] ("pass proof-prep\n" ++ falseMir)
    falseEncOut <- runToolBytes "false E0 encode" (ptE0 tools) [] (Bytes.pack falseEncReq)
    falseBatch <- runToolBytes "false --pack-batch" (ptProofGate tools) ["--pack-batch"] falseEncOut
    falseVerdict <- runToolBytes "false validator" (ptStackExec tools) [ptValidator tools] falseBatch
    expectBytesRefusal "false proof stops before backend" (ptProofGate tools) ["--check-verdict"] falseVerdict
        "certified validator refused obligation"
    putStrLn ("PASS: control false proof stopped at certified verdict (" ++ show falseVerdict ++ "); zero split-backend/erase/emitter/Clang calls")

    -- Control 2: Split-backend scope guards fail closed (generics, List storage, boxedclosure, unsizedRef)
    let listProg = emptyProgram
            { M.progProtocols = Map.singleton "List" "std$core$types$List"
            , M.progOwnership = Just Map.empty
            }
    listMir <- require (programData listProg)
    expectTextRefusal "split-backend List storage guard" (ptSplitBackend tools) [] ("pass split-erase-prep\n" ++ listMir)
        "List/Box protocol storage requires MirLists"
    let genProg = emptyProgram
            { M.progGenerics = Map.singleton "Boxed" (["T"], [("x", TInt)])
            , M.progOwnership = Just Map.empty
            }
    genMir <- require (programData genProg)
    expectTextRefusal "split-backend generics guard" (ptSplitBackend tools) [] ("pass split-erase-prep\n" ++ genMir)
        "generics/instances/bounded require withoutGeneric/monomorphize"
    let unsizedMain = (emptyFn "main")
            { M.fnLocals = Map.fromList
                [ (M.Local 0, M.LocalDecl TInt Nothing)
                , (M.Local 1, M.LocalDecl (TRef (TArrayOf TInt SizeAny)) (Just "xs"))
                ]
            }
        unsizedProg = emptyProgram { M.progMain = unsizedMain, M.progOwnership = Just Map.empty }
    unsizedMir <- require (programData unsizedProg)
    expectTextRefusal "split-backend unsized ref guard" (ptSplitBackend tools) [] ("pass split-erase-prep\n" ++ unsizedMir)
        "a reference to an unsized value"
    putStrLn "PASS: controls split-backend scope guards (List storage, generics, unsizedRef) fail closed"

    -- Control 3: synthetic erased replies whose function inventory does not match the original.
    -- Ghost erasure maps the function set one for one, so every one of these is refused before any merge.
    let invSnap = Host.sourceSnapshot (Host.defaultLoadOptions { Host.noPrelude = True })
            ("struct Pair { a: Int, b: Int };\n"
                ++ "fn helperA(x: Int) -> Int [{ }] [{ }] { return x + 1; };\n"
                ++ "fn helperB(x: Int) -> Int [{ }] [{ }] { return x + 2; };\n"
                ++ "pr = Pair { a: 1, b: 2 };\n"
                ++ "return helperA(pr.a) + helperB(pr.b);\n")
    invCompiled <- require (compileModulesUsing bootstrapLoader libPackage invSnap)
    invLinked <- require (lowerCompiledPackage invCompiled)
    invMir <- require (programData invLinked)
    invEraseReq <- runTool "inventory split-erase-prep" (ptSplitBackend tools) [] ("pass split-erase-prep\n" ++ invMir)
    invErased <- runTool "inventory E0 pass erase" (ptE0 tools) [] invEraseReq
    let (invHead, invBlocks) = replyBlocks invErased
        rebuild blocks = unlines (invHead ++ concat blocks)
        rebuildWith hd blocks = unlines (hd ++ concat blocks)
        tamperedHead f = [if "struct " `isPrefixOf` l then f l else l | l <- invHead]
        mergeReq body = "pass split-merge-erased " ++ show (length (lines invMir)) ++ " "
            ++ show (length (lines body)) ++ "\n" ++ invMir ++ body
        named nm = filter (nameOfBlock nm) invBlocks
        nameOfBlock nm blk = case blk of
            (h : _) -> ("\"" ++ nm ++ "\"") `isInfixOf` h
            [] -> False
        isMainBlock blk = case blk of
            (h : _) -> "main " `isPrefixOf` h
            [] -> False
        renameIn nm nm' blk = case blk of
            (h : rest) | nameOfBlock nm blk -> replaceFirst ("\"" ++ nm ++ "\"") ("\"" ++ nm' ++ "\"") h : rest
            _ -> blk
    unless (length invBlocks == 3 && length (named "helperA") == 1 && length (named "helperB") == 1
            && length (filter isMainBlock invBlocks) == 1 && rebuild invBlocks == invErased)
        (fail ("unexpected erased reply shape: " ++ show (map (take 1) invBlocks)))
    _ <- runTool "inventory baseline merge" (ptSplitBackend tools) [] (mergeReq invErased)

    expectTextRefusal "duplicate main in reply" (ptSplitBackend tools) []
        (mergeReq (rebuild (invBlocks ++ filter isMainBlock invBlocks)))
        "the reply declares main twice"
    expectTextRefusal "duplicate function identity in reply" (ptSplitBackend tools) []
        (mergeReq (rebuild (map (renameIn "helperB" "helperA") invBlocks)))
        "the reply declares a function twice"
    expectTextRefusal "function the original does not declare" (ptSplitBackend tools) []
        (mergeReq (rebuild (map (renameIn "helperB" "helperZ") invBlocks)))
        "the eraser returned a function the original does not declare"
    expectTextRefusal "omitted function in reply" (ptSplitBackend tools) []
        (mergeReq (rebuild (filter (not . nameOfBlock "helperB") invBlocks)))
        "the eraser changed the function set"
    expectTextRefusal "renamed entry in reply" (ptSplitBackend tools) []
        (mergeReq (rebuild (map (renameIn "main" "helperA") invBlocks)))
        "the eraser changed the entry function"
    putStrLn "PASS: controls erase-inventory replies (duplicate main, duplicate/added/omitted function, renamed entry) fail closed"

    -- Control 4: the erased reply's type rows must be exactly the eraser's own declaration
    -- projection (eraseDecls + plainProgram), so a rewritten declaration is refused.
    unless (any ("struct " `isPrefixOf`) invHead)
        (fail ("erased reply carries no type declaration to check: " ++ show (take 3 invHead)))
    expectTextRefusal "renamed type in reply" (ptSplitBackend tools) []
        (mergeReq (rebuildWith (tamperedHead (replaceFirst "\"Pair\"" "\"Pair2\"")) invBlocks))
        "the eraser changed the type declarations"
    expectTextRefusal "renamed type field in reply" (ptSplitBackend tools) []
        (mergeReq (rebuildWith (tamperedHead (replaceFirst "\"a\"" "\"zz\"")) invBlocks))
        "the eraser changed the type declarations"
    putStrLn "PASS: controls erased type declarations (renamed type, renamed field) fail closed against the eraser's own projection"

-- Splits an erased MIR v1 reply into its leading rows and one block per function and main.
replyBlocks :: String -> ([String], [[String]])
replyBlocks text =
    let ls = lines text
        (hdrRows, rest) = break isFnHead ls
     in (hdrRows, chunk rest)
  where
    isFnHead l = "function " `isPrefixOf` l || "main " `isPrefixOf` l
    chunk [] = []
    chunk (h : more) = case break (== "end") more of
        (body, "end" : tl) -> (h : body ++ ["end"]) : chunk tl
        (body, _) -> [h : body]

replaceFirst :: String -> String -> String -> String
replaceFirst from to s
    | from `isPrefixOf` s = to ++ drop (length from) s
    | otherwise = case s of
        [] -> []
        c : rest -> c : replaceFirst from to rest

sha256File :: FilePath -> IO String
sha256File path = do
    (code, out, err) <- readProcessOutput (proc "/usr/bin/sha256sum" [path]) ""
    unless (code == ExitSuccess && null err) (fail ("sha256sum failed: " ++ show (code, out, err)))
    case words out of
        h : _ | length h == 64 -> pure h
        _ -> fail ("unexpected sha256sum output: " ++ show out)

fileFingerprint :: FilePath -> IO String
fileFingerprint path = fingerprintBytes . pure <$> B.readFile path

failDiff :: String -> String -> String -> IO a
failDiff label actual expected = do
    let als = lines actual
        els = lines expected
        idx = length (takeWhile (uncurry (==)) (zip als els))
    fail (label ++ " at line " ++ show (idx + 1)
        ++ " (actualLines=" ++ show (length als) ++ ", expectedLines=" ++ show (length els) ++ ")"
        ++ "\n  actual:   " ++ show (take 3 (drop idx als))
        ++ "\n  expected: " ++ show (take 3 (drop idx els)))

buildOrReuseProvenTool :: String -> Bool -> Host.Snapshot -> IO FilePath
buildOrReuseProvenTool label checked snapshot = do
    let key = fingerprintBytes [Bytes.pack (label ++ ":" ++ show checked ++ ":" ++ Host.snapshotEntry snapshot ++ ":" ++ show (Host.resolverFiles (Host.snapshotResolver snapshot)))]
    exe <- cachedProgram ("dev-split-" ++ label) key ("proved dev tool " ++ label) (\out -> do
        buildProvenFreestanding label checked out snapshot
        pure (Ok ())) >>= require
    auditFreestandingBinary exe >>= require
    fp <- fileFingerprint exe
    putStrLn ("PASS: audited proved tool " ++ label ++ " (" ++ exe ++ ", fp=" ++ fp ++ ")")
    pure exe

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

splitBackendSources :: IO Host.Snapshot
splitBackendSources = do
    let prefix = "lib/splitprobe/"
    backend <- readFile ("dev" </> "split-backend" </> "backend.tersus")
    driver <- readFile ("dev" </> "split-backend" </> "driver.tersus")
    let files = toolPackageFiles ++ [(prefix ++ "package.tersus", ""), (prefix ++ "backend.tersus", backend), (prefix ++ "driver.tersus", driver)]
    pure (Host.Snapshot (Host.resolverFromFiles files) (prefix ++ "driver.tersus") False)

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
            { Host.resolverOptions = Host.defaultLoadOptions { Host.noPrelude = True, Host.installedStdRoot = Just "lib/std" } }
    pure (Host.Snapshot resolver entry False)

seedVerifySources :: IO Host.Snapshot
seedVerifySources = do
    src <- readFile ("dev" </> "seed-verify.tersus")
    let entry = "dev/seed-verify.tersus"
        stdFiles = [("lib/" ++ p, t) | (p, t) <- libPackageFiles]
        resolver = (Host.resolverFromFiles ((entry, src) : stdFiles))
            { Host.resolverOptions = Host.defaultLoadOptions { Host.noPrelude = True, Host.installedStdRoot = Just "lib/std" } }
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
        Just (ExitSuccess, "1\n", err) | expectedSubstr `isInfixOf` err -> pure ()
        _ -> fail (label ++ ": expected refusal containing " ++ show expectedSubstr ++ " with stdout \"1\\n\", got " ++ show res)

runToolBytes :: String -> FilePath -> [String] -> B.ByteString -> IO B.ByteString
runToolBytes label exe args input = do
    res <- timeout 300000000 (runCommandWithInputBytes exe args input)
    case res of
        Just (ExitSuccess, out, "") -> pure (Bytes.pack out)
        Just (code, out, err) -> fail (label ++ ": " ++ show (code, take 240 out, err))
        Nothing -> fail (label ++ ": timed out")
