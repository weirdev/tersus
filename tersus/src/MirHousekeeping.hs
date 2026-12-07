{-# OPTIONS_GHC -fno-cse -fno-full-laziness #-}
module MirHousekeeping
    ( verifyProgram
    , verifyProgramUsing
    , verifyCaptureEffects
    , boxedSignatureStable
    , insertOwnership
    , insertOwnershipUsing
    , expandRefWrites
    , monomorphizeWith
    , monomorphizeOwnershipWith
    , emitFusedWith
    , emitFusedPrunedWith
    , ownershipTool
    , Tool (..)
    , eraseGhosts
    , eraseGhostsUsing
    , storageProgram
    , nativeStorage
    , nativeStorageUsing
    , cachedEmitter
    , cachedEmitterUsing
    , cachedSourceEmitter
    , cachedSourceEmitterUsing
    , emitterConstruction
    , emitterIdentity
    , emitterIdentityUsing
    , emitterIdentityAgainst
    , cachedEmitterContentKeyFor
    , emitterForIdentity
    , emitterForIdentityUsing
    , guardEmitterDirectory
    , prepareValidatorFor
    , prepareValidatorForUsing
    , cachedUncheckedValidatorFrom
    , cachedUncheckedValidatorFromUsing
    , listLibrary
    , listLibraryUsing
    , nativeProgram
    , nativeProgramWith
    , nativeProgramWithUsing
    , prepareStorageInputWith
    , emitterEntry
    , mirVerifyEntry
    , mirEraseEntry
    , toolProgram
    , toolProgramWith
    , toolOwnedProgram
    , emitterOwnedProgram
    , ownedToolWith
    , ownedWith
    , ownedProgramOf
    , cachedParser
    , parserInput
    , parserIr
    , prepareEmitterInput
    , emitterKey
    , parserKey
    , validationEntry
    , prepareValidator
    , ownedContentKey
    , cachedPreparedInput
    , cachedContentKey
    , cachedUncheckedValidator
    , prepareBootstrap
    , prepareColdToolInputs
    , prepareBootstrapUsing
    , prepareBootstrapSelecting
    , BootstrapInputs
    , bootstrapInputs
    , bootstrapInputsFor
    , bootstrapLibraries
    , bootstrapPackageLoader
    ) where

import MirCopies (withoutGeneric)
import Data.List (isPrefixOf)
import Control.Concurrent.MVar (MVar, modifyMVar, newMVar, readMVar, withMVar)
import Control.Exception (IOException, bracket, evaluate, try)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import System.Directory (doesFileExist, getFileSize, getModificationTime, removeFile, renameFile)
import Data.Char (isHexDigit, isSpace)
import System.FilePath (takeDirectory, takeFileName, (</>))
import System.IO (Handle, IOMode (ReadMode), hClose, hGetLine, hPutStr, withFile)
import GHC.IO.Handle.Lock (LockMode (..), hLock)
import CacheLock (openLockHandle, openTempFileCloexec, withExecutableTempFile)
import System.IO.Unsafe (unsafePerformIO)
import System.Info (os, arch)
import System.Exit (ExitCode (..))

import Hash (fingerprint)
import ElaboratorTool (Loader, bootstrapLoader, bootstrapLoaderFor)
import LibPackage (LibPackage (..), libModuleId, libPackage, libPackageWith)
import Link (pruneProgram)
import Mir
import MirData (readProgram, writeOwnedProgram, writeOwnedProgramWithGhosts, writeProgram, writeProgramWithGhosts)
import MirPass (programData, runPassWith, runMonoOwnershipPassWith, runPruneExpandPassWith, runFusedEmitPassWith, runPrunedFusedEmitPassWith, runToolString)
import MirLists (ownerSourceId, hasLists, lowerLists)
import MirOwnershipData (ownershipInput, restoreOwnership)
import Native (buildExecutable, buildExecutableWith, cacheDirectory, cacheLock, cachedProgram, cachedProgramWithArtifacts, cachedProgramIfPresent, cachedProgramIfPresentWithArtifacts, parallelBuilds, runWithInput, runtimeIdentity)
import Seed (emitterSeedFile, seedSha256, frontendSeedSha256,
    cachedFrontendSeed, cachedSeed, seedHash)
import EmitterProvenance (constructionIdentity, matchesConstruction, emitterSourcesMatch)
import BuiltinTable (builtinTableText)
import Compile (lowerSource)
import Modules (ModuleId, Snapshot (..), resolverFromFiles)
import PackageCompile (compileModulesUsing, lowerCompiledPackage)
import PreludeSource (emitterSourceFiles, emitterSeedConstruction, frontendSeedSources,
    nativeHelperName, toolPackageFiles, validationPackageFiles)
import qualified Types as T
import Types (Arg (..), Type (..), instanceFields, instanceName)
import Utils

-- MIR checking and ghost erasure use the programs written in Tersus.
--
-- The data the two programs read and write does not carry everything a program holds (see MirData): a
-- function's specification, the structs with sizes (progGenerics) and the invariants are not in it, and a
-- ghost statement is written with no contents. The erasure only scrubs those (a name of a specification
-- that stands for a permission is dropped, a field of a struct with sizes that is a permission is dropped),
-- so the host puts them back on the program the eraser writes, with the ghost statements among the
-- statements they stood among. What is a permission is read off the declarations here, as the eraser in
-- Tersus reads it off the data: a Block<T>, or a struct whose fields all are.

-- Whether the program is a well formed MIR: the shape (every block a jump names is there, every local and
-- function used is declared), and the types (every operation is applied to operands of the types it takes,
-- and gives the type of the local that receives it), as lib/mir/mir_verify/mir_verify.tersus checks it over the data
-- of the program. The check of a specification that only the program itself holds (that a loop is at a
-- block that is there, that a name of a specification stands for a declared local) is not in the data, and
-- is the validator's (the validator written in Tersus), which runs after this in the pipeline.
verifyProgram :: Program -> Result () String
verifyProgram = verifyProgramUsing bootstrapInputs

{-# NOINLINE verifyProgramUsing #-}
verifyProgramUsing :: BootstrapInputs -> Program -> Result () String
verifyProgramUsing inputs program = verifyCaptureEffects program `bindResult` \hasPack ->
    abiView program `bindResult` (unsafePerformIO . verifyIO inputs hasPack)

verifyCaptureEffects :: Program -> Result Bool String
verifyCaptureEffects program = case [fnName fn | (fn, operand) <- packs, not (safeOperand fn operand)] of
    name : _ -> Error ("In " ++ name ++ ": a boxed closure capture cannot contain references or permissions")
    [] -> Ok (not (null packs))
  where
    packs = [(fn, operand) | fn <- progMain program : Map.elems (progFunctions program), block <- Map.elems (fnBlocks fn),
        Assign _ (PackClosure operand _) <- blockStatements block]
    safeOperand fn (Move local) = maybe False (safe Set.empty . localType) (Map.lookup local (fnLocals fn))
    safeOperand _ _ = False
    safe seen ty = case ty of
        TRef{} -> False
        TMutRef{} -> False
        TBlock{} -> False
        TUninit{} -> False
        TParam{} -> False
        TVar{} -> False
        TForall{} -> False
        TArrayOf element _ -> safe seen element
        TAddr element -> safe seen element
        TNamed name args
            | Just (params, fields) <- Map.lookup name (progCaptureStorage program)
            , [ArgType element] <- args
            , Just instantiated <- instanceFields params args fields
            , Map.lookup (instanceName name args) (progTypes program) == Just (StructDecl instantiated) -> safe seen element
            | otherwise -> all (safe seen) [t | ArgType t <- args] && declared seen (instanceName name args)
        TVariant ctor -> maybe False (declared seen) (ownerOf program ctor)
        _ -> True
    declared seen name
        | Set.member name seen = True
        | otherwise = case Map.lookup name (progTypes program) of
            Just (StructDecl fields) -> safeFields fields
            Just (EnumDecl variants) -> all (safeFields . snd) variants
            Nothing -> False
      where
        safeFields = all (safe (Set.insert name seen) . snd)

-- The checker and runtime passes use thin signatures; the validator consumes the original MIR.
abiView :: Program -> Result Program String
abiView program = either Error Ok $ do
    mapM_ checkInstance (Map.elems (progInstances program))
    types <- traverse declaration (progTypes program)
    generics <- traverse (\(params, fs) -> (,) params <$> fields fs) (progGenerics program)
    genericEnums <- traverse (\(params, vs) -> (,) params <$> traverse (\(v, fs) -> (,) v <$> fields fs) vs) (progGenericEnums program)
    functions <- traverse function (progFunctions program)
    main <- function (progMain program)
    pure program{progTypes = types, progGenerics = generics, progGenericEnums = genericEnums, progFunctions = functions, progMain = main}
  where
    fields = traverse (\(name, ty) -> (,) name <$> abiType ty)
    declaration (StructDecl fs) = StructDecl <$> fields fs
    declaration (EnumDecl variants) = EnumDecl <$> traverse (\(name, fs) -> (,) name <$> fields fs) variants
    function fn = do
        returns <- traverse abiType (fnReturns fn)
        locals <- traverse (\decl -> (\ty -> decl{localType = ty}) <$> abiType (localType decl)) (fnLocals fn)
        pure fn{fnReturns = returns, fnLocals = locals}
    abiType ty = case ty of
        TFn args ret -> signature args ret
        TFnContract args ret _ -> signature args ret
        TBoxedClosure _ shape
            | boxedSignatureStable shape -> pure ty
            | otherwise -> Left "unsupported boxed closure signature at the runtime ABI"
        TArrayOf inner size -> (`TArrayOf` size) <$> abiType inner
        TForall sizes types inner -> TForall sizes types <$> abiType inner
        TAddr inner -> TAddr <$> abiType inner
        TBlock inner -> TBlock <$> abiType inner
        TUninit inner -> TUninit <$> abiType inner
        TRef inner -> TRef <$> abiType inner
        TMutRef inner -> TMutRef <$> abiType inner
        TNamed base args -> do
            erased <- traverse abiArg args
            if erased == args then pure ty
                else Left ("contract function types are not supported in type arguments of " ++ instanceName base args)
        _ -> pure ty
    abiArg (ArgType ty) = ArgType <$> abiType ty
    abiArg arg = pure arg
    checkInstance (name, args) = do
        erased <- traverse abiArg args
        if erased == args then pure ()
            else Left ("contract function types are not supported in specialization arguments of " ++ name)
    signature args ret = TFn <$> traverse abiType args <*> abiType ret

boxedSignatureStable :: Type -> Bool
boxedSignatureStable ty = case ty of
    TFn args ret -> all stable (ret : map referent args)
    TFnContract args ret _ -> all stable (ret : map referent args)
    _ -> False
  where
    referent (TRef inner) = inner
    referent other = other
    stable t = case t of
        TUninit{} -> False
        TBlock{} -> False
        TRef{} -> False
        TMutRef{} -> False
        TForall{} -> False
        TFnContract{} -> False
        TFn args ret -> all stable (ret : args)
        TArrayOf inner _ -> stable inner
        TAddr inner -> stable inner
        TNamed _ args -> all stable [inner | ArgType inner <- args]
        TBoxedClosure _ shape -> boxedSignatureStable shape
        _ -> True

-- The program with its permissions taken out (POINTERS.md): what lib/mir/mir_erase/mir_erase.tersus writes for the
-- program as data before the erasure (MirData.writeProgramWithGhosts), read back, with the parts the data
-- does not carry put back as the head of this module says. A Block::cast whose slots are not the same size
-- is refused, with the eraser's reason.
eraseGhosts :: Program -> Result Program String
-- (a generic body and a stub are only for the validator, which has run)
eraseGhosts = eraseGhostsUsing bootstrapInputs

eraseGhostsUsing :: BootstrapInputs -> Program -> Result Program String
eraseGhostsUsing inputs program = erasureInput program `bindResult` (unsafePerformIO . eraseWith (housekeepingEmitterUsing inputs))

erasureInput :: Program -> Result Program String
erasureInput = abiView . withoutGeneric

-- The ownership passes (OWNERSHIP in MIR.md) are run by the emitter's executable (lib/mir/emit/emit.tersus):
-- stage 0 owns what the host builds for itself, stage 1 owns everything else; they never run in the executor.
insertOwnership :: Program -> Result Program String
insertOwnership = insertOwnershipUsing bootstrapInputs

{-# NOINLINE insertOwnershipUsing #-}
insertOwnershipUsing :: BootstrapInputs -> Program -> Result Program String
insertOwnershipUsing inputs program = unsafePerformIO (monomorphizeOwnershipWith (ownershipToolUsing inputs) program)

{-# NOINLINE expandRefWrites #-}
expandRefWrites :: Program -> Result Program String
expandRefWrites program = unsafePerformIO (ownershipPassWith ownershipTool "expand" program)

monomorphizeWith :: IO Tool -> Program -> IO (Result Program String)
monomorphizeWith getTool program
    | not (hasGenericFunctions program) = pure (Ok program)
    | otherwise = case programData program of
        Error e -> pure (Error e)
        Ok input -> runPassWith (monoNativeTool getTool) "the monomorphization tool" ("pass mono\n" ++ input)

monomorphizeOwnershipWith :: IO Tool -> Program -> IO (Result Program String)
monomorphizeOwnershipWith getTool program
    | not (hasGenericFunctions program) = ownershipPassWith getTool "ownership" program
    | otherwise = case programData program of
        Error e -> pure (Error e)
        Ok input -> runMonoOwnershipPassWith (monoNativeTool getTool) ("pass mono-ownership\n" ++ input)

emitFusedWith :: IO (Result FilePath String) -> Program -> IO (Result String String)
emitFusedWith = emitFused False

emitFusedPrunedWith :: IO (Result FilePath String) -> Program -> IO (Result String String)
emitFusedPrunedWith = emitFused True

emitFused :: Bool -> IO (Result FilePath String) -> Program -> IO (Result String String)
emitFused prune getEmitter program = case verifyCaptureEffects program of
    Error e -> pure (Error ("Ownership failed: " ++ e))
    Ok hasPack -> case abiView program of
        Error e -> pure (Error ("Ownership failed: " ++ e))
        Ok lowered
            | not generic, owner : _ <- uncoveredInstances lowered ->
                pure (Error ("Type error: " ++ owner ++ " has no checked ownership facts, and its declaration's facts may not apply to it"))
            | generic || prune -> case programData lowered of
                Error e -> pure (Error e)
                Ok input -> run getEmitter ("pass mono-ownership-emit " ++ mode ++ "\n" ++ input)
            | otherwise -> case writeOwnedProgramWithGhosts (ownershipInput lowered) of
                Error e -> pure (Error e)
                Ok input -> run getEmitter ("pass ownership-emit " ++ mode ++ "\n" ++ input)
          where
            generic = hasGenericFunctions lowered
            mode = (if hasPack then "verify-pack" else "verify") ++ (if prune then "-pruned" else "")
            run = if prune then runPrunedFusedEmitPassWith else runFusedEmitPassWith

hasExpandableWrites :: Program -> Bool
hasExpandableWrites program = any expandable (progMain program : Map.elems (progFunctions program))
  where
    expandable fn = or [not (isReference (Map.lookup root (fnLocals fn))) | BasicBlock stmts _ <- Map.elems (fnBlocks fn), AssignRef root _ _ <- stmts]
    isReference (Just (LocalDecl (TRef _) _)) = True
    isReference (Just (LocalDecl (TMutRef _) _)) = True
    isReference _ = False

pruneExpandWith :: IO Tool -> Program -> IO (Result Program String)
pruneExpandWith getTool program
    | not (hasExpandableWrites program) = pure (pruneProgram program)
    | otherwise = case programData program of
        Error e -> pure (Error e)
        Ok input -> runPruneExpandPassWith (monoNativeTool getTool) ("pass prune-expand\n" ++ input)

hasGenericFunctions :: Program -> Bool
hasGenericFunctions = any generic . Map.elems . progFunctions
  where
    generic fn = not (null (fnSizeParams fn) && null (fnTypeParams fn))

monoNativeTool :: IO Tool -> IO (Result FilePath String)
monoNativeTool getTool = do
    tool <- getTool
    pure $ case tool of
        ToolFailed e -> Error e
        ToolInterpreted _ -> Error "monomorphization runs natively only"
        ToolNative exe -> Ok exe

ownershipTool :: IO Tool
ownershipTool = ownershipToolUsing bootstrapInputs

ownershipToolUsing :: BootstrapInputs -> IO Tool
ownershipToolUsing inputs = either' <$> cachedEmitterUsing inputs
  where
    either' (Ok exe) = ToolNative exe
    either' (Error e) = ToolFailed e

-- (the tool is only asked for when the pass has something to do)
ownershipPassWith :: IO Tool -> String -> Program -> IO (Result Program String)
ownershipPassWith _ "expand" program
    | not (hasExpandableWrites program) = pure (Ok program)
ownershipPassWith _ "ownership" program
    | owner : _ <- uncoveredInstances program = pure (Error ("Type error: " ++ owner ++ " has no checked ownership facts, and its declaration's facts may not apply to it"))
ownershipPassWith getTool pass program = case serialized of
  Error e -> pure (Error e)
  Ok wire -> do
    let request = "pass " ++ pass ++ "\n" ++ wire
    tool <- getTool
    output <- case tool of
        ToolFailed e -> pure (Error e)
        ToolNative exe -> do
            (code, out, errors) <- runToolString exe request
            pure $ case code of
                ExitFailure n -> Error ("the ownership tool exited with " ++ show n ++ ": " ++ trimEnd errors)
                ExitSuccess
                    | trim out == "1" -> Error ("the ownership tool refused " ++ pass ++ ": " ++ trimEnd errors)
                    | not (null (trim errors)) -> Error ("the ownership tool reported: " ++ trimEnd errors)
                    | otherwise -> Ok out
        ToolInterpreted _ -> pure (Error "the ownership passes run natively only")
    pure $ output `bindResult` \text ->
        if take 1 (lines text) /= ["tersus-mir 2"]
            then Error "the ownership tool did not write MIR version 2"
            else stage "the ownership tool wrote unreadable MIR: " (readProgram text) `bindResult` restoreOwnership program
  where
    input = ownershipInput program
    serialized
        | pass == "expand" = Ok (writeProgramWithGhosts input)
        | otherwise = writeOwnedProgramWithGhosts input

-- A program expanded, lowered and owned by one emitter executable (the seed's, for what the host builds itself)
ownedWith :: FilePath -> Program -> IO (Result Program String)
ownedWith = ownedWithInputs bootstrapInputs

ownedWithInputs :: BootstrapInputs -> FilePath -> Program -> IO (Result Program String)
ownedWithInputs inputs emitter program = do
    native <- nativeProgramWithInputs inputs (pure (ToolNative emitter)) (listLibraryUsing inputs) program
    case native of
        Error e -> pure (Error e)
        Ok lowered -> monomorphizeOwnershipWith (pure (ToolNative emitter)) lowered

{-# NOINLINE ownedToolCache #-}
ownedToolCache :: MVar (Map.Map (FilePath, FilePath) Program)
ownedToolCache = unsafePerformIO (newMVar Map.empty)

ownedToolWith :: FilePath -> FilePath -> IO (Result Program String)
ownedToolWith emitter entry = do
    cached <- modifyMVar ownedToolCache (\m -> pure (m, Map.lookup (emitter, entry) m))
    case cached of
        Just owned -> pure (Ok owned)
        Nothing -> case toolProgram entry of
            Error e -> pure (Error e)
            Ok program -> do
                result <- ownedWith emitter program
                case result of
                    Ok owned -> modifyMVar ownedToolCache (\m -> pure (Map.insert (emitter, entry) owned m, Ok owned))
                    Error e -> pure (Error e)

verifyIO :: BootstrapInputs -> Bool -> Program -> IO (Result () String)
verifyIO inputs hasPack program = do
    emitter <- housekeepingEmitterUsing inputs
    case emitter of
        Error e -> pure (Error e)
        Ok exe -> do
            (code, out, errors) <- runToolString exe ("pass verify\n" ++ writeProgram program)
            pure $ case code of
                ExitSuccess -> verdict out errors
                ExitFailure n -> Error ("the MIR checker exited with " ++ show n ++ ": " ++ trimEnd errors)
  where
    verdict "OK\n" "" = Ok ()
    verdict "2\n" "boxed capture effects require source provenance\n" | hasPack = Ok ()
    verdict "1\n" errors = Error (trimEnd errors)
    verdict "2\n" errors = Error (trimEnd errors)
    verdict out _ = Error ("the checker written in Tersus answered " ++ show (take 40 out) ++ ", which is not a verdict")

eraseWith :: IO (Result FilePath String) -> Program -> IO (Result Program String)
eraseWith getEmitter program = do
    emitter <- getEmitter
    case emitter of
        Error e -> pure (Error e)
        Ok exe -> do
            let input = "pass erase\n" ++ writeProgramWithGhosts program
            (code, out, errors) <- runToolString exe input
            pure $ case code of
                ExitFailure n -> Error ("native eraser exited " ++ show n ++ ": " ++ trimEnd errors ++ "; input: " ++ show (take 80 input) ++ "; stdout: " ++ show (take 80 out))
                ExitSuccess
                    | trim out == "1" -> Error ("Validation failed: " ++ trimEnd errors)
                    | otherwise -> case readProgram out of
                        Error e -> Error ("the eraser written in Tersus wrote what cannot be read back: " ++ e ++ "; stdout: " ++ show (take 80 out))
                        Ok dataProgram -> Ok (mergeErased program dataProgram)

data Tool
    = ToolNative FilePath
    | ToolInterpreted Program
    | ToolFailed String

{-# NOINLINE housekeepingBox #-}
housekeepingBox :: MVar (Maybe FilePath)
housekeepingBox = unsafePerformIO (newMVar Nothing)

-- Fail before forcing or memoizing any library/tool CAF on invalid seeds.
housekeepingEmitterUsing :: BootstrapInputs -> IO (Result FilePath String)
housekeepingEmitterUsing inputs = do
    frontend <- bootstrapExecutable inputs
    zero <- case frontend of
        Error e -> pure (Error e)
        Ok _ -> cachedSeed
    case zero of
        Error e -> pure (Error e)
        Ok _ -> modifyMVar housekeepingBox $ \made -> do
            live <- maybe (pure False) doesFileExist made
            case (live, made) of
                (True, Just exe) -> pure (made, Ok exe)
                _ -> do
                    emitter <- buildHousekeepingEmitter inputs
                    let keep = case emitter of Ok exe -> Just exe; Error _ -> Nothing
                    pure (keep, emitter)

{-# NOINLINE storageBox #-}
storageBox :: MVar (Maybe [(ModuleId, Program)])
storageBox = unsafePerformIO (newMVar Nothing)

data BootstrapInputs = BootstrapInputs
    { bootstrapExecutable :: IO (Result FilePath String)
    , bootstrapLibraries :: Result LibPackage String
    , bootstrapPackageLoader :: Loader
    , bootstrapProgram :: FilePath -> Result Program String
    }

bootstrapInputs :: BootstrapInputs
bootstrapInputs = BootstrapInputs cachedFrontendSeed libPackage bootstrapLoader toolProgram

bootstrapInputsFor :: FilePath -> BootstrapInputs
bootstrapInputsFor executable = BootstrapInputs (pure (Ok executable)) libraries loader (cachedToolProgram loader libraries)
  where
    loader = bootstrapLoaderFor executable
    libraries = libPackageWith loader

prepareBootstrap :: IO (Result () String)
prepareBootstrap = prepareBootstrapUsing bootstrapInputs

prepareBootstrapUsing :: BootstrapInputs -> IO (Result () String)
prepareBootstrapUsing inputs = mapResult (const ()) <$> prepareBootstrapSelecting (bootstrapExecutable inputs)

prepareBootstrapSelecting :: IO (Result FilePath String) -> IO (Result FilePath String)
prepareBootstrapSelecting frontend = do
    -- Fail fast on a missing or corrupt emitter seed before compiling the large elaborator seed in parallel.
    present <- cachedProgramIfPresent "seed" seedHash
    ready <- case present of
        Ok (Just _) -> pure (Ok ())
        Error e -> pure (Error e)
        Ok Nothing -> mapResult (const ()) <$> emitterSeedFile
    case ready of
        Error e -> pure (Error e)
        Ok () -> do
            built <- parallelBuilds [cachedSeed, frontend]
            pure $ case built of
                [Error e, _] -> Error e
                [Ok _, selected] -> selected
                _ -> Error "incomplete seed bootstrap"

-- On a cold cache where the emitter association does not match, overlap the three single-threaded
-- frontend+seed preparations (emitter, validator, parser) across cores before building executables.
prepareColdToolInputs :: IO (Result () String)
prepareColdToolInputs = do
    ready <- prepareBootstrap
    case ready of
        Error e -> pure (Error e)
        Ok () -> do
            construction <- emitterConstruction
            sourceMatches <- if matchesConstruction construction emitterSeedConstruction
                then emitterSourcesMatch else pure False
            cache <- cacheDirectory
            case cache of
                Error e -> pure (Error e)
                Ok dir -> do
                    emitterPresent <- if sourceMatches then pure True else doesFileExist (preparedInputPath dir emitterEntry [])
                    validatorPresent <- doesFileExist (preparedInputPath dir "validator" [])
                    parserPresent <- doesFileExist (preparedInputPath dir "lib/parser/parser.tersus" [])
                    let tasks =
                            [mapResult (const ()) <$> prepareEmitterInput | not emitterPresent]
                            ++ [mapResult (const ()) <$> prepareProgram "validator" (toolProgram validationEntry) | not validatorPresent]
                            ++ [mapResult (const ()) <$> prepareProgram "lib/parser/parser.tersus" (toolProgram "lib/parser/parser.tersus") | not parserPresent]
                    if null tasks
                        then pure (Ok ())
                        else do
                            outcomes <- parallelBuilds tasks
                            pure $ case [e | Error e <- outcomes] of
                                e : _ -> Error e
                                [] -> Ok ()

buildHousekeepingEmitter :: BootstrapInputs -> IO (Result FilePath String)
buildHousekeepingEmitter inputs = do
    initialized <- prepareBootstrapUsing inputs
    case initialized of
        Error e -> pure (Error e)
        Ok () -> do
            built <- parallelBuilds [cachedEmitterExe inputs, cachedUncheckedValidatorExe inputs]
            pure $ case built of
                [Ok emitter, Ok _] -> Ok emitter
                _ -> case [e | Error e <- built] of
                    e : _ -> Error e
                    [] -> Error "incomplete native tool build"

cachedParser :: IO (Result FilePath String)
cachedParser = do
    ready <- cachedEmitter
    case ready of
        Error e -> pure (Error e)
        Ok _ -> cachedParserExe

cachedParserExe :: IO (Result FilePath String)
cachedParserExe = do
    selected <- emitterIdentity
    case selected of
        Error e -> pure (Error e)
        Ok producer -> guardEmitterDirectory producer $ do
            let entry = "lib/parser/parser.tersus"
            key <- cachedEmitterContentKeyFor producer entry [] [(entry, [])] $
                fmap (mapResult (\(identity, _, _) -> identity)) (preparedDerivedFor producer entry (toolProgram entry) [])
            case key of
                Error e -> pure (Error e)
                Ok identity -> do
                    existing <- cachedProgramIfPresentWithArtifacts [".ll"] "tersus-parser" identity
                    case existing of
                        Error e -> pure (Error e)
                        Ok (Just exe) -> pure (Ok exe)
                        Ok Nothing -> do
                            prepared <- preparedDerivedFor producer entry (toolProgram entry) []
                            case prepared of
                                Error e -> pure (Error e)
                                Ok (actual, _, input) -> cachedProgramWithArtifacts [".ll"] "tersus-parser" actual "the parser written in Tersus" $ \output -> do
                                    emitter <- emitterForIdentity producer
                                    case emitter of
                                        Error e -> pure (Error e)
                                        Ok exe -> do
                                            emitted <- runWithInput exe input
                                            case emitted of
                                                Error e -> pure (Error e)
                                                Ok ir -> do
                                                    built <- buildExecutable output ir
                                                    case built of
                                                        Error e -> pure (Error e)
                                                        Ok () -> do
                                                            let path = takeDirectory output </> ("tersus-parser-" ++ actual ++ ".ll")
                                                            withExecutableTempFile (takeDirectory output) "parser-ir.tmp" $ \(temporary, handle) -> do
                                                                hPutStr handle ir
                                                                hClose handle
                                                                renameFile temporary path
                                                            pure (Ok ())

parserInput :: IO (Result String String)
parserInput = do
    ready <- prepareBootstrap
    case ready of
        Error e -> pure (Error e)
        Ok () -> fmap (mapResult snd) (prepareProgram "lib/parser/parser.tersus" (toolProgram "lib/parser/parser.tersus"))

parserIr :: IO (Result String String)
parserIr = do
    parser <- cachedParser
    case parser of
        Error e -> pure (Error e)
        Ok executable -> do
            stored <- try (do text <- readFile (executable ++ ".ll"); _ <- evaluate (length text); pure text) :: IO (Either IOException String)
            pure $ either (\e -> Error ("Could not read the successfully built parser IR: " ++ show e)) Ok stored

cachedUncheckedValidator :: IO (Result FilePath String)
cachedUncheckedValidator = do
    ready <- prepareBootstrap
    case ready of
        Error e -> pure (Error e)
        Ok _ -> cachedUncheckedValidatorExe bootstrapInputs

cachedUncheckedValidatorExe :: BootstrapInputs -> IO (Result FilePath String)
cachedUncheckedValidatorExe inputs = do
    selected <- emitterIdentityUsing inputs
    case selected of
        Error e -> pure (Error e)
        Ok producer -> guardEmitterDirectory producer $ do
            key <- cachedEmitterContentKeyFor producer "validator" ["-O2"] [("validator", [])] $
                fmap (mapResult (\(identity, _, _) -> identity)) (prepareValidatorForUsing inputs producer)
            case key of
                Error e -> pure (Error e)
                Ok identity -> do
                    existing <- cachedProgramIfPresent "validator-unchecked" identity
                    case existing of
                        Error e -> pure (Error e)
                        Ok (Just exe) -> pure (Ok exe)
                        Ok Nothing -> do
                            prepared <- prepareValidatorForUsing inputs producer
                            case prepared of
                                Error e -> pure (Error e)
                                Ok (actual, _, input) -> cachedUncheckedValidatorFromUsing inputs producer actual input

{-# NOINLINE preparationSnapshot #-}
preparationSnapshot :: String
preparationSnapshot = fingerprint (seedHash : preparationInputs)

preparationInputs :: [String]
preparationInputs = [show (emitterSourceFiles, seedSha256, frontendSeedSha256, frontendSeedSources, runtimeIdentity)]

emitterConstruction :: IO (Result (Maybe String) String)
emitterConstruction = pure capturedEmitterConstruction

{-# NOINLINE capturedEmitterConstruction #-}
capturedEmitterConstruction :: Result (Maybe String) String
capturedEmitterConstruction = case builtinTableText of
    Error e -> Error e
    Ok table -> unsafePerformIO (constructionIdentity (table : preparationInputs))

preparedInputPath :: FilePath -> FilePath -> [String] -> FilePath
preparedInputPath dir entry flags = dir </> ("prepared-" ++ fingerprint [show (preparationSnapshot, entry, flags)])

type InputStamp = (FilePath, Integer, String, String)

{-# NOINLINE preparedStamps #-}
preparedStamps :: MVar (Map.Map FilePath InputStamp)
preparedStamps = unsafePerformIO (newMVar Map.empty)

inputStamp :: FilePath -> IO InputStamp
inputStamp path = do
    size <- getFileSize path
    modified <- getModificationTime path
    header <- withFile path ReadMode hGetLine
    pure (takeFileName path, size, take 19 (show modified), header)

rememberInput :: FilePath -> String -> IO (Result String String)
rememberInput path input = do
    stamp <- inputStamp path
    modifyMVar preparedStamps $ \known -> pure (Map.insert path stamp known, Ok input)

cachedContentKey :: FilePath -> [String] -> [(FilePath, [String])] -> IO (Result String String) -> IO (Result String String)
cachedContentKey entry flags dependencies make = do
    cache <- cacheDirectory
    case cache of
        Error e -> pure (Error e)
        Ok dir -> do
            let identity = fingerprint [show (preparationSnapshot, entry, flags, os, arch)]
                path = dir </> ("content-key-" ++ identity)
                inputs = [preparedInputPath dir dependency options | (dependency, options) <- dependencies]
                decode body = case break (== '\n') body of
                    (header, '\n' : record) | header == fingerprint [identity, record] -> case reads record of
                        [((key, stamps), rest)] | all isSpace rest && length key == 16 && all isHexDigit key
                            && [file | (file, _, _, _) <- stamps] == map takeFileName inputs -> Just (key, stamps)
                        _ -> Nothing
                    _ -> Nothing
            stored <- try (do body <- readFile path; _ <- evaluate (length body); pure body) :: IO (Either IOException String)
            current <- try (mapM inputStamp inputs) :: IO (Either IOException [InputStamp])
            case (stored, current) of
                (Right body, Right stamps) | Just (key, expected) <- decode body, stamps == expected -> pure (Ok key)
                _ -> do
                    result <- make
                    case result of
                        Error e -> pure (Error e)
                        Ok key -> do
                            known <- readMVar preparedStamps
                            case traverse (`Map.lookup` known) inputs of
                                Nothing -> pure (Ok key)
                                Just stamps -> do
                                    let record = show (key, stamps)
                                    mutex <- cacheLock ("content key " ++ path)
                                    _ <- try (withMVar mutex $ \_ -> bracket (openLockHandle (path ++ ".lock")) hClose $ \lock -> do
                                        hLock lock ExclusiveLock
                                        bracket (openTempFileCloexec dir "content-key.tmp") cleanupPrepared $ \(temporary, handle) -> do
                                            hPutStr handle (fingerprint [identity, record] ++ "\n" ++ record)
                                            hClose handle
                                            renameFile temporary path) :: IO (Either IOException ())
                                    pure (Ok key)

cleanupPrepared :: (FilePath, Handle) -> IO ()
cleanupPrepared (path, handle) = do
    _ <- try (hClose handle) :: IO (Either IOException ())
    _ <- try (removeFile path) :: IO (Either IOException ())
    pure ()

cachedPreparedInput :: FilePath -> [String] -> (String -> Bool) -> IO (Result String String) -> IO (Result String String)
cachedPreparedInput entry flags valid build = do
    cache <- cacheDirectory
    case cache of
        Error e -> pure (Error e)
        Ok dir -> do
            let key = fingerprint [show (preparationSnapshot, entry, flags)]
                path = preparedInputPath dir entry flags
            mutex <- cacheLock ("prepared " ++ path)
            withMVar mutex $ \_ -> bracket (openLockHandle (path ++ ".lock")) hClose $ \handle -> do
                hLock handle ExclusiveLock
                stored <- try (do body <- readFile path; _ <- evaluate (length body); pure body) :: IO (Either IOException String)
                let payload = case stored of
                        Right body -> case break (== '\n') body of
                            (header, '\n' : input)
                                | header == fingerprint [key, input] && valid input -> Just input
                            _ -> Nothing
                        Left _ -> Nothing
                case payload of
                    Just input -> rememberInput path input
                    Nothing -> do
                        result <- build
                        case result of
                            Error e -> pure (Error e)
                            Ok input -> do
                                _ <- evaluate (length input)
                                if not (valid input) then pure (Error "invalid prepared input") else do
                                    bracket (openTempFileCloexec dir "prepared.tmp") cleanupPrepared $ \(temporary, output) -> do
                                        hPutStr output (fingerprint [key, input] ++ "\n" ++ input)
                                        hClose output
                                        renameFile temporary path
                                    rememberInput path input

{-# NOINLINE preparedPrograms #-}
preparedPrograms :: MVar (Map.Map FilePath (MVar (Maybe String)))
preparedPrograms = unsafePerformIO (newMVar Map.empty)

prepareProgram :: FilePath -> Result Program String -> IO (Result (Program, String) String)
prepareProgram = prepareProgramUsing bootstrapInputs

prepareProgramUsing :: BootstrapInputs -> FilePath -> Result Program String -> IO (Result (Program, String) String)
prepareProgramUsing inputs entry raw = do
    slot <- modifyMVar preparedPrograms $ \made -> case Map.lookup entry made of
        Just box -> pure (made, box)
        Nothing -> do
            box <- newMVar Nothing
            pure (Map.insert entry box made, box)
    modifyMVar slot $ \made -> case made of
        Just text -> pure (made, Ok (program, text))
        Nothing -> do
            input <- cachedPreparedInput entry [] valid $ case raw of
                Error e -> pure (Error e)
                Ok source -> do
                    zero <- cachedSeed
                    case zero of
                        Error e -> pure (Error e)
                        Ok seed -> do
                            owned <- ownedWithInputs inputs seed source
                            case owned of
                                Error e -> pure (Error e)
                                Ok readyOwned -> do
                                    modifyMVar ownedToolCache (\m -> pure (Map.insert (seed, entry) readyOwned m, ()))
                                    pure (writeOwnedProgram readyOwned)
            case input of
                Error e -> pure (Nothing, Error e)
                Ok text -> pure (Just text, Ok (program, text))
  where
    program = case raw of Ok value -> value; Error e -> error e
    valid input = case readProgram input of Ok _ -> True; Error _ -> False

ownedContentKey :: String -> String -> [String] -> String
ownedContentKey producer input flags = fingerprint [show
    (producer, input, runtimeIdentity, os, arch, ["-O2", "-Wno-override-module"] ++ flags)]

{-# NOINLINE preparedKeys #-}
preparedKeys :: MVar (Map.Map (FilePath, String, [String]) String)
preparedKeys = unsafePerformIO (newMVar Map.empty)

preparedContentKey :: FilePath -> String -> String -> [String] -> IO String
preparedContentKey entry producer input flags = modifyMVar preparedKeys $ \known ->
    case Map.lookup (entry, producer, flags) known of
        Just key -> pure (known, key)
        Nothing -> do
            let key = ownedContentKey producer input flags
            _ <- evaluate (length key)
            pure (Map.insert (entry, producer, flags) key known, key)

prepareEmitterInput :: IO (Result (Program, String) String)
prepareEmitterInput = prepareEmitterInputUsing bootstrapInputs

prepareEmitterInputUsing :: BootstrapInputs -> IO (Result (Program, String) String)
prepareEmitterInputUsing inputs = prepareProgramUsing inputs emitterEntry (bootstrapProgram inputs emitterEntry)

derivedKey :: FilePath -> Result Program String -> [String] -> IO (Result String String)
derivedKey entry raw flags = do
    selected <- emitterIdentity
    case selected of
        Error e -> pure (Error e)
        Ok identity -> cachedEmitterContentKeyFor identity entry flags [(entry, [])] $
            fmap (mapResult (\(key, _, _) -> key)) (preparedDerivedFor identity entry raw flags)

guardEmitterDirectory :: (Bool, String, FilePath) -> IO (Result a String) -> IO (Result a String)
guardEmitterDirectory (_, _, directory) action = do
    before <- cacheDirectory
    case before of
        Error e -> pure (Error e)
        Ok actual | actual /= directory -> pure (Error "emitter cache directory changed during operation")
        Ok _ -> do
            result <- action
            after <- cacheDirectory
            pure $ case after of
                Error e -> Error e
                Ok actual | actual == directory -> result
                          | otherwise -> Error "emitter cache directory changed during operation"

cachedEmitterContentKeyFor :: (Bool, String, FilePath) -> FilePath -> [String] -> [(FilePath, [String])] -> IO (Result String String) -> IO (Result String String)
cachedEmitterContentKeyFor selected@(pinned, producer, _) entry flags dependencies make =
    guardEmitterDirectory selected $ cachedContentKey entry (flags ++ ["emitter-producer=" ++ producer])
        (if pinned then dependencies else (emitterEntry, []) : dependencies) (guardEmitterDirectory selected make)

preparedDerivedFor :: (Bool, String, FilePath) -> FilePath -> Result Program String -> [String] -> IO (Result (String, Program, String) String)
preparedDerivedFor = preparedDerivedUsing bootstrapInputs

preparedDerivedUsing :: BootstrapInputs -> (Bool, String, FilePath) -> FilePath -> Result Program String -> [String] -> IO (Result (String, Program, String) String)
preparedDerivedUsing inputs selected@(_, producer, _) entry raw flags = guardEmitterDirectory selected $ do
    prepared <- prepareProgramUsing inputs entry raw
    case prepared of
        Error e -> pure (Error e)
        Ok (program, input) -> do
            key <- preparedContentKey entry producer input flags
            pure (Ok (key, program, input))

emitterKey :: IO (Result String String)
emitterKey = mapResult (\(_, key, _) -> key) <$> emitterIdentity

emitterIdentity :: IO (Result (Bool, String, FilePath) String)
emitterIdentity = emitterIdentityUsing bootstrapInputs

emitterIdentityUsing :: BootstrapInputs -> IO (Result (Bool, String, FilePath) String)
emitterIdentityUsing inputs = emitterIdentityAgainstUsing inputs emitterSeedConstruction

-- The published emitter is the one used when this build knows the association
-- the pin carries and the source it was written for is the source here; an
-- unknown build profile, another association or changed source all make it
-- from source instead. (The association is the pin's second word; the tests
-- give one of their own.)
emitterIdentityAgainst :: String -> IO (Result (Bool, String, FilePath) String)
emitterIdentityAgainst = emitterIdentityAgainstUsing bootstrapInputs

emitterIdentityAgainstUsing :: BootstrapInputs -> String -> IO (Result (Bool, String, FilePath) String)
emitterIdentityAgainstUsing inputs association = do
    ready <- prepareBootstrapUsing inputs
    case ready of
        Error e -> pure (Error e)
        Ok () -> do
            construction <- emitterConstruction
            sourceMatches <- if matchesConstruction construction association
                then emitterSourcesMatch else pure False
            directory <- cacheDirectory
            case directory of
                Error e -> pure (Error e)
                Ok dir | sourceMatches -> do
                    verified <- guardEmitterDirectory (True, seedHash, dir) emitterSeedFile
                    pure (mapResult (const (True, seedHash, dir)) verified)
                Ok dir -> do
                    source <- guardEmitterDirectory (False, "source", dir) (sourceEmitterKey inputs)
                    pure (mapResult (\key -> (False, key, dir)) source)

sourceEmitterKey :: BootstrapInputs -> IO (Result String String)
sourceEmitterKey inputs = cachedContentKey emitterEntry [] [(emitterEntry, [])] $ do
    prepared <- prepareEmitterInputUsing inputs
    case prepared of
        Error e -> pure (Error e)
        Ok (_, input) -> Ok <$> preparedContentKey emitterEntry seedHash input []

parserKey :: IO (Result String String)
parserKey = do
    ready <- prepareBootstrap
    case ready of
        Error e -> pure (Error e)
        Ok () -> derivedKey "lib/parser/parser.tersus" (toolProgram "lib/parser/parser.tersus") []

validationEntry :: FilePath
validationEntry = "lib/validation/driver.tersus"

prepareValidator :: IO (Result (String, Program, String) String)
prepareValidator = do
    selected <- emitterIdentity
    case selected of Error e -> pure (Error e); Ok producer -> prepareValidatorFor producer

prepareValidatorFor :: (Bool, String, FilePath) -> IO (Result (String, Program, String) String)
prepareValidatorFor = prepareValidatorForUsing bootstrapInputs

prepareValidatorForUsing :: BootstrapInputs -> (Bool, String, FilePath) -> IO (Result (String, Program, String) String)
prepareValidatorForUsing inputs producer = preparedDerivedUsing inputs producer "validator" (bootstrapProgram inputs validationEntry) ["-O2"]

cachedUncheckedValidatorFrom :: (Bool, String, FilePath) -> String -> String -> IO (Result FilePath String)
cachedUncheckedValidatorFrom = cachedUncheckedValidatorFromUsing bootstrapInputs

cachedUncheckedValidatorFromUsing :: BootstrapInputs -> (Bool, String, FilePath) -> String -> String -> IO (Result FilePath String)
cachedUncheckedValidatorFromUsing inputs producer@(_, identity, _) key input
    | ownedContentKey identity input ["-O2"] /= key = pure (Error "unchecked validator producer changed during preparation")
    | otherwise = guardEmitterDirectory producer $ cachedProgram "validator-unchecked" key "the validator written in Tersus"
        (\output -> buildPreparedUsing inputs producer ["-O2"] output input)

-- Stage 0 owns the prepared host tools, including the emitter. Its storage erasure
-- does not depend on this gate; ordinary callers still require the validator build.
cachedEmitter :: IO (Result FilePath String)
cachedEmitter = cachedEmitterUsing bootstrapInputs

cachedEmitterUsing :: BootstrapInputs -> IO (Result FilePath String)
cachedEmitterUsing inputs = do
    ready <- housekeepingEmitterUsing inputs
    case ready of
        Error e -> pure (Error e)
        Ok _ -> cachedEmitterExe inputs

cachedEmitterExe :: BootstrapInputs -> IO (Result FilePath String)
cachedEmitterExe inputs = do
    selected <- emitterIdentityUsing inputs
    case selected of
        Error e -> pure (Error e)
        Ok identity -> emitterForIdentityUsing inputs identity

emitterForIdentity :: (Bool, String, FilePath) -> IO (Result FilePath String)
emitterForIdentity = emitterForIdentityUsing bootstrapInputs

emitterForIdentityUsing :: BootstrapInputs -> (Bool, String, FilePath) -> IO (Result FilePath String)
emitterForIdentityUsing inputs selected@(pinned, identity, _) = guardEmitterDirectory selected $
    if pinned then cachedSeed else buildSourceEmitter inputs identity

cachedSourceEmitter :: IO (Result FilePath String)
cachedSourceEmitter = cachedSourceEmitterUsing bootstrapInputs

cachedSourceEmitterUsing :: BootstrapInputs -> IO (Result FilePath String)
cachedSourceEmitterUsing inputs = do
    ready <- housekeepingEmitterUsing inputs
    case ready of
        Error e -> pure (Error e)
        Ok _ -> do
            source <- sourceEmitterKey inputs
            case source of Error e -> pure (Error e); Ok identity -> buildSourceEmitter inputs identity

buildSourceEmitter :: BootstrapInputs -> String -> IO (Result FilePath String)
buildSourceEmitter inputs identity = do
    existing <- cachedProgramIfPresent "emitter" identity
    case existing of
        Error e -> pure (Error e)
        Ok (Just exe) -> pure (Ok exe)
        Ok Nothing -> do
            prepared <- prepareEmitterInputUsing inputs
            case prepared of
                Error e -> pure (Error e)
                Ok (_, input) -> do
                    actual <- preparedContentKey emitterEntry seedHash input []
                    if identity /= actual then pure (Error "source emitter input changed during preparation") else
                        cachedProgram "emitter" actual "the emitter written in Tersus" $ \output -> do
                            zero <- cachedSeed
                            case zero of
                                Error e -> pure (Error e)
                                Ok compiler -> do
                                    ir <- runWithInput compiler input
                                    case ir of
                                        Error e -> pure (Error e)
                                        Ok text -> buildExecutable output text

buildPreparedUsing :: BootstrapInputs -> (Bool, String, FilePath) -> [String] -> FilePath -> String -> IO (Result () String)
buildPreparedUsing inputs identity flags output input = guardEmitterDirectory identity $ do
    emitter <- emitterForIdentityUsing inputs identity
    case emitter of
        Error e -> pure (Error e)
        Ok exe -> do
            ir <- runWithInput exe input
            case ir of
                Error e -> pure (Error e)
                Ok text -> buildExecutableWith flags output text

-- The entry files of the programs the host compiles itself, inside the mir package
emitterEntry :: FilePath
emitterEntry = "lib/mir/emit/emit.tersus"

mirVerifyEntry :: FilePath
mirVerifyEntry = "lib/mir/mir_verify/mir_verify.tersus"

mirEraseEntry :: FilePath
mirEraseEntry = "lib/mir/mir_erase/mir_erase.tersus"

-- A program of the mir package compiled through the module pipeline from the
-- embedded package files: linked, and not validated. The validator is itself
-- one of the programs the host makes (ValidatorNative), so the host's programs
-- are the bootstrap, each validated as any program is by its own tests
-- (testHostValidation). It is not erased first: the host's own programs hold
-- no permission at runtime (their ghosts are the statements of their proofs,
-- which the executor and the data writer alike pass over), and erasing one to
-- make the eraser would need the eraser made already.
{-# NOINLINE linkedPrograms #-}
linkedPrograms :: MVar (Map.Map FilePath (MVar (Maybe Program)))
linkedPrograms = unsafePerformIO (newMVar Map.empty)

{-# NOINLINE toolProgram #-}
toolProgram :: FilePath -> Result Program String
toolProgram = cachedToolProgram bootstrapLoader libPackage

{-# NOINLINE cachedToolProgram #-}
cachedToolProgram :: Loader -> Result LibPackage String -> FilePath -> Result Program String
cachedToolProgram loader libraries entry = unsafePerformIO $ do
    slot <- modifyMVar linkedPrograms $ \made -> case Map.lookup entry made of
        Just box -> pure (made, box)
        Nothing -> do
            box <- newMVar Nothing
            pure (Map.insert entry box made, box)
    modifyMVar slot $ \made -> case made of
        Just program -> pure (made, Ok program)
        Nothing -> case toolProgramWith loader libraries entry of
            Error e -> pure (made, Error e)
            Ok program -> pure (Just program, Ok program)

-- A program the host compiles itself, with the given loader and the compiler libraries it elaborated
toolProgramWith :: Loader -> Result LibPackage String -> FilePath -> Result Program String
toolProgramWith loader libraries entry = compileModulesUsing loader libraries (Snapshot (resolverFromFiles files) entry False) `bindResult` lowerCompiledPackage
  where
    files = if entry == validationEntry then validationPackageFiles else toolPackageFiles

-- A program of the mir package the host compiles itself (the emitter, the checker, the eraser), with the lists of
-- the library, owned by the production ownership tool (stage 1); the bootstrap owns these with stage 0 instead
-- (ownedWith), and the bootstrap fixpoint makes the two the same.
toolOwnedProgram :: FilePath -> Result Program String
toolOwnedProgram entry = unsafePerformIO (toolOwnedProgramUsing ownershipTool entry)

toolOwnedProgramUsing :: IO Tool -> FilePath -> IO (Result Program String)
toolOwnedProgramUsing tool entry = case toolProgram entry of
    Error e -> pure (Error e)
    Ok program -> do
        native <- nativeProgramUsing tool listLibrary program
        case native of
            Error e -> pure (Error e)
            Ok ready -> monomorphizeOwnershipWith tool ready

-- The same for a single source the host compiles itself (the validator, with
-- its driver): lowered, not validated, with the lists of the library.
ownedProgramOf :: String -> Result Program String
ownedProgramOf source =
    lowerSource True source `bindResult` \program ->
        nativeProgram program `bindResult` insertOwnership

{-# NOINLINE nativeProgram #-}
nativeProgram :: Program -> Result Program String
nativeProgram program = unsafePerformIO (nativeProgramWith listLibrary program)

-- The program native code is made of: its writes through places expanded, and each list and Box made of the
-- structs of the given library (the pipeline gives the library it has validated)
nativeProgramWith :: IO (Result [(ModuleId, Program)] String) -> Program -> IO (Result Program String)
nativeProgramWith = nativeProgramWithUsing bootstrapInputs

nativeProgramWithUsing :: BootstrapInputs -> IO (Result [(ModuleId, Program)] String) -> Program -> IO (Result Program String)
nativeProgramWithUsing inputs = nativeProgramWithInputs inputs (ownershipToolUsing inputs)

nativeProgramUsing :: IO Tool -> IO (Result [(ModuleId, Program)] String) -> Program -> IO (Result Program String)
nativeProgramUsing = nativeProgramWithInputs bootstrapInputs

nativeProgramWithInputs :: BootstrapInputs -> IO Tool -> IO (Result [(ModuleId, Program)] String) -> Program -> IO (Result Program String)
nativeProgramWithInputs inputs tool library raw = do
    expanded <- prepareStorageInputWithUsing inputs tool raw
    case expanded of
        Error e -> pure (Error e)
        Ok written
            | not (hasLists written) -> pure (Ok written)
            | otherwise -> do
                units <- library
                pure (lowerLists units written)

prepareStorageInputWith :: IO Tool -> Program -> IO (Result Program String)
prepareStorageInputWith = prepareStorageInputWithUsing bootstrapInputs

prepareStorageInputWithUsing :: BootstrapInputs -> IO Tool -> Program -> IO (Result Program String)
prepareStorageInputWithUsing inputs tool raw = case abiView raw of
    Error e -> pure (Error e)
    Ok program -> do
        ready <- prepareBootstrapUsing inputs
        case ready of
            Error e -> pure (Error e)
            Ok () -> pruneExpandWith tool program

{-# NOINLINE emitterOwnedProgram #-}
emitterOwnedProgram :: Result Program String
emitterOwnedProgram = unsafePerformIO (toolOwnedProgramUsing sourceTool emitterEntry)
  where
    sourceTool = do
        emitter <- cachedSourceEmitter
        pure $ case emitter of Error e -> ToolFailed e; Ok exe -> ToolNative exe

-- Ordinary std::core storage (List, Box, their Drop impls, and lib/std/core/storage.tersus).
-- Compiled once through the ordinary std LoadPackage path and validated by ValidatorNative before use.
nativeStorage :: Result ([(ModuleId, Program)], Program) String
nativeStorage = nativeStorageUsing bootstrapInputs

nativeStorageUsing :: BootstrapInputs -> Result ([(ModuleId, Program)], Program) String
nativeStorageUsing inputs = bootstrapLibraries inputs `bindResult` \pkg -> case Map.lookup "core" (libPrograms pkg) of
    Nothing -> Error "internal: no compiled std::core unit"
    Just core ->
        let storage = progStorage core
            dropNames = Set.fromList [callee | owner <- [T.storageList storage, T.storageBox storage], Just callee <- [dropFunction core owner]]
            helperNames = Set.fromList (map nativeHelperName ["listNew", "listLen", "listGet", "listFirst", "listLast", "listPop", "listSet", "listPush", "listPushGrow", "listFilled", "boxNew", "boxUnbox"])
            keepFns = dropNames <> helperNames
            storageTypeNames = Set.fromList [T.storageList storage, T.storageBox storage]
            templateTypeNames = Set.fromList [T.storageList storage ++ "<'T>", T.storageBox storage ++ "<'T>"]
            storageProg = core
                { progTypes = Map.filterWithKey (\k _ -> Set.member k templateTypeNames || "Tuple" `isPrefixOf` k) (progTypes core)
                , progGenerics = Map.restrictKeys (progGenerics core) storageTypeNames
                , progGenericEnums = Map.empty
                , progInvariants = Map.restrictKeys (progInvariants core) storageTypeNames
                , progBounded = Map.empty
                , progInstances = Map.empty
                , progFunctions = Map.restrictKeys (progFunctions core) keepFns
                }
         in Ok ([(libModuleId "core", storageProg)], storageProg)

storageProgram :: Program
storageProgram = case nativeStorage of
    Error e -> error e
    Ok (_, program) -> program

listLibrary :: IO (Result [(ModuleId, Program)] String)
listLibrary = listLibraryUsing bootstrapInputs

listLibraryUsing :: BootstrapInputs -> IO (Result [(ModuleId, Program)] String)
listLibraryUsing inputs = do
    ready <- prepareBootstrapUsing inputs
    case ready of
        Error e -> pure (Error e)
        Ok () -> modifyMVar storageBox $ \saved -> case saved of
            Just units -> pure (saved, Ok units)
            Nothing -> do
                result <- case nativeStorageUsing inputs of
                    Error e -> pure (Error e)
                    Ok (_, storageProg) -> do
                        erased <- case erasureInput storageProg of
                            Error e -> pure (Error e)
                            -- E1 and the validator both need these units before they can be built.
                            Ok input -> eraseWith cachedSeed input
                        case erased of
                            Error e -> pure (Error e)
                            Ok core -> do
                                let units = storageProviders storageProg core
                                _ <- evaluate (sum [length (writeProgram program) | (_, program) <- units])
                                pure (Ok units)
                let keep = case result of Ok units -> Just units; Error _ -> Nothing
                pure (keep, result)
  where
    storageProviders storageProg erased =
        let storage = progStorage storageProg
            dropNames = Set.fromList [callee | owner <- [T.storageList storage, T.storageBox storage], Just callee <- [dropFunction storageProg owner]]
            coreUnit = erased{progOwnership = Just Map.empty}
            dropSourceUnit = storageProg
                { progTypes = Map.empty
                , progGenerics = Map.empty
                , progGenericEnums = Map.empty
                , progInvariants = Map.empty
                , progBounded = Map.empty
                , progInstances = Map.empty
                , progFunctions = Map.restrictKeys (progFunctions storageProg) dropNames
                , progOwnership = Just Map.empty
                }
         in [(libModuleId "core", coreUnit), (ownerSourceId, dropSourceUnit)]

-- The erased program and the program it was erased from, joined: the types and the functions are the
-- eraser's, and what the data does not carry is the program's own, scrubbed of its permissions
mergeErased :: Program -> Program -> Program
mergeErased original erased =
    erased
        { progGenerics = Map.map scrubGeneric (progGenerics original)
        , progGenericEnums = Map.map scrubGenericEnum (progGenericEnums original)
        , progFunctions = Map.mapWithKey mergeFunction (progFunctions erased)
        , progMain = mergeFn original (progMain original) (progMain erased)
        , progProtocols = progProtocols original
        , progOwnership = progOwnership original
        }
  where
    scrubGeneric (params, fields) = (params, [(f, t) | (f, t) <- fields, not (ghostType original t)])
    scrubGenericEnum (params, variants) = (params, [(v, [(f, t) | (f, t) <- fields, not (ghostType original t)]) | (v, fields) <- variants])
    mergeFunction name erasedFn = case Map.lookup name (progFunctions original) of
        Nothing -> erasedFn
        Just originalFn -> mergeFn original originalFn erasedFn

mergeFn :: Program -> Function -> Function -> Function
mergeFn program originalFn erasedFn =
    erasedFn
        { fnSpec = scrubbedSpec
        , fnBlocks = Map.mapWithKey mergeBlock (fnBlocks erasedFn)
        }
  where
    ghosts = Set.fromList [l | (l, d) <- Map.toList (fnLocals originalFn), ghostType program (localType d)]
    ghost l = l `Set.member` ghosts
    scrub = Map.filterWithKey (\k o -> not ("$opaque " `isPrefixOf` k) && not (ghostOperand o))
    ghostOperand o = case o of
        Copy l -> ghost l
        Move l -> ghost l
        Const _ -> False
    scrubbedSpec =
        (fnSpec originalFn)
            { specEnv = scrub (specEnv (fnSpec originalFn))
            , specLoops = Map.map (\ls -> ls{loopEnv = scrub (loopEnv ls)}) (specLoops (fnSpec originalFn))
            }
    mergeBlock b erasedBlock = case Map.lookup b (fnBlocks originalFn) of
        Nothing -> erasedBlock
        Just (BasicBlock originalStmts _) ->
            erasedBlock{blockStatements = mergeStatements originalStmts (blockStatements erasedBlock)}
    -- The statements the eraser wrote are the runtime statements of the original, in its order; the ghost
    -- statements go back among them where they stood, and a dissolve is the statement it became
    mergeStatements [] rest = rest
    mergeStatements (stmt : more) rest = case stmt of
        Ghost _ (GhostDissolve l)
            | ghost l -> mergeStatements more rest
            | otherwise -> takeNext rest $ \next -> next : mergeStatements more (dropNext rest)
        Ghost env g -> Ghost (scrub env) g : mergeStatements more rest
        Assign d rv
            | ghost d && d /= Local 0 -> case rv of
                ListOp op _ | not (ghostOp op) -> takeNext rest $ \next -> next : mergeStatements more (dropNext rest)
                _ -> mergeStatements more rest
        _ -> takeNext rest $ \next -> next : mergeStatements more (dropNext rest)
    takeNext [] _ = []
    takeNext (next : _) use = use next
    dropNext [] = []
    dropNext (_ : rest) = rest

-- Whether a value of the type exists only for the validator: a permission, or a struct whose fields all
-- are (and that has some), read off the declarations of the program
ghostType :: Program -> Type -> Bool
ghostType program = go (0 :: Int)
  where
    go depth ty
        | depth > 16 = False
        | otherwise = case ty of
            TBlock _ -> True
            TNamed n _ -> case Map.lookup n (progTypes program) of
                Just (StructDecl fields@(_ : _)) -> all (go (depth + 1) . snd) fields
                _ -> False
            _ -> False

trim :: String -> String
trim = dropWhileEnd . dropWhile (== '\n')
  where
    dropWhileEnd = reverse . dropWhile (== '\n') . reverse

trimEnd :: String -> String
trimEnd = reverse . dropWhile (== '\n') . reverse

stage :: String -> Result a String -> Result a String
stage _ (Ok a) = Ok a
stage prefix (Error e) = Error (prefix ++ e)
