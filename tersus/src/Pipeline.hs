{-# LANGUAGE PatternSynonyms #-}
{-# OPTIONS_GHC -fno-cse -fno-full-laziness #-}

module Pipeline
    ( validatedSource
    , compileSource
    , validatedSourceNoPrelude
    , compileSourceNoPrelude
    , validatedSourceUsing
    , compileSourceUsing
    , loadFromEntry
    , loadFromFilesystem
    , loadFromFilesystemWithOptions
    , loadFromSource
    , CompiledModule (..)
    , CompiledPackage (..)
    , compileModules
    , compileModulesValidated
    , oneMarkerEach
    , compileModulesBootstrap
    , compileModulesBootstrapWith
    , compileModulesToProgram
    , checkSourceInput
    , checkSourceInputAll
    , checkModulesAll
    , compileSourceInputWith
    , compileModulesToOwned
    , erasedModuleProgram
    , ownedModuleProgram
    , ownedModuleProgramUsing
    , assumptionsOfPackage
    , ownedSource
    , ownedOfProgram
    , prepareForNative
    , prepareForNativeUsing
    , nativeProgram
    , validateStatements
    , runStatements
    , assumptionsOf
    , assumptionsOfNoPrelude
    , assumptionsOfStatements
    ) where

import Control.Concurrent.MVar (MVar, modifyMVar, newMVar)
import qualified Data.Map as Map
import qualified Data.Set as Set
import qualified Mir as M
import Compile (lowerSourceUsing, lowerStatements)
import ElaboratorTool (Loader, sourceLoader, usesFrontendSeed)
import LibPackage (compileLibPackageWith, libPackage)
import PackageCompile (CompiledModule (..), CompiledPackage (..), assumptionsOfPackage, compileModules, compileModulesLinked, compileModulesUsing, lowerCompiledPackage)
import Link (pruneProgram)
import qualified Modules as Mod
import MirHousekeeping (eraseGhosts, insertOwnership, verifyProgram)
import qualified MirHousekeeping as Housekeeping
import MirEval (MirValue, runProgram)
import ValidatorNative (validateCompiled, validateCompiledUsing, validationRefusalsFiltered, prepareCheckedBootstrap)
import qualified ParserSeed
import Seed (frontendSeedOverride, selectExplicitFrontendSeed)
import System.Environment (lookupEnv)
import MirCopies (withoutGeneric)
import System.IO.Unsafe (unsafePerformIO)
import ParsedFile (fileBody)
import Pretty (renderVarProof, renderExpression)
import Syntax (Expression (..), FunctBody (..), Statement (..), ValidationStatement (..), Value (..))
import Types (Size (..), Type (..))
import Utils

-- The stages a program goes through, each built on the one before and each giving back what the next needs:
--
--   source -> AST and checked AST (the loader written in Tersus reads and elaborates it in one process, Compile.lowerSourceUsing) -> MIR (lowering, in Compile) -> checked MIR (verifyProgram) -> validated MIR (validateCompiled: the validator written in Tersus, compiled to native code) -> executed (runProgram)
--                                                                    or -> owned MIR (ownedSource) -> LLVM IR (the emitter written in Tersus, see Bootstrap)
--
-- The validated MIR has its permissions (ghost values, POINTERS.md) taken out by `eraseGhosts` before anything runs it or makes native code of it.
-- The check of the MIR and the erasure are the programs written in Tersus for them, run by MirHousekeeping.
--
-- The program is type checked once, by `elaborate`; the lowering takes its result and the validator the MIR. Errors name
-- the stage that refused the program, as the command line prints them.

-- What a program takes on trust (POINTERS.md, Assumptions), with the place it is written at. The validator proves everything else.
assumptionsOf :: String -> Result [String] String
assumptionsOf = assumptionsOfNoPrelude False

assumptionsOfNoPrelude :: Bool -> String -> Result [String] String
assumptionsOfNoPrelude noPrelude source =
    case Mod.graphResult (Mod.sourceSnapshot Mod.defaultLoadOptions{Mod.noPrelude = noPrelude} source) sourceLoader of
        Left err -> Error err
        Right (Mod.StandaloneResult _ parsed) -> Ok (assumptionsOfStatements (fileBody parsed))
        Right (Mod.PackageResult pkg) ->
            Ok (concat [assumptionsOfStatements (fileBody (Mod.loadedParsed f)) | m <- Mod.packageModules pkg, Mod.loadedModuleId m == Mod.packageEntryModule pkg, f <- Mod.loadedModuleFiles m])

assumptionsOfStatements :: [Statement] -> [String]
assumptionsOfStatements = snd . statements Nothing
  where
    statements place = foldl (\(p, found) stmt -> let (p', more) = statement p stmt in (p', found ++ more)) (place, [])
    statement place stmt = case stmt of
        Mark line column -> (Just (line, column), [])
        ValidationStatement (Assume p) -> (place, [at place ("assume " ++ renderVarProof p)])
        AxiomDef name args _ _ -> (place, [at place ("axiom " ++ name ++ "(" ++ commas args ++ ")")])
        ExternDef name -> (place, [at place ("extern fn " ++ name)])
        Assign _ (Val (VFunct _ _ _ (NativeFunct _ _ body) _)) -> (place, snd (statements place body))
        AssignDeref lhs rhs -> (place, expression place lhs ++ expression place rhs)
        Assign _ e -> (place, expression place e)
        Let _ e -> (place, expression place e)
        Return e -> (place, expression place e)
        Block body -> (place, snd (statements place body))
        If c yes no -> (place, expression place c ++ snd (statements place yes) ++ snd (statements place no))
        While c _ _ body -> (place, expression place c ++ snd (statements place body))
        PackLoop _ _ _ lo hi _ _ body -> (place, expression place lo ++ expression place hi ++ snd (statements place body))
        ImplDef _ _ _ _ _ body -> (place, snd (statements place body))
        BoundedDef _ s -> (place, snd (statement place s))
        _ -> (place, [])
    expression place e = case e of
        F (Var name) args | name `elem` ["Block::assume", "Block::assumeShared"] -> at place (renderExpression e) : concatMap (expression place) args
        F f args -> concatMap (expression place) (f : args)
        IfExpr c yes no -> concatMap (expression place) [c, yes, no]
        BlockExpr body result -> snd (statements place body) ++ expression place result
        Ascribed inner _ -> expression place inner
        _ -> []
    at place text = maybe "in a library: " (\(line, column) -> "line " ++ show line ++ ":" ++ show column ++ ": ") place ++ text
    commas = foldr1' (\a b -> a ++ ", " ++ b)
    foldr1' _ [] = ""
    foldr1' f xs = foldr1 f xs

-- The MIR of a program that passes every check, before its ghosts are erased: what the eraser written in Tersus
-- (lib/mir/mir_erase/mir_erase.tersus) is given, as `tersus mir --ghost-data` writes it
validatedSource :: String -> Result M.Program String
validatedSource = validatedSourceNoPrelude False

validatedSourceNoPrelude :: Bool -> String -> Result M.Program String
validatedSourceNoPrelude noPrelude = validatedSourceUsing sourceLoader noPrelude

-- With the loader that reads and checks the source given (a test substitutes one)
validatedSourceUsing :: Loader -> Bool -> String -> Result M.Program String
validatedSourceUsing loader noPrelude source =
    lowerSourceUsing loader libPackage noPrelude True source `bindResult` \program ->
        checkedLowered program `bindResult` \checked ->
            stage "Validation failed: " (validateCompiled (oneMarkerEach checked)) `bindResult` \_ ->
                Ok (withoutGeneric checked)

-- The MIR of a program that passes every check
compileSource :: String -> Result M.Program String
compileSource = compileSourceNoPrelude False

compileSourceNoPrelude :: Bool -> String -> Result M.Program String
compileSourceNoPrelude noPrelude source = validatedSourceNoPrelude noPrelude source `bindResult` eraseGhosts

compileSourceUsing :: Loader -> Bool -> String -> Result M.Program String
compileSourceUsing loader noPrelude source = validatedSourceUsing loader noPrelude source `bindResult` eraseGhosts

-- The production loads; the default Modules loads are the seed's, for the compiler's own code.
loadFromEntry :: Mod.Resolver -> FilePath -> Either String Mod.LoadResult
loadFromEntry = Mod.loadFromEntryWith sourceLoader

loadFromFilesystem :: FilePath -> IO (Either String Mod.LoadResult)
loadFromFilesystem = loadFromFilesystemWithOptions Mod.defaultLoadOptions

loadFromFilesystemWithOptions :: Mod.LoadOptions -> FilePath -> IO (Either String Mod.LoadResult)
loadFromFilesystemWithOptions = Mod.loadFromFilesystemWithOptions sourceLoader

loadFromSource :: Mod.LoadOptions -> String -> IO (Either String Mod.LoadResult)
loadFromSource = Mod.loadFromSourceWith sourceLoader

-- A lowered program that the checker written in Tersus (MirHousekeeping) accepts; a refusal is the
-- lowering's, as it was when the lowering checked its own work
checkedLowered :: M.Program -> Result M.Program String
checkedLowered = checkedLoweredUsing Housekeeping.bootstrapInputs

checkedLoweredUsing :: Housekeeping.BootstrapInputs -> M.Program -> Result M.Program String
checkedLoweredUsing inputs program = case Housekeeping.verifyProgramUsing inputs program of
    Ok () -> Ok program
    Error e -> Error ("Lowering failed: Lowering produced a malformed program: " ++ e)

-- The MIR of a program that passes every check, with who owns each value made explicit (the ownership pass), for native code
ownedSource :: String -> Result M.Program String
ownedSource source = compileSource source `bindResult` ownedOfProgram

prepareForNative :: M.Program -> Result M.Program String
prepareForNative = prepareForNativeUsing Housekeeping.bootstrapInputs

prepareForNativeUsing :: Housekeeping.BootstrapInputs -> M.Program -> Result M.Program String
prepareForNativeUsing inputs program =
    -- (a reference to an unsized value is a pointer and a size together, which the emitter does not
    -- carry yet, so it is refused here rather than miscompiled)
    if any unsizedRef (M.progMain program : Map.elems (M.progFunctions program))
        then Error "a reference to an unsized value (&Array<T>) is not in native code yet: run it with eval, or check it"
        else nativeProgramUsing inputs program
  where
    unsizedRef fn = any (\d -> hasUnsizedRef (M.localType d)) (Map.elems (M.fnLocals fn)) || maybe False hasUnsizedRef (M.fnReturns fn)
    hasUnsizedRef ty = case ty of
        TRef inner -> isUnsized inner
        TMutRef inner -> isUnsized inner
        _ -> False
    isUnsized (TArrayOf _ SizeAny) = True
    isUnsized _ = False

ownedOfProgram :: M.Program -> Result M.Program String
ownedOfProgram program =
    prepareForNative program `bindResult` insertOwnership `bindResult` \owned ->
        stage "Ownership failed: " (verifyProgram owned) `bindResult` \_ -> Ok owned

-- The program that native code is made of: a validated program with each list and Box made of the library's structs (see MirLists).
-- Each Uninit<T> is already a T in it: the erasure makes it one (it is laid out as one: an empty one is the words of a T cleared, which own nothing)
{-# NOINLINE nativeProgram #-}
nativeProgram :: M.Program -> Result M.Program String
nativeProgram = nativeProgramUsing Housekeeping.bootstrapInputs

{-# NOINLINE nativeProgramUsing #-}
nativeProgramUsing :: Housekeeping.BootstrapInputs -> M.Program -> Result M.Program String
nativeProgramUsing inputs program = unsafePerformIO (Housekeeping.nativeProgramWithUsing inputs (listLibraryUsing inputs) program)

{-# NOINLINE checkedStorageBox #-}
checkedStorageBox :: MVar (Maybe [(Mod.ModuleId, M.Program)])
checkedStorageBox = unsafePerformIO (newMVar Nothing)

listLibraryUsing :: Housekeeping.BootstrapInputs -> IO (Result [(Mod.ModuleId, M.Program)] String)
listLibraryUsing inputs = do
    ready <- Housekeeping.prepareBootstrapUsing inputs
    case ready of
        Error e -> pure (Error e)
        Ok () -> modifyMVar checkedStorageBox $ \saved -> case saved of
            Just units -> pure (saved, Ok units)
            Nothing -> do
                result <- case Housekeeping.nativeStorageUsing inputs `bindResult` \(_, program) -> checkedLoweredUsing inputs program of
                    Error e -> pure (Error e)
                    Ok _ -> Housekeeping.listLibraryUsing inputs
                let keep = case result of Ok units -> Just units; Error _ -> Nothing
                pure (keep, result)

-- Checks and validates a program given as statements, with the validator written in Tersus
validateStatements :: [Statement] -> Result () String
validateStatements stmts = lowerStatements stmts `bindResult` validateLowered

validateLowered :: M.Program -> Result () String
validateLowered program =
    (case verifyProgram program of
        Ok () -> Ok program
        Error e -> Error ("Lowering produced a malformed program: " ++ e))
        `bindResult` validateCompiled

-- Runs a program given as statements, once it type checks, without validating it
runStatements :: [Statement] -> Result (Maybe MirValue) String
runStatements stmts = lowerStatements stmts `bindResult` runLowered

runLowered :: M.Program -> Result (Maybe MirValue) String
runLowered program =
    (case verifyProgram program of
        Ok () -> Ok program
        Error e -> Error ("Lowering produced a malformed program: " ++ e))
        `bindResult` eraseGhosts `bindResult` runProgram


-- A package's modules lowered, linked and validated (by the validator
-- written in Tersus, as a single-file program is)
compileModulesValidated :: Mod.Snapshot -> Result M.Program String
compileModulesValidated pkg = validateLinked validateCompiled (compileModulesLinked pkg)

validateLinked :: (M.Program -> Result () String) -> Result M.Program String -> Result M.Program String
validateLinked validate linked = linked `bindResult` \program ->
    stage "Validation failed: " (validate (oneMarkerEach program)) `bindResult` \_ -> Ok (withoutGeneric program)

-- Linking makes one function of a definition several modules make alike (a
-- library each module is given, an identical extern), and each module's
-- marker of that definition stays: one of each is kept for the validator,
-- which would take two for two definitions of one function.
oneMarkerEach :: M.Program -> M.Program
oneMarkerEach program =
    let (seen, main') = dedupeFunction Set.empty (M.progMain program)
        (_, functions') = Map.mapAccum dedupeFunction seen (M.progFunctions program)
     in program{M.progMain = main', M.progFunctions = functions'}
  where
    dedupeFunction seen fn =
        let (seen', blocks') = Map.mapAccum dedupeBlock seen (M.fnBlocks fn)
         in (seen', fn{M.fnBlocks = blocks'})
    dedupeBlock seen block =
        let (kept, seen') = foldl keep ([], seen) (M.blockStatements block)
         in (seen', block{M.blockStatements = reverse kept})
    keep (acc, seen) statement = case statement of
        M.Ghost _ (M.GhostFunction name _ _)
            | Set.member name seen -> (acc, seen)
            | otherwise -> (statement : acc, Set.insert name seen)
        _ -> (statement : acc, seen)

-- A package of the compiler's own programs as the host builds it: linked,
-- its ghosts erased, not validated (see MirHousekeeping.toolProgram)
compileModulesBootstrap :: Mod.Snapshot -> Result M.Program String
compileModulesBootstrap pkg = compileModulesLinked pkg `bindResult` eraseGhosts `bindResult` pruneProgram

-- compileModulesBootstrap with the package's modules and the compiler libraries elaborated by the given loader
compileModulesBootstrapWith :: Loader -> Mod.Snapshot -> Result M.Program String
compileModulesBootstrapWith loader pkg =
    compileModulesUsing loader (compileLibPackageWith loader) pkg `bindResult` lowerCompiledPackage `bindResult` eraseGhosts `bindResult` pruneProgram

compileModulesToProgram :: Mod.Snapshot -> Result M.Program String
compileModulesToProgram pkg = linkedToProgram validateCompiled eraseGhosts (compileModulesLinked pkg)

linkedToProgram :: (M.Program -> Result () String) -> (M.Program -> Result M.Program String)
    -> Result M.Program String -> Result M.Program String
linkedToProgram validate erase linked = validateLinked validate linked `bindResult` eraseModuleUsing erase

erasedModuleProgram :: M.Program -> Result M.Program String
erasedModuleProgram = eraseModuleUsing eraseGhosts

eraseModuleUsing :: (M.Program -> Result M.Program String) -> M.Program -> Result M.Program String
eraseModuleUsing erase program = erase program `bindResult` pruneProgram

checkSourceInput :: Mod.LoadOptions -> FilePath -> Maybe String -> IO (Result () String)
checkSourceInput = compileSourceInputWith (\_ _ -> pure (Ok ()))

checkModulesAll :: Maybe [String] -> Mod.Snapshot -> IO (Result [String] String)
checkModulesAll wanted pkg = case compileModulesLinked pkg of
    Error e -> pure (Error e)
    Ok program -> validationRefusalsFiltered wanted (oneMarkerEach program)

checkSourceInputAll :: Maybe [String] -> Mod.LoadOptions -> FilePath -> Maybe String -> IO (Result [String] String)
checkSourceInputAll wanted options file source = do
    snapshot <- Mod.captureSnapshot options file source
    case snapshot of
        Left e -> pure (Error e)
        Right pkg -> checkModulesAll wanted pkg

compileSourceInputWith :: (Housekeeping.BootstrapInputs -> M.Program -> IO (Result a String))
    -> Mod.LoadOptions -> FilePath -> Maybe String -> IO (Result a String)
compileSourceInputWith finish options file source = do
    override <- lookupEnv frontendSeedOverride
    case override of
        Just path | usesFrontendSeed -> do
            selected <- newMVar Nothing
            let frontend = modifyMVar selected $ \previous -> case previous of
                    Just result -> pure (previous, result)
                    Nothing -> do
                        result <- selectExplicitFrontendSeed path
                        pure (Just result, result)
                parser = ParserSeed.newImportPrefixParserWith frontend
            snapshot <- Mod.captureSnapshotWithParser parser options file source
            case snapshot of
                Left e -> pure (Error e)
                Right pkg -> do
                    ready <- prepareCheckedBootstrap frontend
                    case ready of
                        Error e -> pure (Error e)
                        Ok inputs -> do
                            let linked = compileModulesUsing (Housekeeping.bootstrapPackageLoader inputs)
                                    (Housekeeping.bootstrapLibraries inputs) pkg `bindResult` lowerCompiledPackage
                            finishProgram inputs (linkedToProgram (validateCompiledUsing inputs)
                                    (Housekeeping.eraseGhostsUsing inputs) linked)
        _ -> do
            snapshot <- Mod.captureSnapshot options file source
            case snapshot of
                Left e -> pure (Error e)
                Right pkg -> finishProgram Housekeeping.bootstrapInputs (compileModulesToProgram pkg)
  where
    finishProgram inputs result = case result of
        Error e -> pure (Error e)
        Ok program -> finish inputs program

compileModulesToOwned :: Mod.Snapshot -> Result M.Program String
compileModulesToOwned pkg = compileModulesToProgram pkg `bindResult` ownedModuleProgram

ownedModuleProgram :: M.Program -> Result M.Program String
ownedModuleProgram = ownedModuleProgramUsing Housekeeping.bootstrapInputs

ownedModuleProgramUsing :: Housekeeping.BootstrapInputs -> M.Program -> Result M.Program String
ownedModuleProgramUsing inputs program =
    prepareForNativeUsing inputs program `bindResult` Housekeeping.insertOwnershipUsing inputs `bindResult` \owned ->
        stage "Ownership failed: " (Housekeeping.verifyProgramUsing inputs owned) `bindResult` \_ -> pruneProgram owned


stage :: String -> Result a String -> Result a String
stage _ (Ok a) = Ok a
stage prefix (Error e) = Error (prefix ++ e)
