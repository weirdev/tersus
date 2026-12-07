module PackageCompile
    ( CompiledModule (..)
    , CompiledPackage (..)
    , compileModules
    , compileModulesWith
    , compileModulesUsing
    , lowerCompiledPackage
    , packageLinkInputs
    , compileModulesLinked
    , assumptionsOfPackage
    , packageFailure
    ) where

import Control.Exception (evaluate)
import Data.List (foldl', isPrefixOf)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import qualified Mir as M
import System.IO.Unsafe (unsafePerformIO)
import ElaborateRequest (LoadKind (..), LoadRequest (..), LoadResponse (..), Response (..), acceptedOwnership)
import ElaboratorTool (Loader, sourceLoader)
import Interface (ModuleInterface (..))
import LibPackage (LibPackage (..), coreStorageHelpers, libCatalog, libModuleId, libPackage, stripCoreStorageHelpers)
import Link (linkWithLibraries)
import Lowering (lowerAccepted)
import Mir (Lowered (..))
import MirMoves (finishLowered)
import qualified Modules as Mod
import Native (availableProcessors, runConcurrently)
import Pretty (renderExpression, renderVarProof)
import Syntax (Statement (..))
import Types (Arg (..), OwnershipTransport (..), Storage (..), Type (..))
import Utils

data CompiledModule = CompiledModule
    { compiledModuleId :: Mod.ModuleId
    , compiledInterface :: ModuleInterface
    , compiledLowered :: Result Lowered String -- the unit the elaborator lowered the module to, or why it did not
    , compiledOwnership :: Maybe OwnershipTransport -- the checked ownership facts of a version 2 elaboration
    }
    deriving (Show)

data CompiledPackage = CompiledPackage
    { compiledEntryModule :: Mod.ModuleId
    , compiledCachedCount :: Int
    , compiledModules :: [CompiledModule]
    }
    deriving (Show)

compileModules :: Mod.Snapshot -> Result CompiledPackage String
compileModules = compileModulesWith sourceLoader

compileModulesWith :: Loader -> Mod.Snapshot -> Result CompiledPackage String
compileModulesWith loader = compileModulesUsing loader libPackage

-- The package or standalone unit of the snapshot's entry, loaded and elaborated in order by the loader written in
-- Tersus. When the snapshot uses the exact installed std package, cached std modules compiled through the same
-- LoadPackage path are reused without re-elaboration; custom --std-root and sibling std packages compile freshly.
compileModulesUsing :: Loader -> Result LibPackage String -> Mod.Snapshot -> Result CompiledPackage String
compileModulesUsing loader libraries snapshot =
    let useCache = Mod.usesInstalledStd snapshot
        request = (Mod.loadRequest LoadPackage snapshot){lrLibraries = if useCache then either' [] libCatalog libraries else []}
     in case loader request of
            LoadedModules answers ->
                go answers [] `bindResult` \modules ->
                    if any ((== entry) . compiledModuleId) modules
                        then cachedModules useCache answers modules `bindResult` \(cached, keptModules) ->
                            Ok (CompiledPackage entry (length cached) (cached ++ keptModules))
                        else Error ("internal: the loader did not answer for the entry module " ++ Mod.renderModuleId entry)
            NotLoaded err -> Error (normalizeParseError err)
            _ -> Error "internal: the loader did not answer with the package's modules"
  where
    entry = Mod.entryModuleOf snapshot
    either' d f r = case r of
        Ok a -> f a
        Error _ -> d
    go [] done = Ok (reverse done)
    go ((moduId, _, response) : rest) done = case response of
        Accepted (Just iface) _ _ ->
            let lowered = lowerAccepted response
                facts = acceptedOwnership response
             in case either' [] (uncoveredTypes facts) lowered of
                    [] -> go rest (CompiledModule moduId iface lowered facts : done)
                    missing -> Error ("in module " ++ Mod.renderModuleId moduId ++ ": the ownership facts omit the declared types " ++ unwords missing)
        _ -> Error (packageFailure moduId response)
    cachedModules False _ modules = Ok ([], modules)
    cachedModules True answers modules =
        let present = Set.fromList (map compiledModuleId modules)
            importedStd = Set.fromList [name | (_, deps, _) <- answers, m@(Mod.ModuleId "std" (Just name)) <- deps, Set.notMember m present]
         in if Set.null importedStd
                then Ok ([], modules)
                else libraries `bindResult` \pkg ->
                    let fnOwners = Map.fromList
                            [ (fnName, modName)
                            | (modName, lp) <- Map.toList (libPrograms pkg)
                            , Set.member modName importedStd
                            , fnName <- Map.keys (M.progFunctions lp) ++ Map.keys (M.progBounded lp)
                            ]
                        referenced = referencedStdModules importedStd fnOwners modules
                        seed = Set.intersection importedStd (Set.union referenced (Set.singleton "core"))
                     in if Set.null seed
                            then Ok ([], modules)
                            else
                                let needed = closeStd pkg seed
                                    unused = Set.difference importedStd needed
                                    ordered = [name | name <- libOrder pkg, Set.member name needed, Set.notMember (libModuleId name) present]
                                    unusedFns =
                                        [ fnName
                                        | u <- Set.toList unused
                                        , Just lp <- [Map.lookup u (libPrograms pkg)]
                                        , fnName <- Map.keys (M.progFunctions lp) ++ Map.keys (M.progBounded lp)
                                        ]
                                    trimmed = if Set.null unused then modules else map (stripUnusedStdModule unused unusedFns) modules
                                 in flatResultMap (cachedOne pkg) ordered `bindResult` \cached -> Ok (cached, trimmed)
    closeStd pkg = goClose Set.empty
      where
        goClose seen pending
            | Set.null pending = seen
            | otherwise =
                let next = Set.difference pending seen
                    deps = Set.fromList [d | n <- Set.toList next, d <- Map.findWithDefault [] n (libImports pkg)]
                 in goClose (Set.union seen next) (Set.difference deps (Set.union seen next))
    cachedOne pkg name = case (Map.lookup name (libInterfaces pkg), Map.lookup name (libLowered pkg)) of
        (Just iface, Just lowered) ->
            let trimmedLowered =
                    if name == "core"
                        then mapResult (\l -> l{M.lowProgram = stripCoreStorageHelpers (M.lowProgram l), M.lowDeclared = Set.difference (M.lowDeclared l) coreStorageHelpers}) lowered
                        else lowered
             in Ok (CompiledModule (libModuleId name) iface trimmedLowered (Map.findWithDefault Nothing name (libOwnership pkg)))
        _ -> Error ("internal: missing cached std module " ++ name)

referencedStdModules :: Set.Set String -> Map.Map String String -> [CompiledModule] -> Set.Set String
referencedStdModules candidates fnOwners modules = foldl step Set.empty modules
  where
    done acc = Set.size acc == Set.size candidates
    step acc _ | done acc = acc
    step acc modu = case compiledLowered modu of
        Error _ -> acc
        Ok lowered ->
            let p = lowProgram lowered
                stubs = lowStubs lowered
                fns = M.progMain p : [fn | (name, fn) <- Map.toList (M.progFunctions p), Set.notMember name stubs]
                acc1 = foldl scanTypeDecl acc [v | (k, v) <- Map.toList (M.progTypes p), not ("std$" `isPrefixOf` k), not ("Tuple" `isPrefixOf` k)]
                acc2a = foldl (\a (_, fs) -> foldl (\a' (_, t) -> scanType a' t) a fs) acc1 [v | (k, v) <- Map.toList (M.progGenerics p), not ("std$" `isPrefixOf` k)]
                acc2 = foldl (\a (_, vs) -> foldl (\a' (_, fs) -> foldl (\a'' (_, t) -> scanType a'' t) a' fs) a vs) acc2a [v | (k, v) <- Map.toList (M.progGenericEnums p), not ("std$" `isPrefixOf` k)]
                acc3 = foldl (\a (k, (fnName, args)) -> foldl scanArg (scanName (scanName a k) fnName) args) acc2 (Map.toList (M.progInstances p))
                acc4 = foldl scanBounded acc3 (Map.elems (M.progBounded p))
                acc5 = foldl (\a vs -> scanValStmts a vs) acc4 [vs | (k, vs) <- Map.toList (M.progInvariants p), not ("std$" `isPrefixOf` k)]
             in foldl scanFn acc5 fns
    scanTypeDecl acc _ | done acc = acc
    scanTypeDecl acc (M.StructDecl fs) = foldl (\a (_, t) -> scanType a t) acc fs
    scanTypeDecl acc (M.EnumDecl vs) = foldl (\a (n, fs) -> foldl (\a' (_, t) -> scanType a' t) (scanName a n) fs) acc vs
    scanBounded acc _ | done acc = acc
    scanBounded acc b = foldl (\a (t, _) -> scanType a t) acc (M.boundedFacts b)
    scanFn acc _ | done acc = acc
    scanFn acc fn =
        let sp = M.fnSpec fn
            acc1 = maybe acc (scanType acc) (M.fnReturns fn)
            acc2 = foldl (\a d -> scanType a (M.localType d)) acc1 (Map.elems (M.fnLocals fn))
            acc3 = scanValStmts (scanValStmts acc2 (M.specRequires sp)) (M.specEnsures sp)
            acc4 = foldl (\a lp -> scanValStmts a (M.loopInvariant lp)) acc3 (Map.elems (M.specLoops sp))
         in foldl scanBlock acc4 (Map.elems (M.fnBlocks fn))
    scanBlock acc _ | done acc = acc
    scanBlock acc (M.BasicBlock stmts term) =
        let acc1 = foldl scanStmt acc stmts
         in if done acc1 then acc1 else scanTerm acc1 term
    scanStmt acc _ | done acc = acc
    scanStmt acc (M.Assign _ rv) = scanRvalue acc rv
    scanStmt acc (M.Peek _ rv) = scanRvalue acc rv
    scanStmt acc (M.AssignRef _ steps rv) = foldl scanStep (scanRvalue acc rv) steps
    scanStmt acc (M.Drop _) = acc
    scanStmt acc (M.Ghost _ (M.GhostFunction{})) = acc
    scanStmt acc (M.Ghost _ (M.GhostPosition{})) = acc
    scanStmt acc (M.Ghost _ (M.GhostDissolve{})) = acc
    scanStmt acc (M.Ghost _ (M.GhostValidation vs)) = scanValStmts acc [vs]
    scanStmt acc (M.Ghost _ (M.GhostAxiom _ _ ps cs)) = scanValStmts (scanValStmts acc ps) cs
    scanStmt acc (M.Ghost _ (M.GhostProof _ _ ps cs bs)) = scanValStmts (scanValStmts (scanValStmts acc ps) cs) bs
    scanTerm acc (M.SwitchBool o _ _) = scanOp acc o
    scanTerm acc (M.Call f args _ _) = foldl scanOp (scanOp acc f) args
    scanTerm acc _ = acc
    scanRvalue acc rv = case rv of
        M.Use o -> scanOp acc o
        M.BinaryOp _ a b -> scanOp (scanOp acc a) b
        M.ListOp _ os -> foldl scanOp acc os
        M.MakeList os -> foldl scanOp acc os
        M.MakeBox o -> scanOp acc o
        M.PackClosure o n -> scanName (scanOp acc o) n
        M.Unbox o -> scanOp acc o
        M.Unsize o -> scanOp acc o
        M.MakeData n fs -> foldl (\a (_, o) -> scanOp a o) (scanName acc n) fs
        M.ReadField o n _ -> scanName (scanOp acc o) n
        M.IsVariant o n -> scanName (scanOp acc o) n
        M.AsVariant o n -> scanName (scanOp acc o) n
        M.CopyOf o -> scanOp acc o
        M.TakeField _ n _ -> scanName acc n
        M.Borrow _ steps _ -> foldl scanStep acc steps
        M.Deref o -> scanOp acc o
    scanStep acc (M.RefField n _) = scanName acc n
    scanStep acc (M.RefIndex o) = scanOp acc o
    scanOp acc (M.Const c) = scanConst acc c
    scanOp acc _ = acc
    scanConst acc c = case c of
        M.CFn n -> scanName acc n
        M.CData n fs -> foldl (\a (_, v) -> scanConst a v) (scanName acc n) fs
        M.CList cs -> foldl scanConst acc cs
        M.CArray cs -> foldl scanConst acc cs
        _ -> acc
    scanArg acc (ArgType t) = scanType acc t
    scanArg acc _ = acc
    scanType acc _ | done acc = acc
    scanType acc ty = case ty of
        TNamed n args -> foldl scanArg (scanName acc n) args
        TVariant n -> scanName acc n
        TArrayOf t _ -> scanType acc t
        TRef t -> scanType acc t
        TMutRef t -> scanType acc t
        TAddr t -> scanType acc t
        TBlock t -> scanType acc t
        TUninit t -> scanType acc t
        TFn ps r -> foldl scanType (scanType acc r) ps
        TFnContract ps r _ -> foldl scanType (scanType acc r) ps
        TBoxedClosure _ s -> scanType acc s
        TForall _ _ t -> scanType acc t
        _ -> acc
    scanValStmts acc [] = acc
    scanValStmts acc _ | done acc = acc
    scanValStmts acc vs = scanProofText acc (show vs)
    scanProofText acc [] = acc
    scanProofText acc _ | done acc = acc
    scanProofText acc ('s' : 't' : 'd' : '$' : rest) =
        let (modName, after) = break (== '$') rest
            acc' = if not (null after) && Set.member modName candidates then Set.insert modName acc else acc
         in acc' `seq` scanProofText acc' rest
    scanProofText acc ('"' : '<' : rest) =
        let (q, after) = break (== '"') rest
            acc' = case Map.lookup ('<' : q) fnOwners of
                Just modName | Set.member modName candidates -> Set.insert modName acc
                _ -> acc
         in acc' `seq` scanProofText acc' (drop 1 after)
    scanProofText acc (_ : rest) = scanProofText acc rest
    scanName acc [] = acc
    scanName acc _ | done acc = acc
    scanName acc text =
        let acc0 = case Map.lookup text fnOwners of
                Just modName | Set.member modName candidates -> Set.insert modName acc
                _ -> acc
         in acc0 `seq` scanPrefix acc0 text
    scanPrefix acc [] = acc
    scanPrefix acc _ | done acc = acc
    scanPrefix acc ('s' : 't' : 'd' : '$' : rest) =
        let (modName, after) = break (== '$') rest
            acc' = if not (null after) && Set.member modName candidates then Set.insert modName acc else acc
         in acc' `seq` scanPrefix acc' rest
    scanPrefix acc (_ : rest) = scanPrefix acc rest

stripUnusedStdModule :: Set.Set String -> [String] -> CompiledModule -> CompiledModule
stripUnusedStdModule unused unusedFns modu = modu
    { compiledLowered = mapResult (\l -> l{lowProgram = stripProgram (lowStubs l) (lowProgram l), lowStubs = Set.filter (not . hasUnused) (lowStubs l)}) (compiledLowered modu)
    , compiledOwnership = fmap stripTransport (compiledOwnership modu)
    }
  where
    unusedFnSet = Set.fromList unusedFns
    hasUnused text = Set.member text unusedFnSet || go text
      where
        go [] = False
        go ('s' : 't' : 'd' : '$' : rest) =
            let (modName, after) = break (== '$') rest
             in (not (null after) && Set.member modName unused) || go rest
        go (_ : rest) = go rest
    hasUnusedType ty = case ty of
        TNamed n args -> hasUnused n || any hasUnusedArg args
        TVariant n -> hasUnused n
        TArrayOf t _ -> hasUnusedType t
        TRef t -> hasUnusedType t
        TMutRef t -> hasUnusedType t
        TAddr t -> hasUnusedType t
        TBlock t -> hasUnusedType t
        TUninit t -> hasUnusedType t
        TFn ps r -> hasUnusedType r || any hasUnusedType ps
        TFnContract ps r _ -> hasUnusedType r || any hasUnusedType ps
        TBoxedClosure _ s -> hasUnusedType s
        TForall _ _ t -> hasUnusedType t
        _ -> False
    hasUnusedArg (ArgType t) = hasUnusedType t
    hasUnusedArg _ = False
    hasUnusedDecl (M.StructDecl fs) = any (hasUnusedType . snd) fs
    hasUnusedDecl (M.EnumDecl vs) = any (\(n, fs) -> hasUnused n || any (hasUnusedType . snd) fs) vs
    stripEnv env
        | Map.null env || null unusedFns = env
        | otherwise = foldl' (flip Map.delete) env unusedFns
    keepKey k _ = not (hasUnused k)
    stripTransport t = t{transportOwnership = Map.filterWithKey keepKey (transportOwnership t)}
    stripProgram stubs p = p
        { M.progTypes = Map.filterWithKey (\k v -> not (hasUnused k) && not ("Tuple" `isPrefixOf` k && hasUnusedDecl v)) (M.progTypes p)
        , M.progGenerics = Map.filterWithKey keepKey (M.progGenerics p)
        , M.progGenericEnums = Map.filterWithKey keepKey (M.progGenericEnums p)
        , M.progInvariants = Map.filterWithKey keepKey (M.progInvariants p)
        , M.progProtocols = Map.filter (not . hasUnused) (M.progProtocols p)
        , M.progOwnership = fmap (Map.filterWithKey keepKey) (M.progOwnership p)
        , M.progMain = stripFn (M.progMain p)
        , M.progFunctions = Map.map stripFn (Map.filterWithKey (\k _ -> not (Set.member k stubs && hasUnused k)) (M.progFunctions p))
        }
    stripFn fn = fn
        { M.fnBlocks = Map.map stripBlock (M.fnBlocks fn)
        , M.fnSpec = (M.fnSpec fn)
            { M.specEnv = stripEnv (M.specEnv (M.fnSpec fn))
            , M.specLoops = Map.map stripLoop (M.specLoops (M.fnSpec fn))
            }
        }
    stripLoop lp = lp{M.loopEnv = stripEnv (M.loopEnv lp)}
    stripBlock (M.BasicBlock stmts term) = M.BasicBlock [stripStmt s | s <- stmts, keepStmt s] term
    stripStmt (M.Ghost env g) = M.Ghost (stripEnv env) g
    stripStmt s = s
    keepStmt (M.Ghost _ (M.GhostFunction name _ _)) = not (hasUnused name)
    keepStmt _ = True

normalizeParseError :: String -> String
normalizeParseError ('p' : 'a' : 'r' : 's' : 'e' : ' ' : 'e' : 'r' : 'r' : 'o' : 'r' : rest) = "Parse error" ++ rest
normalizeParseError text = text

-- The structs and enums a module declares that its checked ownership facts give no row for
uncoveredTypes :: Maybe OwnershipTransport -> Lowered -> [String]
uncoveredTypes facts lowered = case facts of
    Nothing -> []
    Just transport -> [name | name <- Set.toList (lowDeclared lowered), Map.member name (M.progTypes (lowProgram lowered)) || Map.member name (M.progGenerics (lowProgram lowered)) || Map.member name (M.progGenericEnums (lowProgram lowered)), not (Map.member name (transportOwnership transport))]

packageFailure :: Mod.ModuleId -> Response -> String
packageFailure moduId response = case response of
    Refused err -> inModule err
    NotModelled what -> inModule ("the elaborator does not handle this module yet: " ++ what)
    RefusedInterface err -> err
    Unresolved err -> err
    Accepted{} -> inModule "the elaborator gave no interface"
  where
    inModule err
        | moduId == Mod.ModuleId "" Nothing = err
        | otherwise = "in module " ++ Mod.renderModuleId moduId ++ ": " ++ err

-- The modules of a package lowered and linked into one program, not yet
-- validated (Pipeline.compileModulesValidated validates it; the host's own
-- programs are built from this, see MirHousekeeping.toolProgram)
compileModulesLinked :: Mod.Snapshot -> Result M.Program String
compileModulesLinked snapshot = compileModules snapshot `bindResult` lowerCompiledPackage

-- Callers must validate the linked program before erasure or execution.
lowerCompiledPackage :: CompiledPackage -> Result M.Program String
lowerCompiledPackage compiled = packageLinkInputs compiled `bindResult` \units ->
    let (cached, own) = splitAt (compiledCachedCount compiled) units
     in linkWithLibraries cached own

packageLinkInputs :: CompiledPackage -> Result [(Mod.ModuleId, M.Program)] String
packageLinkInputs compiled = case compiledModules compiled of
    [] -> Ok []
    [one] -> mapResult (: []) (lowerOne one)
    modules -> unsafePerformIO $ do
        procs <- availableProcessors
        results <- runConcurrently (max 1 procs) (map evalOne modules)
        pure (sequenceResults results)
  where
    evalOne modu = do
        let res = lowerOne modu
        _ <- evaluate (case res of Ok (_, p) -> Map.size (M.progFunctions p); Error e -> length e)
        pure res
    sequenceResults [] = Ok []
    sequenceResults (Error e : _) = Error e
    sequenceResults (Ok x : rest) = mapResult (x :) (sequenceResults rest)
    lowerOne modu = mapResult (\p -> (compiledModuleId modu, withCaptureStorage p)) (stage "Lowering failed: " (compiledLowered modu `bindResult` finishLowered))
    withCaptureStorage p =
        let st = M.progStorage p
            names = Set.fromList (filter (not . null) [storageList st, storageBox st])
            captured = Map.restrictKeys (M.progGenerics p) names
         in if Map.null captured then p else p{M.progCaptureStorage = Map.union (M.progCaptureStorage p) captured}

-- (a module's assumes are in the unit it was lowered to: one that did not lower has no list of them to give)
assumptionsOfPackage :: CompiledPackage -> Result [String] String
assumptionsOfPackage compiled = mapResult concat (flatResultMap perModule (compiledModules compiled))
  where
    perModule modu =
        let prefix = "in module " ++ Mod.renderModuleId (compiledModuleId modu) ++ ": "
            iface = compiledInterface modu
            axioms = [prefix ++ "axiom " ++ localName name ++ "(" ++ commas args ++ ")" | AxiomDef name args _ _ <- ifAxioms iface]
            externs = [prefix ++ "extern fn " ++ localName name | name <- foldr (:) [] (ifExterns iface)]
         in case compiledLowered modu of
                Error err -> Error (prefix ++ err)
                Ok lowered -> Ok (axioms ++ externs ++ [prefix ++ either (("assume " ++) . renderVarProof) renderExpression trusted | trusted <- lowAssumes lowered])
    localName name = reverse (takeWhile (/= '$') (reverse name))
    commas = foldr (\a b -> if null b then a else a ++ ", " ++ b) ""

stage :: String -> Result a String -> Result a String
stage _ (Ok a) = Ok a
stage prefix (Error e) = Error (prefix ++ e)
