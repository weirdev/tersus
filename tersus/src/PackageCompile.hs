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

import Data.List (isPrefixOf)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import qualified Mir as M
import ElaborateRequest (LoadKind (..), LoadRequest (..), LoadResponse (..), Response (..), acceptedOwnership)
import ElaboratorTool (Loader, sourceLoader)
import Interface (ModuleInterface (..))
import LibPackage (LibPackage (..), libCatalog, libModuleId, libPackage)
import Link (linkWithLibraries)
import Lowering (lowerAccepted)
import Mir (Lowered (..))
import MirMoves (finishLowered)
import qualified Modules as Mod
import Pretty (renderExpression, renderVarProof)
import Syntax (Statement (..))
import Types (OwnershipTransport (..), Storage (..))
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
            referenced = referencedStdModules importedStd modules
            seed = Set.intersection importedStd (Set.union referenced (Set.singleton "core"))
         in if Set.null seed
                then Ok ([], modules)
                else libraries `bindResult` \pkg ->
                    let needed = closeStd pkg seed
                        unused = Set.difference importedStd needed
                        ordered = [name | name <- libOrder pkg, Set.member name needed, Set.notMember (libModuleId name) present]
                        trimmed = if Set.null unused then modules else map (stripUnusedStdModule unused) modules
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
        (Just iface, Just lowered) -> Ok (CompiledModule (libModuleId name) iface lowered (Map.findWithDefault Nothing name (libOwnership pkg)))
        _ -> Error ("internal: missing cached std module " ++ name)

referencedStdModules :: Set.Set String -> [CompiledModule] -> Set.Set String
referencedStdModules candidates modules = foldl step Set.empty modules
  where
    step acc _ | Set.size acc == Set.size candidates = acc
    step acc modu = case compiledLowered modu of
        Error _ -> acc
        Ok lowered ->
            let p = lowProgram lowered
                stubs = lowStubs lowered
                fns = M.progMain p : [fn | (name, fn) <- Map.toList (M.progFunctions p), Set.notMember name stubs]
                userTypes = [(k, v) | (k, v) <- Map.toList (M.progTypes p), not ("std$" `isPrefixOf` k), not ("Tuple" `isPrefixOf` k)]
                userGenerics = [(k, v) | (k, v) <- Map.toList (M.progGenerics p), not ("std$" `isPrefixOf` k)]
                userInvs = [(k, v) | (k, v) <- Map.toList (M.progInvariants p), not ("std$" `isPrefixOf` k)]
                acc1 = scan acc (show (userTypes, userGenerics, userInvs, M.progInstances p, M.progBounded p))
             in foldl scanFn acc1 fns
    scanFn acc _ | Set.size acc == Set.size candidates = acc
    scanFn acc fn =
        let sp = M.fnSpec fn
            loops = [(M.loopInvariant lp, M.loopTermination lp) | lp <- Map.elems (M.specLoops sp)]
            acc1 = scan acc (show (M.fnParams fn, M.fnReturns fn, M.fnLocals fn, M.specRequires sp, M.specEnsures sp, loops))
         in foldl scanBlock acc1 (Map.elems (M.fnBlocks fn))
    scanBlock acc _ | Set.size acc == Set.size candidates = acc
    scanBlock acc (M.BasicBlock stmts term) =
        let acc1 = foldl (\a s -> if Set.size a == Set.size candidates then a else scanStmt a s) acc stmts
         in if Set.size acc1 == Set.size candidates then acc1 else scan acc1 (show term)
    scanStmt acc (M.Ghost _ (M.GhostFunction{})) = acc
    scanStmt acc (M.Ghost _ g) = scan acc (show g)
    scanStmt acc s = scan acc (show s)
    scan acc [] = acc
    scan acc _ | Set.size acc == Set.size candidates = acc
    scan acc ('s' : 't' : 'd' : '$' : rest) =
        let (modName, after) = break (== '$') rest
            acc' = if not (null after) && Set.member modName candidates then Set.insert modName acc else acc
         in scan acc' rest
    scan acc (_ : rest) = scan acc rest

stripUnusedStdModule :: Set.Set String -> CompiledModule -> CompiledModule
stripUnusedStdModule unused modu = modu
    { compiledLowered = mapResult (\l -> l{lowProgram = stripProgram (lowStubs l) (lowProgram l), lowStubs = Set.filter (not . hasUnused) (lowStubs l)}) (compiledLowered modu)
    , compiledOwnership = fmap stripTransport (compiledOwnership modu)
    }
  where
    hasUnused text = go text
      where
        go [] = False
        go ('s' : 't' : 'd' : '$' : rest) =
            let (modName, after) = break (== '$') rest
             in (not (null after) && Set.member modName unused) || go rest
        go (_ : rest) = go rest
    keepKey k _ = not (hasUnused k)
    stripTransport t = t{transportOwnership = Map.filterWithKey keepKey (transportOwnership t)}
    stripProgram stubs p = p
        { M.progTypes = Map.filterWithKey (\k v -> not (hasUnused k) && not ("Tuple" `isPrefixOf` k && hasUnused (show v))) (M.progTypes p)
        , M.progGenerics = Map.filterWithKey keepKey (M.progGenerics p)
        , M.progInvariants = Map.filterWithKey keepKey (M.progInvariants p)
        , M.progProtocols = Map.filter (not . hasUnused) (M.progProtocols p)
        , M.progOwnership = fmap (Map.filterWithKey keepKey) (M.progOwnership p)
        , M.progMain = stripFn (M.progMain p)
        , M.progFunctions = Map.map stripFn (Map.filterWithKey (\k _ -> not (Set.member k stubs && hasUnused k)) (M.progFunctions p))
        }
    stripFn fn = fn
        { M.fnBlocks = Map.map stripBlock (M.fnBlocks fn)
        , M.fnSpec = (M.fnSpec fn)
            { M.specEnv = Map.filterWithKey (\_ op -> not (hasUnused (show op))) (M.specEnv (M.fnSpec fn))
            , M.specLoops = Map.map stripLoop (M.specLoops (M.fnSpec fn))
            }
        }
    stripLoop lp = lp{M.loopEnv = Map.filter (\op -> not (hasUnused (show op))) (M.loopEnv lp)}
    stripBlock (M.BasicBlock stmts term) = M.BasicBlock [stripStmt s | s <- stmts, keepStmt s] term
    stripStmt (M.Ghost env g) = M.Ghost (Map.filter (\op -> not (hasUnused (show op))) env) g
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
    Just transport -> [name | name <- Set.toList (lowDeclared lowered), Map.member name (M.progTypes (lowProgram lowered)) || Map.member name (M.progGenerics (lowProgram lowered)), not (Map.member name (transportOwnership transport))]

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
packageLinkInputs compiled = flatResultMap lowerOne (compiledModules compiled)
  where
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
