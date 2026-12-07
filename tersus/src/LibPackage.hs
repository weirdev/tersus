{-# LANGUAGE MagicHash #-}
module LibPackage
    ( LibPackage (..)
    , libPackage
    , libPackageWith
    , compileLibPackageWith
    , libModuleNames
    , libModuleId
    , libUnit
    , coreListStorageHelpers
    , coreBoxStorageHelpers
    , coreStorageHelpers
    , stripCoreStorageHelpers
    , libCatalog
    , libraryBoundedNames
    ) where

import Control.Concurrent.MVar (MVar, modifyMVar, newMVar, tryReadMVar)
import Control.Exception (evaluate)
import Data.List (nub)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import GHC.Exts (isTrue#, reallyUnsafePtrEquality#)
import System.IO.Unsafe (unsafePerformIO)

import ElaborateRequest (Library (..), LoadKind (..), LoadRequest (..), LoadResponse (..), Response (..), acceptedOwnership)
import ElaboratorTool (Loader, bootstrapLoader)
import Interface (ModuleInterface (..))
import qualified Mir as M
import Lowering (lowerAccepted)
import MirMoves (finishLowered)
import Modules (Snapshot (..), loadRequest)
import PackageData (ModuleId (..), defaultLoadOptions, renderModuleId, resolverFromFiles, resolverOptions, noPrelude)
import PreludeSource (libModuleOf, libModules, nativeHelperName, stdName)
import Types (OwnershipTransport)
import Utils (Result (..), bindResult)

-- Installed std package compilation cache: every std module (including ordinary List/Box storage
-- functions in std::core::storage) compiles once through the ordinary LoadPackage path with noPrelude = true.

libModuleNames :: [String]
libModuleNames = nub [libModuleOf name | (name, _, _) <- libModules]

libModuleId :: String -> ModuleId
libModuleId name = ModuleId "std" (Just name)

data LibPackage = LibPackage
    { libInterfaces :: Map.Map String ModuleInterface
    , libLowered :: Map.Map String (Result M.Lowered String)
    , libOwnership :: Map.Map String (Maybe OwnershipTransport)
    , libPrograms :: Map.Map String M.Program
    , libOrder :: [String]
    , libImports :: Map.Map String [String]
    }
    deriving (Show)

driverSnapshot :: [String] -> Snapshot
driverSnapshot modules =
    Snapshot
        ((resolverFromFiles
            [ ("driver/package.tersus", "noPrelude = true;")
            , ("driver/main.tersus", unlines (["import std::" ++ m ++ ";" | m <- modules] ++ ["return 0;"]))
            ]){resolverOptions = defaultLoadOptions{noPrelude = True}})
        "driver/main.tersus"
        False

compileLibPackageWith :: Loader -> Result LibPackage String
compileLibPackageWith loader = case loader (loadRequest LoadPackage (driverSnapshot libModuleNames)) of
    NotLoaded e -> Error e
    LoadedModules answers -> collectStd answers (LibPackage Map.empty Map.empty Map.empty Map.empty [] Map.empty)
    _ -> Error "internal: the loader did not answer with the installed std package"
  where
    collectStd [] pkg = Ok pkg{libOrder = reverse (libOrder pkg)}
    collectStd ((ModuleId "driver" Nothing, _, Accepted{}) : rest) pkg = collectStd rest pkg
    collectStd ((moduId@(ModuleId "std" (Just name)), deps, response) : rest) pkg =
        let inModule err = "in std module " ++ renderModuleId moduId ++ ": " ++ err
            stdDeps = [m | ModuleId "std" (Just m) <- deps]
         in case response of
                Accepted (Just iface) _ _ ->
                    let lowered = lowerAccepted response
                        facts = acceptedOwnership response
                     in case lowered `bindResult` finishLowered of
                            Error err -> Error (inModule err)
                            Ok program -> collectStd rest pkg
                                { libInterfaces = Map.insert name iface (libInterfaces pkg)
                                , libLowered = Map.insert name lowered (libLowered pkg)
                                , libOwnership = Map.insert name facts (libOwnership pkg)
                                , libPrograms = Map.insert name program (libPrograms pkg)
                                , libOrder = name : libOrder pkg
                                , libImports = Map.insert name stdDeps (libImports pkg)
                                }
                Accepted Nothing _ _ -> Error (inModule "the elaborator gave no interface")
                Refused err -> Error (inModule err)
                RefusedInterface err -> Error err
                Unresolved err -> Error err
                NotModelled what -> Error (inModule ("the elaborator does not handle this module yet: " ++ what))
    collectStd ((moduId, _, response) : _) _ = Error ("in module " ++ renderModuleId moduId ++ ": " ++ show response)

{-# NOINLINE libraryCache #-}
libraryCache :: MVar (Maybe LibPackage)
libraryCache = unsafePerformIO (newMVar Nothing)

{-# NOINLINE libPackage #-}
libPackage :: Result LibPackage String
libPackage = libPackageWith bootstrapLoader

{-# NOINLINE libPackageWith #-}
libPackageWith :: Loader -> Result LibPackage String
libPackageWith loader = unsafePerformIO $ modifyMVar libraryCache $ \cached -> case cached of
    Just libraries -> pure (cached, Ok libraries)
    Nothing -> case compileLibPackageWith loader of
        Error e -> pure (Nothing, Error e)
        Ok libraries -> do
            _ <- evaluate (Map.size (libInterfaces libraries))
            pure (Just libraries, Ok libraries)

{-# NOINLINE libraryBoundedNames #-}
libraryBoundedNames :: Int -> Set.Set String
libraryBoundedNames for = for `seq` unsafePerformIO (do
    state <- tryReadMVar libraryCache
    pure $ case state of
        Nothing -> Set.empty
        Just Nothing -> names libPackage
        Just (Just libraries) -> names (Ok libraries))
  where
    names (Ok pkg) = Set.fromList [name | library <- libOrder pkg, name <- Map.keys (M.progBounded (libPrograms pkg Map.! library))]
    names (Error _) = Set.empty

libCatalog :: LibPackage -> [Library]
libCatalog pkg =
    [ Library name (Map.findWithDefault [] name (libImports pkg)) visible
    | name <- libOrder pkg
    , Just iface <- [Map.lookup name (libInterfaces pkg)]
    , let visible = if name == "core"
              then iface { ifFunctions = Map.withoutKeys (ifFunctions iface) coreStorageHelpers
                         , ifTemplates = Map.withoutKeys (ifTemplates iface) coreStorageHelpers
                         }
              else iface
    ]

coreListStorageHelpers :: Set.Set String
coreListStorageHelpers = Set.fromList (map nativeHelperName
    [ "listNew", "listLen", "listGet", "listFirst", "listLast", "listPop", "listSet", "listPush", "listPushGrow", "listFilled"
    , "listWithCapacity", "listPushReserved", "listReserve", "listTruncate", "listClear", "listPopValue", "listReplace"
    , "listSwap", "listSwapOrdered", "listSwapRemove", "listCopyRange", "listExtend", "listSliceCopy", "listMaterialize"
    ])

coreBoxStorageHelpers :: Set.Set String
coreBoxStorageHelpers = Set.fromList (map nativeHelperName ["boxNew", "boxUnbox"])

coreStorageHelpers :: Set.Set String
coreStorageHelpers = coreListStorageHelpers <> coreBoxStorageHelpers

stripCoreStorageHelpers :: M.Program -> M.Program
stripCoreStorageHelpers program =
    let instances = M.progInstances program
        hiddenInstances = Map.keysSet (Map.filter (\(callee, _) -> Set.member callee coreStorageHelpers) instances)
        hidden = coreStorageHelpers <> hiddenInstances
        mainFn = M.progMain program
        keepStmt stmt = case stmt of
            M.Ghost _ (M.GhostFunction name _ _) -> Set.notMember name hidden
            _ -> True
        cleanMain = mainFn{M.fnBlocks = Map.map (\b -> b{M.blockStatements = filter keepStmt (M.blockStatements b)}) (M.fnBlocks mainFn)}
     in program
            { M.progFunctions = Map.withoutKeys (M.progFunctions program) hidden
            , M.progBounded = Map.withoutKeys (M.progBounded program) hidden
            , M.progInstances = Map.withoutKeys instances hidden
            , M.progMain = cleanMain
            }

{-# NOINLINE coreUnitCache #-}
coreUnitCache :: MVar (Maybe (M.Program, M.Program))
coreUnitCache = unsafePerformIO (newMVar Nothing)

cachedCoreExport :: M.Program -> M.Program
cachedCoreExport program = unsafePerformIO $ modifyMVar coreUnitCache $ \cached -> case cached of
    Just (raw, exported) | isTrue# (reallyUnsafePtrEquality# raw program) || raw == program -> pure (cached, exported)
    _ ->
        let cleaned = stripCoreStorageHelpers program
            exported =
                cleaned
                    { M.progCaptureStorage = Map.restrictKeys (M.progGenerics cleaned) (Set.fromList [stdName "core/types" "List", stdName "core/types" "Box"])
                    }
         in pure (Just (program, exported), exported)

libUnit :: LibPackage -> String -> Result (ModuleId, M.Program) String
libUnit pkg name = case Map.lookup name (libPrograms pkg) of
    Just program
        | name == "core" -> Ok (libModuleId name, cachedCoreExport program)
        | otherwise -> Ok (libModuleId name, program)
    Nothing -> Error ("internal: no compiled unit for std module " ++ name)
