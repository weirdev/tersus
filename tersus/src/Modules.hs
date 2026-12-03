module Modules
    ( module PackageData
    , Discovery (..)
    , discoverEntry
    , findPackageRoot
    , loadFromEntry
    , loadFromEntryWith
    , loadFromFilesystem
    , loadFromFilesystemWith
    , loadFromFilesystemWithOptions
    , loadFromSourceWith
    , snapshotFromFilesystem
    , snapshotFromFilesystemWith
    , captureFilesystemInput
    , captureSnapshot
    , captureSnapshotWithParser
    , entryModuleOf
    , findPackageRootIO
    , installedStdMount
    , installedStdFiles
    , withInstalledStd
    , usesInstalledStd
    , sourceSnapshot
    , loadRequest
    , graphResult
    ) where

import Control.Monad (filterM, forM_, when)
import Control.Exception (IOException, try)
import Data.IORef (modifyIORef', newIORef, readIORef)
import Data.List (intercalate, isPrefixOf, isSuffixOf, nub, sort)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)
import qualified Data.Set as Set
import System.Directory (canonicalizePath, doesDirectoryExist, doesFileExist, getCurrentDirectory, listDirectory)
import System.FilePath (isRelative, makeRelative, takeDirectory, (</>))

import ElaborateRequest (Graph (..), GraphFile (..), GraphModule (..), LoadKind (..), LoadRequest (..), LoadResponse (..))
import ElaboratorTool (Loader, bootstrapLoader)
import PackageData
import ParsedFile (Import (..), ParsedFile (..))
import qualified ParserSeed
import PreludeSource (libPackageFiles)

-- The host's side of loading: it captures the snapshot of what a load reads (the files and directories, as the loader
-- written in Tersus asks for them; lib/elaborate/load.tersus), and the loader answers with the module graph
-- (AST_DATA.md, "Loading").

joinPath :: FilePath -> String -> FilePath
joinPath dir name
    | null dir = name
    | dir == "/" = '/' : name
    | otherwise = dir ++ "/" ++ name

dirNameOf :: FilePath -> FilePath
dirNameOf path = case pathSegments (normalizePath path) of
    [] -> if take 1 path == "/" then "/" else ""
    segments -> case init segments of
        [] -> if take 1 path == "/" then "/" else ""
        parents -> (if take 1 path == "/" then "/" else "") ++ intercalate "/" parents

baseNameOf :: FilePath -> String
baseNameOf path = case pathSegments (normalizePath path) of
    [] -> ""
    segments -> last segments

-- | What walking up from an entry file found: the entry stands alone
-- (no @package.tersus@ in any ancestor), or it belongs to a package.
data Discovery
    = Standalone FilePath
    | InPackage FilePath String
    deriving (Eq, Show)

findPackageRoot :: Resolver -> FilePath -> Maybe FilePath
findPackageRoot resolver entry = go (dirNameOf (normalizePath entry))
  where
    go dir
        | resolverReadFile resolver (joinPath dir "package.tersus") /= Nothing = Just dir
        | parent == dir = Nothing
        | otherwise = go parent
      where
        parent = dirNameOf dir

discoverEntry :: Resolver -> FilePath -> Discovery
discoverEntry resolver entry = case findPackageRoot resolver (normalizePath entry) of
    Nothing -> Standalone (normalizePath entry)
    Just root -> InPackage root (baseNameOf root)

-- Package layout, as the resolver reports it (no file contents yet).

data FileEntry = FileEntry
    { feName :: String
    , feStem :: String
    , fePath :: FilePath
    }
    deriving (Eq, Show)

data Layout = Layout
    { layName :: String
    , layRootFiles :: [FileEntry]
    , layModules :: Map.Map String [FileEntry]
    }

tersusFiles :: FilePath -> [String] -> [FileEntry]
tersusFiles dir names =
    [ FileEntry name (takeWhile (/= '.') name) (joinPath dir name)
    | name <- sort names
    , ".tersus" `isSuffixOf` name
    ]
  where
    isSuffixOf suffix text = drop (length text - length suffix) text == suffix

buildLayout :: Resolver -> FilePath -> Either String Layout
buildLayout resolver root = case resolverListDir resolver root of
    Nothing -> Left ("package directory " ++ root ++ " not found")
    Just (subdirs, files) ->
        let moduleOf sub = case resolverListDir resolver (joinPath root sub) of
                Nothing -> Nothing
                Just (_, subFiles) ->
                    let entries = tersusFiles (joinPath root sub) subFiles
                     in if null entries then Nothing else Just (sub, entries)
         in Right
                Layout
                    { layName = baseNameOf root
                    , layRootFiles = [entry | entry <- tersusFiles root files, feName entry /= "package.tersus"]
                    , layModules = Map.fromList [entry | Just entry <- map moduleOf subdirs]
                    }

layoutModuleFiles :: Layout -> Maybe String -> [FileEntry]
layoutModuleFiles layout Nothing = layRootFiles layout
layoutModuleFiles layout (Just name) = fromMaybe [] (Map.lookup name (layModules layout))

layoutCollapsedFile :: Layout -> Maybe String -> Maybe FileEntry
layoutCollapsedFile layout moduleName =
    let entries = layoutModuleFiles layout moduleName
        dirLabel = fromMaybe (layName layout) moduleName
     in case entries of
            [entry] | feStem entry == dirLabel -> Just entry
            _ -> Nothing

-- (the root declarations the loader written in Tersus reads to disambiguate an import, rootProbe in load.tersus: the
-- snapshot has to hold every file it reads, or the load sees the file as absent)
rootProbeEntries :: Layout -> [String] -> [FileEntry]
rootProbeEntries layout path = case path of
    [name]
        | Map.member name (layModules layout) || any ((== name) . feStem) (layRootFiles layout) -> maybe [] pure (layoutCollapsedFile layout Nothing)
        | otherwise -> layRootFiles layout
    [name, _, _] | Map.member name (layModules layout) -> []
    name : _ -> filter ((== name) . feStem) (layRootFiles layout)
    [] -> layRootFiles layout

requestedRoots :: LoadOptions -> String -> [FilePath]
requestedRoots options pkg = nub (map normalizePath
    (maybe [] pure (Map.lookup pkg (packageRoots options))
        ++ [root | pkg == "std", Just root <- [installedStdRoot options]]))

eligibleRoots :: LoadOptions -> Maybe (String, FilePath) -> String -> (FilePath -> Bool) -> [FilePath]
eligibleRoots options context pkg marker = requestedRoots options pkg ++ case context of
    Nothing -> []
    Just (name, root) -> [root | pkg == name] ++ [sibling | marker sibling]
      where sibling = joinPath (dirNameOf root) pkg

loadFromEntry :: Resolver -> FilePath -> Either String LoadResult
loadFromEntry = loadFromEntryWith bootstrapLoader

loadFromEntryWith :: Loader -> Resolver -> FilePath -> Either String LoadResult
loadFromEntryWith loader resolver entry = graphResult (Snapshot resolver (normalizePath entry) False) loader

-- Snapshot reachable modules and the root declarations used to disambiguate
-- imports; directory metadata does not require unrelated source contents.

findPackageRootIO :: FilePath -> IO (Maybe FilePath)
findPackageRootIO entry = go (takeDirectory entry)
  where
    go dir = do
        present <- doesFileExist (dir </> "package.tersus")
        if present
            then return (Just dir)
            else do
                let parent = takeDirectory dir
                if parent == dir then return Nothing else go parent

loadFromFilesystem :: FilePath -> IO (Either String LoadResult)
loadFromFilesystem = loadFromFilesystemWith bootstrapLoader

loadFromFilesystemWith :: Loader -> FilePath -> IO (Either String LoadResult)
loadFromFilesystemWith loader = loadFromFilesystemWithOptions loader defaultLoadOptions

loadFromFilesystemWithOptions :: Loader -> LoadOptions -> FilePath -> IO (Either String LoadResult)
loadFromFilesystemWithOptions loader options entry = loadFilesystemInput loader options entry Nothing

loadFromSourceWith :: Loader -> LoadOptions -> String -> IO (Either String LoadResult)
loadFromSourceWith loader options source = loadFilesystemInput loader options "<stdin>.tersus" (Just source)

loadFilesystemInput :: Loader -> LoadOptions -> FilePath -> Maybe String -> IO (Either String LoadResult)
loadFilesystemInput loader options rawEntry source = do
    snapshot <- captureFilesystemInput options rawEntry source
    pure $ case snapshot of
        Left err -> Left err
        Right (resolver, entry, _) -> graphResult (Snapshot resolver entry (source /= Nothing)) loader

captureFilesystemInput :: LoadOptions -> FilePath -> Maybe String -> IO (Either String (Resolver, FilePath, String))
captureFilesystemInput = captureFilesystemInputWith ParserSeed.newImportPrefixParser

type ImportParser = String -> IO (Either String [Import])

captureFilesystemInputWith :: IO ImportParser -> LoadOptions -> FilePath -> Maybe String -> IO (Either String (Resolver, FilePath, String))
captureFilesystemInputWith newParser options rawEntry source = do
    snapshot <- try (do
        (resolved, entry) <- resolveFilesystemInputs options rawEntry
        (resolver, _, identity) <- filesystemSnapshot newParser resolved entry source
        pure (resolver, entry, identity)) :: IO (Either IOException (Resolver, FilePath, String))
    pure $ case snapshot of
        Left err -> Left ("source snapshot for " ++ rawEntry ++ ": " ++ show err)
        Right captured -> Right captured

resolveFilesystemInputs :: LoadOptions -> FilePath -> IO (LoadOptions, FilePath)
resolveFilesystemInputs options entry
    | Map.null (packageRoots options) && installedStdRoot options == Nothing = do
        physical <- canonicalizePath entry
        cwd <- getCurrentDirectory
        let path = if isRelative entry then makeRelative cwd physical else physical
        pure (options, normalizePath path)
    | otherwise = do
        roots <- mapM canonicalizePath (packageRoots options)
        std <- mapM canonicalizePath (installedStdRoot options)
        canonical <- canonicalizePath entry
        pure (options{packageRoots = roots, installedStdRoot = std}, normalizePath canonical)

snapshotFromFilesystem :: FilePath -> IO [(FilePath, String)]
snapshotFromFilesystem = snapshotFromFilesystemWith defaultLoadOptions

snapshotFromFilesystemWith :: LoadOptions -> FilePath -> IO [(FilePath, String)]
snapshotFromFilesystemWith options rawEntry = do
    (resolved, entry) <- resolveFilesystemInputs options rawEntry
    (_, files, _) <- filesystemSnapshot ParserSeed.newImportPrefixParser resolved entry Nothing
    pure files

filesystemSnapshot :: IO ImportParser -> LoadOptions -> FilePath -> Maybe String -> IO (Resolver, [(FilePath, String)], String)
filesystemSnapshot newParser options rawEntry source = do
    contents <- newIORef Map.empty
    directories <- newIORef Map.empty
    visited <- newIORef Set.empty
    roots <- newIORef Map.empty
    canonicalRoots <- newIORef Map.empty
    cwd <- getCurrentDirectory
    parser <- newParser
    let canonicalRoot root = do
            physical <- canonicalizePath root
            let path = normalizePath (if isRelative rawEntry then makeRelative cwd physical else physical)
            modifyIORef' canonicalRoots (Map.insert (normalizePath root) path)
            pure path
        entry = normalizePath rawEntry
        readSource path = do
            saved <- readIORef contents
            case Map.lookup path saved of
                Just text -> pure text
                Nothing -> do
                    text <- readFile path
                    length text `seq` modifyIORef' contents (Map.insert path text)
                    pure text
        readMarker root = do
            let marker = joinPath root "package.tersus"
            present <- doesFileExist marker
            when present (readSource marker >> pure ())
            pure present
        readDirectory dir = do
            saved <- readIORef directories
            case Map.lookup dir saved of
                Just names -> pure names
                Nothing -> do
                    exists <- doesDirectoryExist (if null dir then "." else dir)
                    names <- if not exists then pure ([], []) else do
                        allNames <- sort <$> listDirectory (if null dir then "." else dir)
                        subdirs <- filterM (doesDirectoryExist . joinPath dir) allNames
                        files <- filterM (doesFileExist . joinPath dir) allNames
                        pure (subdirs, files)
                    modifyIORef' directories (Map.insert dir names)
                    pure names
        rootDirectories root = do
            (subdirs, _) <- readDirectory root
            forM_ subdirs (\sub -> readDirectory (joinPath root sub) >> pure ())
        readRootProbes root pkg path = do
            saved <- readIORef contents
            dirs <- readIORef directories
            let resolver = (resolverFromFiles (Map.toAscList saved)){resolverDirs = dirs}
            case buildLayout resolver root of
                Left _ -> pure ()
                Right layout -> forM_ (rootProbeEntries layout{layName = pkg} path) (\file -> readSource (fePath file) >> pure ())
        walkModule root pkg name isEntryRoot = do
            seen <- readIORef visited
            let key = (root, name)
            when (Set.notMember key seen) $ do
                modifyIORef' visited (Set.insert key)
                rootDirectories root
                markerPresent <- readMarker root
                markerText <- if markerPresent then readSource (joinPath root "package.tersus") else pure ""
                let unitNoPrelude = markerDisablesPrelude markerText || (isEntryRoot && noPrelude options)
                let dir = maybe root (joinPath root) name
                (_, files) <- readDirectory dir
                forM_ [file | file <- tersusFiles dir files, feName file /= "package.tersus"] $ \file -> do
                    text <- readSource (fePath file)
                    walkImports root (Just pkg) unitNoPrelude text
        walkImportPath root pkg segments = do
            let targetPkg = head segments
                rest = tail segments
                requested = requestedRoots options targetPkg
                sibling = joinPath (dirNameOf root) targetPkg
            known <- Map.lookup targetPkg <$> readIORef roots
            siblingPresent <- if pkg == Nothing then pure False else readMarker sibling
            forM_ requested (\candidate -> readMarker candidate >> pure ())
            let context = fmap (\name -> (name, root)) pkg
            candidates <- fmap nub (mapM canonicalRoot (eligibleRoots options context targetPkg (\path -> path == sibling && siblingPresent)))
            present <- mapM readMarker candidates
            when (and present && length candidates == 1 && maybe True (== head candidates) known) $ do
                let target = head candidates
                modifyIORef' roots (Map.insert targetPkg target)
                rootDirectories target
                dirs <- readIORef directories
                let isModule m = case Map.lookup (joinPath target m) dirs of
                        Just (_, files) -> not (null (tersusFiles (joinPath target m) files))
                        Nothing -> False
                    name = case rest of
                        m : _ | isModule m -> Just m
                        _ -> Nothing
                readRootProbes target targetPkg rest
                walkModule target targetPkg name False
        walkImports root pkg unitNoPrelude text = do
            imports <- parser text
            case imports of
                Left err | ParserSeed.toolFailure err -> ioError (userError err)
                         | otherwise -> pure ()
                Right paths -> do
                    when (not unitNoPrelude) $ forM_ preludeImportPaths (walkImportPath root pkg)
                    forM_ paths (walkImportPath root pkg . importPath)
    case source of
        Just text -> do
            modifyIORef' contents (Map.insert entry text)
            walkImports (dirNameOf entry) Nothing (noPrelude options) text
        Nothing -> do
            root <- findPackageRootIO entry
            case root of
                Nothing -> do
                    exists <- doesFileExist entry
                    when exists $ do
                        text <- readSource entry
                        walkImports (dirNameOf entry) Nothing (noPrelude options) text
                Just packageRoot -> do
                    let normalized = normalizePath packageRoot
                        pkg = baseNameOf normalized
                        dir = dirNameOf entry
                        name = if dir == normalized then Nothing else Just (baseNameOf dir)
                    _ <- readMarker normalized
                    modifyIORef' roots (Map.insert pkg normalized)
                    walkModule normalized pkg name True
    files <- Map.toAscList <$> readIORef contents
    dirs <- readIORef directories
    canonical <- readIORef canonicalRoots
    selectedRoots <- readIORef roots
    let resolver = (resolverFromFiles files){resolverOptions = options, resolverDirs = dirs, resolverCanonical = canonical}
        identity = show (options, entry, if isRelative entry then Just cwd else Nothing,
            files, Map.toAscList dirs, Map.toAscList selectedRoots, Map.toAscList canonical)
    pure (resolver, files, identity)

preludeImportPaths :: [[String]]
preludeImportPaths = [["std", m] | m <- ["core", "word", "eq", "prelude", "string", "map", "set", "thread"]]

markerDisablesPrelude :: String -> Bool
markerDisablesPrelude text = hasSetting (tokens (stripComments text))
  where
    stripComments [] = []
    stripComments ('/' : '/' : rest) = stripComments (dropWhile (/= '\n') rest)
    stripComments ('/' : '*' : rest) = stripComments (dropBlock rest)
    stripComments (c : rest) = c : stripComments rest
    dropBlock [] = []
    dropBlock ('*' : '/' : rest) = rest
    dropBlock (_ : rest) = dropBlock rest
    tokens [] = []
    tokens (c : rest)
        | c `elem` (" \t\r\n" :: String) = tokens rest
        | c `elem` ("=;" :: String) = [c] : tokens rest
        | otherwise = let (word, more) = span (\ch -> ch `notElem` (" \t\r\n=;" :: String)) (c : rest) in word : tokens more
    hasSetting ("noPrelude" : "=" : "true" : ";" : _) = True
    hasSetting (_ : rest) = hasSetting rest
    hasSetting [] = False

-- ---------------------------------------------------------------------------
-- Installed std package and the load the loader written in Tersus answers

installedStdMount :: FilePath
installedStdMount = "<std>"

installedStdFiles :: [(FilePath, String)]
installedStdFiles = [(installedStdMount ++ "/" ++ drop 4 path, text) | (path, text) <- libPackageFiles]

installedStdMap :: Map.Map FilePath String
installedStdMap = Map.fromList installedStdFiles

installedStdResolver :: Resolver
installedStdResolver = resolverFromFiles installedStdFiles

installedStdRelMap :: Map.Map FilePath String
installedStdRelMap = Map.fromList [(drop 4 path, text) | (path, text) <- libPackageFiles]

-- Attach the compiler installation's std package unless the caller supplied --std-root, --package-root std=...,
-- a custom sibling std/ package, or is compiling package std itself. A sibling std/ directory whose files match
-- the built-in installed std byte-for-byte (such as lib/std beside lib/validation) aliases to <std>.
withInstalledStd :: Snapshot -> Snapshot
withInstalledStd snap@(Snapshot resolver rawEntry isSource)
    | installedStdRoot opts /= Nothing = snap
    | Map.member "std" (packageRoots opts) = snap
    | isOwnStd = snap
    | Just sibling <- siblingStd, not (siblingMatchesInstalledStd sibling) = snap
    | otherwise = Snapshot (merged siblingStd) rawEntry isSource
  where
    opts = resolverOptions resolver
    entry = normalizePath rawEntry
    pkgRootM = if isSource then Nothing else findPackageRoot resolver entry
    isOwnStd = fmap baseNameOf pkgRootM == Just "std"
    siblingStd = case pkgRootM of
        Just pkgRoot ->
            let sib = joinPath (dirNameOf pkgRoot) "std"
             in if resolverReadFile resolver (joinPath sib "package.tersus") /= Nothing then Just sib else Nothing
        Nothing -> Nothing
    siblingMatchesInstalledStd sib =
        let prefix = sib ++ "/"
            sibFiles = [(drop (length prefix) p, t) | (p, t) <- Map.toList (resolverFiles resolver), prefix `isPrefixOf` p]
            expectedRootDirs = Map.findWithDefault ([], []) installedStdMount (resolverDirs installedStdResolver)
            actualRootDirs = Map.lookup sib (resolverDirs resolver)
            filesMatch = not (null sibFiles)
                && Map.lookup (joinPath sib "package.tersus") (resolverFiles resolver) == Map.lookup "package.tersus" installedStdRelMap
                && all (\(rel, text) -> Map.lookup rel installedStdRelMap == Just text) sibFiles
            dirsMatch = case actualRootDirs of
                Nothing -> True
                Just (subs, rootFs) ->
                    subs == fst expectedRootDirs
                        && [f | f <- rootFs, ".tersus" `isSuffixOf` f] == [f | f <- snd expectedRootDirs, ".tersus" `isSuffixOf` f]
                        && all (\sub ->
                            let expSub = snd (Map.findWithDefault ([], []) (installedStdMount ++ "/" ++ sub) (resolverDirs installedStdResolver))
                             in case Map.lookup (joinPath sib sub) (resolverDirs resolver) of
                                    Nothing -> True
                                    Just (_, actSub) -> [f | f <- actSub, ".tersus" `isSuffixOf` f] == [f | f <- expSub, ".tersus" `isSuffixOf` f]) subs
         in filesMatch && dirsMatch
    merged sibM =
        let canon0 = Map.insert installedStdMount installedStdMount (resolverCanonical resolver)
            canon1 = case sibM of
                Nothing -> canon0
                Just sib -> Map.insert sib installedStdMount canon0
         in resolver
                { resolverOptions = opts{installedStdRoot = Just installedStdMount}
                , resolverFiles = Map.union (resolverFiles resolver) (resolverFiles installedStdResolver)
                , resolverDirs = Map.union (resolverDirs resolver) (resolverDirs installedStdResolver)
                , resolverCanonical = canon1
                }

usesInstalledStd :: Snapshot -> Bool
usesInstalledStd snapshot =
    installedStdRoot (resolverOptions resolver) == Just installedStdMount
        && all (\(path, text) -> Map.lookup path files == Just text) installedStdFiles
        && all (\(path, _) -> not ((installedStdMount ++ "/") `isPrefixOf` path) || Map.member path installedStdMap) (Map.toList files)
  where
    Snapshot resolver _ _ = withInstalledStd snapshot
    files = resolverFiles resolver

sourceSnapshot :: LoadOptions -> String -> Snapshot
sourceSnapshot options source = Snapshot (resolverFromFiles [("<source>", source)]){resolverOptions = options} "<source>" True

loadRequest :: LoadKind -> Snapshot -> LoadRequest
loadRequest kind snapshot =
    let Snapshot resolver entry source = withInstalledStd snapshot
     in LoadRequest kind False resolver (Just (entry, source)) []

-- A snapshot of the filesystem as loading the entry reads it (or of the given source as the entry, read from standard
-- input)
captureSnapshot :: LoadOptions -> FilePath -> Maybe String -> IO (Either String Snapshot)
captureSnapshot = captureSnapshotWithParser ParserSeed.newImportPrefixParser

captureSnapshotWithParser :: IO ImportParser -> LoadOptions -> FilePath -> Maybe String -> IO (Either String Snapshot)
captureSnapshotWithParser newParser options rawEntry source = do
    captured <- captureFilesystemInputWith newParser options (maybe rawEntry (const "<stdin>.tersus") source) source
    pure (fmap (\(resolver, entry, _) -> Snapshot resolver entry (source /= Nothing)) captured)

-- The module a load of the snapshot enters at (loadLayout in load.tersus): a program alone, or one from standard input,
-- is the module of no package
entryModuleOf :: Snapshot -> ModuleId
entryModuleOf (Snapshot resolver rawEntry source) = case findPackageRoot resolver entry of
    Just root | not source, dirNameOf entry == root -> ModuleId (baseNameOf root) Nothing
    Just root | not source -> ModuleId (baseNameOf root) (Just (baseNameOf (dirNameOf entry)))
    _ -> ModuleId "" Nothing
  where
    entry = normalizePath rawEntry

graphResult :: Snapshot -> Loader -> Either String LoadResult
graphResult snapshot loader = case loader (loadRequest LoadGraph snapshot) of
    NotLoaded message -> Left message
    LoadedGraph graph -> Right (PackageResult (packageOfGraph (withInstalledStd snapshot) graph))
    _ -> Left "internal: the loader did not answer with a module graph"

packageOfGraph :: Snapshot -> Graph -> LoadedPackage
packageOfGraph snapshot graph = LoadedPackage (graphRoot graph) (graphName graph) (graphEntry graph) (graphEntryModule graph) (map loadedModule (graphModules graph))
    [(path, text) | path <- graphSources graph, Just text <- [resolverReadFile resolver path]] (graphPolicies graph) snapshot
  where
    resolver = snapshotResolver snapshot
    loadedModule m = LoadedModule (gmId m) (map (loadedFile (gmId m)) (gmFiles m)) (sort (nub (concatMap gfDeclNames (gmFiles m)))) (gmDependencies m) (gmNoPrelude m)
    loadedFile modu f = LoadedFile modu (gfName f) (gfStem f) (gfPath f)
        (ParsedFile [imp | (imp, _, _, _, _, _) <- gfImports f] (gfBody f)) (gfDeclNames f)
        [ResolvedImport imp level target file symbol canonical | (imp, level, target, file, symbol, canonical) <- gfImports f]
        (fromMaybe "" (resolverReadFile resolver (gfPath f)))

