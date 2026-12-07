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
    , captureSnapshotWithTool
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

import Control.Exception (IOException, try)
import Data.List (intercalate, isPrefixOf, isSuffixOf, nub, sort)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)
import System.Directory (doesFileExist, getCurrentDirectory)
import System.Exit (ExitCode (..))
import System.FilePath (isRelative, takeDirectory, (</>))

import DataCodec (Token (..), tokenize)
import ElaborateRequest (Graph (..), GraphFile (..), GraphModule (..), LoadKind (..), LoadRequest (..), LoadResponse (..))
import ElaboratorTool (Loader, bootstrapLoader)
import Native (runCommandWithInputFull)
import PackageData
import ParsedFile (ParsedFile (..))
import PreludeSource (libPackageFiles)
import Seed (selectFrontendSeed)
import Utils (Result (..), decodeUtf8, encodeUtf8)

-- The host's side of loading: native filesystem snapshot capture runs in process in the elaborator (`frontend-seed snapshot`),
-- and the loader answers with the module graph (AST_DATA.md, "Loading").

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

loadFromEntry :: Resolver -> FilePath -> Either String LoadResult
loadFromEntry = loadFromEntryWith bootstrapLoader

loadFromEntryWith :: Loader -> Resolver -> FilePath -> Either String LoadResult
loadFromEntryWith loader resolver entry = graphResult (Snapshot resolver (normalizePath entry) False) loader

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
captureFilesystemInput = captureFilesystemInputWithTool selectFrontendSeed

captureFilesystemInputWithTool :: IO (Result FilePath String) -> LoadOptions -> FilePath -> Maybe String -> IO (Either String (Resolver, FilePath, String))
captureFilesystemInputWithTool selectTool options rawEntry source = do
    outcome <- try (do
        cwd <- getCurrentDirectory
        tool <- selectTool
        case tool of
            Error e -> pure (Left ("source snapshot for " ++ rawEntry ++ ": Parser tool failure: " ++ e))
            Ok exe -> do
                let request = encodeSnapshotRequest options cwd rawEntry source
                (code, out, errs) <- runCommandWithInputFull exe ["snapshot"] request
                pure $ case code of
                    ExitFailure n -> Left ("source snapshot for " ++ rawEntry ++ ": native snapshot exited " ++ show n ++ ": " ++ trimEnd (decodeUtf8 errs))
                    ExitSuccess
                        | out == "1\n" && not (null errs) -> Left ("source snapshot for " ++ rawEntry ++ ": " ++ trimEnd (decodeUtf8 errs))
                        | otherwise -> case decodeSnapshotResponse options cwd out of
                            Left err -> Left ("source snapshot for " ++ rawEntry ++ ": invalid snapshot response: " ++ err)
                            Right captured -> Right captured) :: IO (Either IOException (Either String (Resolver, FilePath, String)))
    pure $ case outcome of
        Left err -> Left ("source snapshot for " ++ rawEntry ++ ": " ++ show err)
        Right result -> result

snapshotFromFilesystem :: FilePath -> IO [(FilePath, String)]
snapshotFromFilesystem = snapshotFromFilesystemWith defaultLoadOptions

snapshotFromFilesystemWith :: LoadOptions -> FilePath -> IO [(FilePath, String)]
snapshotFromFilesystemWith options rawEntry = do
    captured <- captureFilesystemInput options rawEntry Nothing
    case captured of
        Left err -> ioError (userError err)
        Right (resolver, _, _) -> pure (Map.toAscList (resolverFiles resolver))

encodeSnapshotRequest :: LoadOptions -> FilePath -> FilePath -> Maybe String -> String
encodeSnapshotRequest options cwd rawEntry source =
    let roots = Map.toAscList (packageRoots options)
        rootLine = "roots " ++ show (length roots) ++ concatMap (\(k, v) -> " " ++ quoteText k ++ " " ++ quoteText v) roots
        stdLine = maybe "std none" (\p -> "std " ++ quoteText p) (installedStdRoot options)
        entryLine = "entry " ++ quoteText rawEntry ++ if source == Nothing then " file" else " source"
        srcBlock = case source of
            Nothing -> ""
            Just text -> let bytes = encodeUtf8 text in show (length bytes) ++ "\n" ++ bytes ++ "\n"
     in unlines
            [ "tersus-snapshot 1"
            , "noPrelude " ++ if noPrelude options then "true" else "false"
            , rootLine
            , stdLine
            , "cwd " ++ quoteText cwd
            , entryLine
            ] ++ srcBlock
  where
    quoteText s = "\"" ++ concatMap escapeChar s ++ "\""
    escapeChar '\\' = "\\\\"
    escapeChar '"' = "\\\""
    escapeChar '\n' = "\\n"
    escapeChar '\r' = "\\r"
    escapeChar '\t' = "\\t"
    escapeChar c = [c]

decodeSnapshotResponse :: LoadOptions -> FilePath -> String -> Either String (Resolver, FilePath, String)
decodeSnapshotResponse options cwd raw = do
    (hdr, r0) <- takeLine raw
    if hdr /= "tersus-snapshot-out 1" then Left ("bad header: " ++ hdr) else Right ()
    (lEntry, r1) <- takeLine r0
    entry <- case tokE lEntry of
        Right ["entry", e] -> Right e
        _ -> Left ("bad entry line: " ++ lEntry)
    (lRoots, r2) <- takeLine r1
    resolvedRoots <- parsePairs "roots" lRoots
    (lStd, r3) <- takeLine r2
    resolvedStd <- case tokE lStd of
        Right ["std", "none"] -> Right Nothing
        Right ["std", p] -> Right (Just p)
        _ -> Left ("bad std line: " ++ lStd)
    (lCanon, r4) <- takeLine r3
    canonical <- parsePairs "canonical" lCanon
    (lDirs, r5) <- takeLine r4
    nDirs <- case tokE lDirs of
        Right ["dirs", n] -> readCount n
        _ -> Left ("bad dirs line: " ++ lDirs)
    (dirs, r6) <- parseDirs nDirs Map.empty r5
    (lSelected, r7) <- takeLine r6
    selectedRoots <- parsePairs "selected" lSelected
    (lFiles, r8) <- takeLine r7
    nFiles <- case tokE lFiles of
        Right ["files", n] -> readCount n
        _ -> Left ("bad files line: " ++ lFiles)
    (filesMap, _) <- parseFiles nFiles Map.empty r8
    let resolvedOpts = options{packageRoots = resolvedRoots, installedStdRoot = resolvedStd}
        files = Map.toAscList filesMap
        resolver = (resolverFromFiles files){resolverOptions = resolvedOpts, resolverDirs = dirs, resolverCanonical = canonical}
        identity = show (resolvedOpts, entry, if isRelative entry then Just cwd else Nothing,
            files, Map.toAscList dirs, Map.toAscList selectedRoots, Map.toAscList canonical)
    Right (resolver, entry, identity)
  where
    tokText (Word s) = s
    tokText (Str s) = s
    tokE line = case tokenize line of
        Ok ws -> Right (map tokText ws)
        Error e -> Left e
    takeLine s = case break (== '\n') s of
        (h, '\n' : t) -> Right (h, t)
        _ -> Left "unexpected EOF"
    readCount s = case reads s of
        [(n, "")] | n >= (0 :: Int) -> Right n
        _ -> Left ("bad count: " ++ s)
    parsePairs tag line = case tokE line of
        Right (t : nStr : rest) | t == tag -> do
            n <- readCount nStr
            if length rest /= 2 * n then Left ("bad pair count in " ++ tag) else Right (Map.fromList (pairsOf rest))
        _ -> Left ("bad " ++ tag ++ " line: " ++ line)
    pairsOf (a : b : xs) = (a, b) : pairsOf xs
    pairsOf _ = []
    parseDirs 0 acc rest = Right (acc, rest)
    parseDirs k acc rest = do
        (line, rest1) <- takeLine rest
        ws <- tokE line
        case ws of
            "dir" : path : nSubStr : after -> do
                nSub <- readCount nSubStr
                let (subs, afterSub) = splitAt nSub after
                case afterSub of
                    nFileStr : files -> do
                        nFile <- readCount nFileStr
                        if length subs == nSub && length files == nFile
                            then parseDirs (k - 1) (Map.insert path (subs, files) acc) rest1
                            else Left ("bad dir counts: " ++ line)
                    [] -> Left ("missing file count in dir: " ++ line)
            _ -> Left ("bad dir line: " ++ line)
    parseFiles 0 acc rest = Right (acc, rest)
    parseFiles k acc rest = do
        (line, rest1) <- takeLine rest
        ws <- tokE line
        case ws of
            ["file", path, nStr] -> do
                n <- readCount nStr
                let (body, after) = splitAt n rest1
                case after of
                    '\n' : rest2 | length body == n ->
                        parseFiles (k - 1) (Map.insert path (decodeUtf8 body) acc) rest2
                    _ -> Left ("truncated file body for " ++ path)
            _ -> Left ("bad file line: " ++ line)

trimEnd :: String -> String
trimEnd = reverse . dropWhile (== '\n') . reverse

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

captureSnapshot :: LoadOptions -> FilePath -> Maybe String -> IO (Either String Snapshot)
captureSnapshot = captureSnapshotWithTool selectFrontendSeed

captureSnapshotWithTool :: IO (Result FilePath String) -> LoadOptions -> FilePath -> Maybe String -> IO (Either String Snapshot)
captureSnapshotWithTool selectTool options rawEntry source = do
    captured <- captureFilesystemInputWithTool selectTool options (maybe rawEntry (const "<stdin>.tersus") source) source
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
