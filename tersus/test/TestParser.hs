module TestParser (testParser, testParserOracle, libraryDecls, packageFileDecls, pairedWith) where

import Control.Exception (evaluate)
import Control.Monad (foldM, forM)
import Data.List (isInfixOf, isPrefixOf, isSuffixOf, sort)
import System.Directory (doesDirectoryExist, listDirectory)
import System.FilePath ((</>), takeDirectory, takeFileName)
import System.Exit (ExitCode (..))

import qualified AstData as A
import qualified Mir as M
import MirEval (MirValue (MInt), runProgramStreams)
import qualified Data.Map as Map
import qualified Compile
import qualified TersusParser
import MirHousekeeping (cachedEmitter, toolProgram, validationEntry)
import Native (availableProcessors, runWithInputFull)
import ParsedFile (Decls (..), Import (..), ParsedFile (..), emptyDecls, locating)
import Seed (cachedFrontendSeed)
import qualified FileParserProtocol as File
import PreludeSource (elaboratePackageFiles, toolPackageFiles, validationPackageFiles)
import qualified Modules
import PreludeSource (typesSource, cloneSource, eqSource, preludeSource, stringSource, mapSource, setSource)
import qualified ParserSeed
import Syntax (Expression (..), FunctBody (..), Statement (..), Value (..))
import Types (Arg (..), FnClause (..), FnClauseToken (..), FnContract (..), Signature (..), Type (..))
import qualified TestParserFragments as Fragment
import TestHarness
import Utils

-- The declarations of the compiler libraries, read in order by P0: what a program is parsed with when it may use any
-- of them (the frontend picks the libraries a program is read with; the parsers are compared with all of them)
libraryDecls :: Either String Decls
libraryDecls = foldl (\acc text -> acc >>= \decls -> fmap snd (ParserSeed.parseFileWith decls text)) (Right emptyDecls)
    [typesSource, cloneSource, eqSource, preludeSource, stringSource, mapSource, setSource]

seedParsed :: String -> Either String [Statement]
seedParsed source = libraryDecls >>= \decls -> fmap (fileBody . fst) (ParserSeed.parseFileWith (locating decls) source)

seedPlainParsed :: String -> Either String [Statement]
seedPlainParsed source = case ParserSeed.parseFileWith emptyDecls source of
    Left e -> Left e
    Right (parsed, _) -> Right (fileBody parsed)

writeData :: Either String [Statement] -> Either String String
writeData (Left e) = Left e
writeData (Right statements) = case A.writeParsed statements of
    Ok text -> Right text
    Error e -> Left e

seedData :: String -> Either String String
seedData = writeData . seedParsed

seedPlainData :: String -> Either String String
seedPlainData = writeData . seedPlainParsed

-- The same program, located with the libraries' declarations, through the native parser built from the sources
tersusData :: String -> IO (Either String String)
tersusData source = case libraryDecls of
    Left e -> pure (Left e)
    Right decls -> writeData . fmap (fileBody . fst) <$> TersusParser.parseFileNative (locating decls) source

-- The source alone, unlocated, through the interpreted tool: the shape of the generated snippets
tersusPlain :: String -> IO (Either String String)
tersusPlain source = TersusParser.runParserTool False [source]


compareWith :: (String -> Either String String) -> (String -> IO (Either String String)) -> String -> IO TestResult
compareWith seed tool source = do
    tersus <- tool source
    pure $ case (seed source, tersus) of
        (Left e, _) | "Parser tool failure:" `isPrefixOf` e -> Just e
        (_, Left e) | "Parser tool failure:" `isPrefixOf` e -> Just e
        (Right expected, Right actual) -> case A.readParsed actual of
            Error e -> Just ("native stdout is invalid AstData: " ++ e)
            Ok parsed -> case A.writeParsed parsed of
                Error e -> Just e
                Ok canonical -> firstFailure [sameData "noncanonical native stdout" canonical actual, sameData "P0/P1 AST mismatch" expected actual]
        (Left message, Left tersusMessage) ->
            case [s | s <- knownSubstrings, s `isInfixOf` message] of
                [] -> Nothing
                s : _
                    | s `isInfixOf` tersusMessage -> Nothing
                    | otherwise -> Just ("the Tersus parser's message does not name the reason: " ++ take 200 tersusMessage)
        (Right _, Left e) -> Just ("the Tersus parser refused what P0 accepts: " ++ take 200 e)
        (Left e, Right _) -> Just ("the Tersus parser accepted what P0 refuses: " ++ take 200 e)

sameData :: String -> String -> String -> TestResult
sameData label expected actual
    | expected == actual = Nothing
    | otherwise = case [(n, want, got) | (n, want, got) <- zip3 [1 :: Int ..] (lines expected) (lines actual), want /= got] of
        (n, want, got) : _ -> Just (label ++ " at record " ++ show n ++ ": expected " ++ take 200 want ++ "; got " ++ take 200 got)
        [] -> Just (label ++ ": record counts " ++ show (length (lines expected), length (lines actual)))

compareSource :: (String -> IO (Either String String)) -> String -> IO TestResult
compareSource = compareWith seedData

knownSubstring :: String
knownSubstring = "The body of a for loop cannot assign its loop variable"

knownSubstrings :: [String]
knownSubstrings =
    [ knownSubstring
    , "import statements must come before any declaration in a file"
    ]

corpusPaths :: IO [FilePath]
corpusPaths = (++) <$> files "examples" <*> files "lib"
  where
    files dir = do
        entries <- sort <$> listDirectory dir
        fmap concat $ forM entries $ \entry -> do
            let path = dir </> entry
            directory <- doesDirectoryExist path
            if directory then files path else pure [path | ".tersus" `isSuffixOf` entry]

corpusParity :: Int -> IO TestResult
corpusParity batch = do
    paths <- corpusPaths
    allSources <- forM paths $ \path -> do source <- readFile path; pure (path, source)
    let resolver = Modules.resolverFromFiles (allSources ++ toolPackageFiles)
    case Modules.loadFromEntry resolver emitterCorpusEntry of
        Left e -> pure (Just e)
        Right (Modules.PackageResult emitter) -> do
            let fixtures =
                    [ (emitterCorpusEntry, emitterCorpusFiles emitter)
                    , (validationEntry, [path | (path, _) <- validationPackageFiles, takeFileName path /= "package.tersus"])
                    , ("lib/elaborate/elaborate.tersus", [path | (path, _) <- elaboratePackageFiles, "lib/elaborate/" `isPrefixOf` path, takeFileName path /= "package.tersus"])
                    ]
            case corpusUnits fixtures allSources of
                Left e -> pure (Just e)
                Right units -> do
                    let selected = map fst (concat (batchItems 4 batch units))
                        sources = filter ((`elem` selected) . fst) allSources
                    processors <- availableProcessors
                    reports <- forM fixtures $ \(entry, members) -> do
                        report <- if any ((`elem` members) . fst) sources
                            then if entry == emitterCorpusEntry
                                then compareLoadedPackage processors emitter
                                else comparePreparedPackage processors resolver entry
                            else pure ([], Nothing)
                        pure [(path, report) | path <- members]
                    let prepared0 = Map.fromList (concat reports)
                        workers = max 1 (min 4 processors)
                        unpreparedDirs = Map.fromListWith (\_ old -> old)
                            [ (takeDirectory path, path)
                            | (path, _) <- sources
                            , Modules.InPackage _ _ <- [Modules.discoverEntry resolver path]
                            , takeFileName path /= "package.tersus"
                            , Map.notMember path prepared0
                            ]
                    extraReports <- boundedConcurrently workers
                        [ (,) dir <$> comparePreparedPackage 1 resolver entryPath
                        | (dir, entryPath) <- Map.toList unpreparedDirs
                        ]
                    let extraByDir = Map.fromList extraReports
                    mapM_ (putStrLn . ("Native corpus file: " ++) . fst) sources
                    results <- boundedConcurrently workers $ flip map sources $ \(path, source) -> do
                        result <- case Modules.discoverEntry resolver path of
                            Modules.InPackage _ _ | takeFileName path /= "package.tersus" ->
                                case Map.lookup path prepared0 of
                                    Just report -> pure (observedSource source report)
                                    Nothing -> case Map.lookup (takeDirectory path) extraByDir of
                                        Just report -> pure (observedSource source report)
                                        Nothing -> observedSource source <$> comparePreparedPackage 1 resolver path
                            _ -> do
                                ast <- compareSource tersusData source
                                wire <- pairedFile source
                                pure (firstFailure [ast, wire])
                        pure (fmap ((path ++ ": ") ++) result)
                    putStrLn ("Native corpus parity: " ++ show (length sources) ++ " files in batch " ++ show batch ++ "/4, " ++ show (length [e | Just e <- results]) ++ " failures")
                    pure (firstFailure results)
        Right _ -> pure (Just "emitter corpus entry did not load as a package")

corpusUnits :: [(FilePath, [FilePath])] -> [(FilePath, String)] -> Either String [[(FilePath, String)]]
corpusUnits fixtures sources
    | length members /= Map.size (Map.fromList [(path, ()) | path <- members]) = Left "corpus fixtures overlap"
    | not (null missing) = Left ("corpus fixture sources are missing: " ++ show missing)
    | otherwise = Right ([filter ((`elem` paths) . fst) sources | (_, paths) <- fixtures]
        ++ [[sample] | sample <- sources, fst sample `notElem` members])
  where
    members = concatMap snd fixtures
    missing = filter (`notElem` map fst sources) members

emitterCorpusEntry :: FilePath
emitterCorpusEntry = "lib/mir/emit/emit.tersus"

emitterCorpusFiles :: Modules.LoadedPackage -> [FilePath]
emitterCorpusFiles pkg = [path | modu <- Modules.packageModules pkg, file <- Modules.loadedModuleFiles modu, let path = Modules.loadedFilePath file, not ("<std>/" `isPrefixOf` path)]

observedSource :: String -> ([String], TestResult) -> TestResult
observedSource source (observations, result) = firstFailure
    [ result
    , if source `elem` observations then Nothing else Just "requested corpus source was not observed by the paired P0/P1 parsers"
    ]

-- Every file of the package as its load reads it, parsed by P0 and P1 with the declarations the package has
-- accumulated where it is read; P0 has to read every file
comparePreparedPackage :: Int -> Modules.Resolver -> FilePath -> IO ([String], TestResult)
comparePreparedPackage workers resolver path = case Modules.loadFromEntry resolver path of
    Left e -> pure ([], Just e)
    Right (Modules.PackageResult pkg) -> compareLoadedPackage workers pkg
    Right _ -> pure ([], Just "expected a prepared package")

compareLoadedPackage :: Int -> Modules.LoadedPackage -> IO ([String], TestResult)
compareLoadedPackage workers pkg = do
    prepared <- walkPackageFiles ParserSeed.parseFileNative queue ([], []) pkg
    case prepared of
        Left e -> pure ([], Just e)
        Right state -> do
            (reversed, _) <- flush state
            let files = reverse reversed
            pure (map fst files, firstFailure (testAssertTrue (not (null files)) : map snd files))
  where
    -- Keep only a few P0 replies live while comparing the exact AST and wire output.
    limit = max 1 (min 4 workers)
    queue (done, pending) source decls reply = do
        let batch = (source, decls, reply) : pending
        if length batch >= limit then flush (done, batch) else pure (done, batch)
    flush (done, pending) = do
        checked <- boundedConcurrently limit
            [ do answer <- TersusParser.parseFileNative decls source
                 let result = sameParserFile (Right reply) answer
                 _ <- evaluate (forceTestResult result)
                 pure (source, result)
            | (source, decls, reply) <- pending
            ]
        pure (checked ++ done, [])

packageFileDecls :: (Decls -> String -> IO (Either String (ParsedFile, Decls))) -> Modules.LoadedPackage -> IO (Either String [(String, Decls)])
packageFileDecls parser pkg = fmap reverse <$> walkPackageFiles parser remember [] pkg
  where
    remember done source decls _ = pure ((source, decls) : done)

-- Each file of the package with declarations P0 reads it with: the compiler libraries', then those of the modules
-- before its own, then those of its module's files read before it, round after round as the loader reads them.
walkPackageFiles :: (Decls -> String -> IO (Either String (ParsedFile, Decls))) -> (a -> String -> Decls -> (ParsedFile, Decls) -> IO a) -> a -> Modules.LoadedPackage -> IO (Either String a)
walkPackageFiles parser observe initial pkg = case libraryDecls of
    Left e -> pure (Left e)
    Right libraries -> go (locating libraries) (Modules.packageModules pkg) initial
  where
    go _ [] done = pure (Right done)
    go declared (modu : rest) done = do
        let sources = map Modules.loadedFileSource (Modules.loadedModuleFiles modu)
        settled <- rounds declared sources done
        case settled of
            Left e -> pure (Left (Modules.renderModuleId (Modules.loadedModuleId modu) ++ ": " ++ e))
            Right (final, done') -> go final rest done'
    rounds declared [] done = pure (Right (declared, done))
    rounds declared pending done = do
        (declared', refused, done') <- foldM readOne (declared, [], done) pending
        case reverse refused of
            [] -> pure (Right (declared', done'))
            (_, e) : _ | any (ParserSeed.toolFailure . snd) refused -> pure (Left e)
            (_, e) : _ | length refused == length pending -> pure (Left ("P0 refuses a corpus file: " ++ e))
            remaining -> rounds declared' (map fst remaining) done'
    readOne (declared, refused, done) source = do
        answer <- parser declared source
        case answer of
            Right reply@(_, final) -> do
                done' <- observe done source declared reply
                pure (final, refused, done')
            Left e -> pure (declared, (source, e) : refused, done)

pairedFile :: String -> IO TestResult
pairedFile source = case libraryDecls of
    Left e -> pure (Just e)
    Right decls -> pairedWith False [ParserSeed.parseFileNative, TersusParser.parseFileNative] (locating decls) source

-- The parsers give the same file and final declarations, or refuse alike; reading, the first has to read it
pairedWith :: Bool -> [Decls -> String -> IO (Either String (ParsedFile, Decls))] -> Decls -> String -> IO TestResult
pairedWith reading parsers decls source = do
    answers <- mapM (\parse -> parse decls source) parsers
    let result = firstFailure ([Just ("the first parser refuses a corpus file: " ++ e) | reading, Left e : _ <- [answers]] ++ zipWith sameParserFile answers (drop 1 answers))
    -- Release both ASTs and declaration replies before admitting another pair.
    _ <- evaluate (forceTestResult result)
    pure result

sameParserFile :: Either String (ParsedFile, Decls) -> Either String (ParsedFile, Decls) -> TestResult
sameParserFile (Right (a, da)) (Right (b, db))
    | a == b && da == db = Nothing
    | otherwise = testAssertEq a b <> testAssertEq (File.writeParsedFile a da) (File.writeParsedFile b db)
sameParserFile (Left a) (Left b) | not (ParserSeed.toolFailure a || ParserSeed.toolFailure b) = Nothing
sameParserFile (Left e) _ = Just ("first parser: " ++ e)
sameParserFile _ (Left e) = Just ("second parser: " ++ e)

preparedEmitterHelper :: IO TestResult
preparedEmitterHelper = do
    let helper = "lib/mir/emit/functions.tersus"
        mono = "lib/mir/mono/functions.tersus"
        full = "lib/mir/full/functions.tersus"
        unused = "lib/mir/unused/unused.tersus"
        source = "fn answer() -> Int [{ }] [{ }] { return 42; };"
        sources =
            [ (emitterCorpusEntry, "import mir::emit::functions { answer }; import mir::mono::functions { copied }; return answer() + copied();")
            , (helper, source)
            , (mono, "import mir::full::functions { value }; fn copied() -> Int [{ }] [{ }] { return value(); };")
            , (full, "fn value() -> Int [{ }] [{ }] { return 0; };")
            , (unused, "fn unseen() -> Int { return 0; };")
            ]
        resolver = Modules.resolverFromFiles (("lib/mir/package.tersus", "") : sources)
    case Modules.loadFromEntry resolver emitterCorpusEntry of
        Left e -> pure (Just e)
        Right (Modules.PackageResult pkg) -> do
            let providers = emitterCorpusFiles pkg
            case corpusUnits [(emitterCorpusEntry, providers)] sources of
                Left e -> pure (Just e)
                Right units -> do
                    let batches = [concat (batchItems 4 batch units) | batch <- [1..4]]
                    report <- compareLoadedPackage 3 pkg
                    pure $ firstFailure
                        [ testAssertEq (sort providers) (sort [emitterCorpusEntry, helper, mono, full])
                        , testAssertEq (map (map fst) units) [[emitterCorpusEntry, helper, mono, full], [unused]]
                        , testAssertEq (sort (map fst (concat batches))) (sort (map fst sources))
                        , testAssertEq (corpusUnits [(emitterCorpusEntry, providers), (mono, [full])] sources)
                            (Left "corpus fixtures overlap")
                        , testAssertEq (corpusUnits [(emitterCorpusEntry, providers)] (filter ((/= full) . fst) sources))
                            (Left ("corpus fixture sources are missing: " ++ show [full]))
                        , firstFailure [observedSource text report | (path, text) <- sources, path `elem` [helper, mono, full]]
                        , testAssertEq (observedSource (snd (last sources)) report)
                            (Just "requested corpus source was not observed by the paired P0/P1 parsers")
                        ]
        Right _ -> pure (Just "emitter helper fixture did not load as a package")

parserWireOracle :: M.Program -> String -> Either String (ExitCode, String, String)
parserWireOracle program input = case runProgramStreams input program of
    Error e -> Left ("parser oracle evaluation failed: " ++ e)
    Ok (out, err, Nothing) -> Right (ExitSuccess, out, err)
    Ok (out, err, Just (MInt 1)) -> Right (ExitSuccess, out ++ "1\n", err)
    Ok (_, _, value) -> Left ("unexpected parser oracle return value: " ++ show value)

testParserOracle :: Test
testParserOracle = TestList "testParserOracle"
    [ TestCase "current native parser matches the MIR oracle on exact wire replies" $ do
        seed <- cachedFrontendSeed
        case seed of
            Error e -> pure (Just e)
            Ok _ -> case toolProgram "lib/parser/parser.tersus" of
                Error e -> pure (Just e)
                Ok program -> do
                    native <- TersusParser.parserExecutable
                    case native of
                        Error e -> pure (Just e)
                        Ok exe -> firstFailure <$> sequence
                            [ streamSuccess exe program "return 1 + 2;"
                            , streamSuccess exe program "struct Point { x: Int }; p = Point { x: 2 }; return p.x;"
                            , compareWire exe program "stream syntax" (TersusParser.parserToolInput False [loopAssignment])
                                (refusalContaining knownSubstring)
                            , fileReply exe program declarations source $ \out -> case File.readParsedFile out of
                                Error e -> Just e
                                Ok (parsed, final) -> firstFailure
                                    [ testAssertEq (fileImports parsed) [Import ["other", "types"] Nothing (Just ["Point"]) 1 1]
                                    , testAssertTrue (Mark 2 1 `elem` fileBody parsed)
                                    , testAssertEq (Map.lookup "Local" (declCtors final)) (Just ["point"])
                                    , testAssertEq (Map.lookup "Point" (declCtors final)) (Just ["x"])
                                    ]
                            , case File.writeFileRequest emptyDecls loopAssignment of
                                Error e -> pure (Just e)
                                Ok request -> compareWire exe program "file syntax" request (refusalContaining knownSubstring)
                            , case File.writeFileRequest emptyDecls "x" of
                                Error e -> pure (Just e)
                                Ok request -> compareWire exe program "short file source" (init request)
                                    (exactRefusal "tersus parser: short source\n")
                            ]
    ]
  where
    loopAssignment = "for i in 0..3 { i = 4; }; return 0;"
    declarations = (locating emptyDecls)
        { declCtors = Map.singleton "Point" ["x"]
        , declTypes = Map.singleton "Point" ["Point"]
        , declFieldTypes = Map.singleton "Point" [("x", TInt)]
        }
    source = "import other::types { Point }; // café\nstruct Local { point: Point }; p = Point { x: 2 }; return p.x;"
    streamSuccess exe program text = compareWire exe program text (TersusParser.parserToolInput False [text]) $ \reply ->
        case seedPlainData text of
            Left e -> Just e
            Right ast -> exactSuccess (sameData "P0 AST" ast) reply
    fileReply exe program decls text check = case File.writeFileRequest decls text of
        Error e -> pure (Just e)
        Ok request -> compareWire exe program "seeded file" request (exactSuccess check)
    exactSuccess check (ExitSuccess, out, "") = check out
    exactSuccess _ reply = Just ("expected a successful wire reply, got " ++ show reply)
    exactRefusal err reply = testAssertEq reply (ExitSuccess, "1\n", err)
    refusalContaining reason reply@(ExitSuccess, "1\n", err)
        | reason `isInfixOf` err = Nothing
        | otherwise = Just ("unexpected syntax refusal: " ++ show reply)
    refusalContaining _ reply = Just ("expected a syntax refusal, got " ++ show reply)
    compareWire exe program label request check = do
        native <- runWithInputFull exe request
        pure $ fmap ((label ++ ": ") ++) $ case parserWireOracle program request of
            Left e -> Just e
            Right expected -> testAssertEq native expected <> check native

snippets :: [(String, String)]
snippets =
    [ ("integer and arithmetic", "x = 1 + 2 * 3 - 4 / 2 % 3; return x;")
    , ("negative literal", "return -5;")
    , ("maximum integer", "return 9223372036854775807;")
    , ("boolean connectives", "a = true; b = false; return a && !b || a;")
    , ("relations", "return 1 < 2 && 3 >= 4 || 5 = 6 && 7 != 8;")
    , ("list and array literals", "xs = [1, 2, 3]; ys = #[4, 5]; return size(xs);")
    , ("string literal", "s = \"a\\n\\u{e9}\"; return size(s.bytes);")
    , ("tuple literal and destructuring", "(a, b) = (1, 2); return a + b;")
    , ("struct definition and literal", "struct Point { x: Int, y: Int }; p = Point { x: 1, y: 2 }; return p.x;")
    , ("struct update", "struct Point { x: Int, y: Int }; p = Point { x: 1, y: 2 }; q = Point { x: 9, ..p }; return q.y;")
    , ("struct destructuring", "struct Point { x: Int, y: Int }; p = Point { x: 1, y: 2 }; Point { x: a, y: b } = p; return a;")
    , ("enum and match statement", "enum Shape { Circle { r: Int }, Dot }; s = Shape::Circle { r: 3 }; x = 0; match s { Shape::Circle { r: r } => { x = r; }, Shape::Dot => { x = 1; }, }; return x;")
    , ("match assignment", "enum Shape { Circle { r: Int }, Dot }; s = Shape::Dot; x = match s { Shape::Circle { r: r } => r, Shape::Dot => 7, }; return x;")
    , ("match return", "enum Shape { Circle { r: Int }, Dot }; fn area(s: Shape) -> Int { return match s { Shape::Circle { r: r } => r, Shape::Dot => 0, }; }; return area(Shape::Dot);")
    , ("for range", "total = 0; for i in 0..10 { total = total + i; }; return total;")
    , ("for elements", "xs = [1, 2]; total = 0; for x in xs { total = total + x; }; return total;")
    , ("for indexed elements", "xs = [1, 2]; total = 0; for i, x in xs { total = total + i + x; }; return total;")
    , ("for assigns its variable", "for i in 0..3 { i = 9; }; return 0;")
    , ("while with invariant and shrinks", "i = 0; while i < 3 [{ affirm i >= 0; }] shrinks 3 - i { i = i + 1; }; return i;")
    , ("while may diverge", "while true ~ { return 1; }; return 0;")
    , ("if else if", "x = 1; if x = 1 { x = 2; } else if x = 2 { x = 3; } else { x = 4; }; return x;")
    , ("function with contract", "fn f(n: Int) -> Int [{ affirm n >= 0; }] [{ affirm return >= 0; }] shrinks n { return n; }; return f(1);")
    , ("generic function with bound", "trait Seq { fn size(self: &Self) -> Int [{ }] [{ }]; }; fn g<S: Seq>(x: S) -> Int { return 0; }; return 0;")
    , ("sized generic struct", "struct Packet<n> { body: Array<Int, n> }; p = Packet<3> { body: #[1, 2, 3] }; return 0;")
    , ("trait and impl", "trait T { fn get(self: &Self) -> Int [{ }] [{ }]; }; struct S { x: Int }; impl T for S { fn get(self: &Self) -> Int [{ }] [{ }] { return self.x; }; }; return 0;")
    , ("standard Eq impl", "struct S { x: Int }; impl Eq for S { }; return 0;")
    , ("standard Clone impl", "struct S { x: Int }; impl Clone for S { }; return 0;")
    , ("standard Eq enum impl", "enum E { A { x: Int }, B }; impl Eq for E { }; return 0;")
    , ("method call and field", "struct S { x: Int }; fn get(s: S) -> Int { return s.x; }; s = S { x: 4 }; return get(s);")
    , ("references", "x = 1; r = &x; return *r;")
    , ("deref assignment", "x = 1; r = &mut x; *r = 2; return x;")
    , ("proof statements", "affirm 1 < 2 && 2 < 3; define p = 1; rewrite evalAll; return 0;")
    , ("forall proof", "affirm forall j in 0..3: j >= 0; return 0;")
    , ("axiom and proof definitions", "axiom ax(x) [{ }] [{ affirm x = x; }]; proof pr(x) [{ }] [{ }] { affirm x = x; }; return 0;")
    , ("extern function", "extern fn write(b: Byte) -> Int [{ }] [{ }]; return 0;")
    , ("linear struct", "linear struct Token { x: Int }; return 0;")
    , ("assume statement", "assume 1 < 2; return 0;")
    , ("nested blocks and marks off", "{ x = 1; { y = 2; }; }; return 0;")
    , ("cast and is", "enum E { A { x: Int }, B }; e = E::A { x: 1 }; if e is E::A { return (e as E::A).x; }; return 0;")
    , ("accented and mixed-letter identifier", "éπ中 = 3; return éπ中;")
    , ("CJK identifier", "中文 = 4; return 中文;")
    , ("Unicode letter continuation", "aé9 = 5; return aé9;")
    , ("emoji identifier rejected", "🙂 = 1; return 🙂;")
    , ("Unicode punctuation identifier rejected", "。x = 1; return 。x;")
    , ("combining start rejected", "́x = 1; return 0;")
    , ("combining continuation rejected", "á = 1; return 0;")
    , ("non-ASCII digit continuation rejected", "a١ = 1; return 0;")
    , ("Unicode lower generic constructor name", "struct é { x: Int }; struct Wrap<T> { x: T }; w = Wrap<é> { x: é { x: 1 } }; return 0;")
    , ("Unicode continuation generic constructor name", "struct aé { x: Int }; struct Wrap<T> { x: T }; w = Wrap<aé> { x: aé { x: 1 } }; return 0;")
    , ("underscore identifier rejected", "a_b = 1; return 0;")
    , ("backtick identifier rejected", "`a = 1; return 0;")
    , ("Unicode uppercase type parameter", "fn id<Δ>(x: Δ) -> Δ ~ { return x; }; return id(1);")
    , ("lowercase Unicode escape", "return \"\\u{e9}\\u{1f642}\";")
    , ("uppercase Unicode escape", "return \"\\u{E9}\\u{1F642}\";")
    , ("malformed function field type", "struct S { f: fn Int }; return 0;")
    , ("malformed borrowed function type", "fn f(x: &fn Int) -> Int ~ { return 0; };")
    , ("function type with malformed return", "struct S { f: fn(Int) -> fn Int }; return 0;")
    , ("function value type", "fn apply(f: fn(Int) -> Int, x: Int) -> Int { return f(x); }; return 0;")
    , ("qualified impl call", "struct S { x: Int }; impl S { fn get(self: &Self) -> Int [{ }] [{ }] { return self.x; }; }; s = S { x: 1 }; return <S>::get(s);")
    , ("misplaced import", "x = 1; import geo; return x;")
    , ("path literal by suffix", "struct Point { x: Int }; p = geo::Point { x: 1 }; return p.x;")
    , ("two segment type is a variant", "fn f(x: geo::Point) -> Int [{ }] [{ }] { return 1; }; return 0;")
    , ("three segment type is named", "fn f(x: a::b::Point) -> Int [{ }] [{ }] { return 1; }; return 0;")
    , ("generic arguments on a path", "struct Vec<T> { x: T }; fn f(v: geo::Vec<Int>) -> Int [{ }] [{ }] { return 1; }; return 0;")
    , ("match arms written with a path", "enum Shape { Circle { r: Int }, Dot }; s = Shape::Circle { r: 3 }; x = 0; match s { geo::Shape::Circle { r: r } => { x = r; }, geo::Shape::Dot => { x = 1; }, }; return x;")
    , ("bound written with a path", "trait Seq { fn size(self: &Self) -> Int [{ }] [{ }]; }; fn g<S: geo::Seq>(x: S) -> Int [{ }] [{ }] { return 0; }; return 0;")
    , ("qualified call with a path", "struct S { x: Int }; impl S { fn get(self: &Self) -> Int [{ }] [{ }] { return self.x; }; }; s = S { x: 1 }; return <geo::S>::get(s);")
    , ("enum shadowed by an enum", "enum E { A, B }; enum E { C }; e = E::C; return 0;")
    , ("struct shadowed by a struct", "struct S { x: Int }; struct S { y: Int }; s = S { y: 2 }; return s.y;")
    ]

accumulatingImplParity :: IO TestResult
accumulatingImplParity = do
    results <- forM sources $ \source -> case seedPlainData source of
        Left e -> pure (Just ("P0 rejected the generated-impl control: " ++ e))
        Right expected -> do
            actual <- tersusPlain source
            pure (testAssertEq actual (Right expected))
    pure (firstFailure results)
  where
    sources =
        [ "struct S { first: Int, middle: Bool, last: Byte }; impl Eq for S { }; impl Clone for S { }; return 0;"
        , "enum E { Empty, Pair { left: Int, right: Bool }, Last { value: Byte } }; impl Eq for E { }; impl Clone for E { }; return 0;"
        , "struct Tree { left: List<Tree>, right: List<Tree> }; impl Eq for Tree { }; impl Clone for Tree { }; return 0;"
        , "enum Tree { Branch { left: List<Tree>, right: List<Tree> }, Leaf }; impl Eq for Tree { }; impl Clone for Tree { }; return 0;"
        ]

snippetParity :: IO TestResult
snippetParity = do
    results <- forM snippets $ \(name, source) -> do
        plain <- compareWith seedPlainData tersusPlain source
        pure (fmap ((name ++ ": ") ++) plain)
    located <- forM locatedSnippets $ \(name, source) -> do
        result <- compareSource tersusData source
        pure (fmap ((name ++ " (located): ") ++) result)
    pure (firstFailure (results ++ located))

-- The snippets also read with the libraries in front and statement places kept, as the pipeline
-- reads a program: the located readings are the expensive ones for the interpreted tool, so a
-- subset with several statements (where Marks fall) stands for the rest; the whole corpus below
-- is located throughout.
locatedSnippets :: [(String, String)]
locatedSnippets =
    [ (name, source)
    | name <- [ "integer and arithmetic", "struct definition and literal", "enum and match statement"
              , "for range", "function with contract", "trait and impl", "standard Eq impl", "proof statements" ]
    , Just source <- [lookup name snippets]
    ]
    ++
    [ ("generated recursive Eq source positions", "enum Tree { Many { xs: List<Tree> }, Leaf }; impl Eq for Tree { }; return 0;")
    , ("generated recursive Clone source positions", "enum Tree { Many { xs: List<Tree> }, One { child: Box<Tree> }, Leaf }; impl Clone for Tree { }; return 0;")
    , ("import is not linked", "import geo; return 0;")
    , ("imports with alias and names are not linked", "import geo::shapes as G { Circle }; import units; return 0;")
    , ("empty import name list", "import geo { }; return 0;")
    ]

-- A program with imports is parsed whole by the frontend and then refused, not read as a package
importsVerdict :: IO TestResult
importsVerdict = pure $ testAssertEq (writeData (case parseStandalone "import geo; import geo::Point as P { x }; return 0;" of { Ok ss -> Right ss; Error e -> Left e }))
    (Left "import geo (in module  file <source>:1): package \"geo\" is not configured for standalone source")


firstFailure :: [TestResult] -> TestResult
firstFailure [] = Nothing
firstFailure (Nothing : xs) = firstFailure xs
firstFailure (e : _) = e

responseVerdicts :: IO TestResult
responseVerdicts = pure $ case A.writeParsed [] of
    Error e -> Just e
    Ok ast -> firstFailure
        [ testAssertEq (TersusParser.parserResponse ExitSuccess ast "") (Right ast)
        , testAssertEq (failed (TersusParser.parserResponse (ExitFailure 9) ast "process failure")) True
        , testAssertEq (failed (TersusParser.parserResponse ExitSuccess (ast ++ "0\n") "")) True
        , testAssertEq (failed (TersusParser.parserResponse ExitSuccess "" "")) True
        , testAssertEq (TersusParser.parserResponse ExitSuccess "1\n" "refused\n") (Left "refused")
        ]
  where
    failed (Left _) = True
    failed _ = False

fragmentEnds :: IO TestResult
fragmentEnds = pure $ firstFailure
    [ testAssertEq (Fragment.parseExpression "1") (Right (Val (VInt 1)))
    , testAssertEq (Fragment.parseExpression "1 // comment") (Right (Val (VInt 1)))
    , testAssertEq (Fragment.parseStatement "return 1") (Right (Return (Val (VInt 1))))
    , testAssertEq (Fragment.parseStatement "return 1 // comment") (Right (Return (Val (VInt 1))))
    , rejectedAt "line 1:2:" (Fragment.parseExpression "1;")
    , rejectedAt "line 1:2:" (Fragment.parseExpression "1; // comment")
    , rejectedAt "line 1:2:" (Fragment.parseExpression "1; 2")
    , rejectedAt "line 1:9:" (Fragment.parseStatement "return 1;")
    , rejectedAt "line 1:9:" (Fragment.parseStatement "return 1; return 2")
    , rejectedAt "line 1:4:" (Fragment.parseExpression "1 +")
    , rejectedAt "line 2:4:" (Fragment.parseExpression "\n1 +")
    ]
  where
    rejectedAt position result = case result of
        Left e | ParserSeed.toolFailure e -> Just e
               | otherwise -> testAssertTrue (position `isPrefixOf` e)
        Right _ -> Just "a strict native fragment accepted trailing input"

constructorConditions :: IO TestResult
constructorConditions = pure $ firstFailure
    [ testAssertEq (Fragment.parseStatementBlock "struct P { x: Int }; if P { }; while P { };")
        (Right [StructDef "P" [] [("x", TInt)] [], If (Var "P") [] [], While (Var "P") [] Nothing []])
    , case Fragment.parseStatementBlock "struct P { x: Int }; if P { }; x =;" of
        Left e | ParserSeed.toolFailure e -> Just e
               | otherwise -> testAssertTrue ("expected a name" `isInfixOf` e && not ("lacks field" `isInfixOf` e))
        Right _ -> Just "a later malformed assignment was accepted"
    ]

noArenaCopies :: IO TestResult
noArenaCopies = do
    emitter <- cachedEmitter
    pure $ case emitter of
        Error e -> Just e
        Ok _ -> case TersusParser.ownedParserProgram of
            Error e -> Just e
            Ok program -> case Map.lookup "parser$syntax$syntax$nameLedExpr" (M.progFunctions program) of
                Nothing -> Just "nameLedExpr is missing"
                Just fn -> testAssertEq
                    [operand | body <- Map.elems (M.fnBlocks fn), M.Assign _ (M.CopyOf operand) <- M.blockStatements body, operandType fn operand == Just (TNamed "parser$syntax$syntax$St" [])]
                    []
  where
    operandType fn operand = case operand of
        M.Copy local -> M.localType <$> Map.lookup local (M.fnLocals fn)
        M.Move local -> M.localType <$> Map.lookup local (M.fnLocals fn)
        _ -> Nothing

largeConstructorFallback :: IO TestResult
largeConstructorFallback = pure $ testAssertEq
    (Fragment.parseStatementBlock ("struct P { x: Int };\n" ++ concat ["x" ++ show i ++ " = P;\n" | i <- [0 :: Int .. 1023]]))
    (Right (StructDef "P" [] [("x", TInt)] [] : [Assign ("x" ++ show i) (Var "P") | i <- [0 :: Int .. 1023]]))

contractedFunctionTypes :: IO TestResult
contractedFunctionTypes = do
    result <- TersusParser.parseFileNative emptyDecls $ unlines
        [ "struct Callbacks { cb: fn(x: Int, Bool) -> Int [{ affirm x > 0; }] [{ affirm return > x; }] };"
        , "fn make() -> (fn(x: Int, Bool) -> Int [{ affirm x > 0; }] [{ affirm return > x; }]) [{ affirm true; }] [{ affirm true; }] ~ { return 0; };"
        , "struct Envelope<T> { value: T };"
        , "struct Nested { outer: fn(Int) -> fn(Int) -> Int [{ affirm true; }], inner: fn(Int) -> (fn(Int) -> Int [{ affirm true; }]),"
        , "                generic: Envelope<fn(Int) -> Int [{ affirm true; }]> };"
        ]
    case result of
        Right (parsed, decls) -> case fileBody parsed of
            [StructDef "Callbacks" [] [("cb", cb)] [], Assign "make" (Val (VFunct [] [_] [_] (NativeFunct (Signature [] ret [] [] [] []) _ _) [])),
                StructDef "Envelope" ["T"] [("value", TParam "T")] [],
                StructDef "Nested" [] [("outer", outer), ("inner", inner), ("generic", generic)] []] -> do
                    roundTrip <- TersusParser.parseFileNative decls "return 0;"
                    pure $ firstFailure
                        [ testAssertEq (cb, ret, outer, inner, generic)
                            (named, named, TFnContract [TInt] thin requiresOnly, TFn [TInt] requiresOnlyType, TNamed "Envelope" [ArgType requiresOnlyType])
                        , testAssertEq (snd <$> roundTrip) (Right decls)
                        ]
            statements -> pure (Just ("unexpected contracted-type AST: " ++ show statements))
        Left e -> pure (Just e)
  where
    gt left right = FnClause ([FnWord "app", FnWord "Gt", FnWord "2"] ++ left ++ right)
    var n = [FnWord "name", FnName n]
    named = TFnContract [TInt, TBool] TInt (FnContract ["x", ""] [gt (var "x") [FnWord "int", FnWord "0"]] [gt (var "return") (var "x")])
    thin = TFn [TInt] TInt
    requiresOnly = FnContract [""] [FnClause [FnWord "bool", FnWord "true"]] []
    requiresOnlyType = TFnContract [TInt] TInt requiresOnly

rejectFunctionTypeContracts :: IO TestResult
rejectFunctionTypeContracts = fmap firstFailure $ forM cases $ \(suffix, wanted) -> do
    result <- TersusParser.parseFileNative emptyDecls ("fn use(f: fn(x: Int) -> Int " ++ suffix ++ ") -> Int ~ { return 0; };")
    pure $ case result of
        Left e | wanted `isInfixOf` e -> Nothing
        Left e -> Just ("expected " ++ wanted ++ ", got: " ++ e)
        Right _ -> Just ("unexpectedly parsed function type suffix: " ++ suffix)
  where
    cases =
        [ ("", "needs a contract")
        , ("[{ define p = 0; }]", "only supports affirm")
        , ("[{ affirm x / 2 > 0; }]", "unsupported proof")
        , ("[{ affirm x > 0 || x < 0; }]", "proof is not made of")
        ]

wireFunctionTypeContracts :: TestResult
wireFunctionTypeContracts = case File.writeFileRequest emptyDecls "" of
    Error e -> Just e
    Ok text -> firstFailure [rejected text decl want | (decl, want) <- cases]
  where
    rejected text decl want =
        case File.readFileRequest (unlines [if line == "selfType none" then "selfType some " ++ decl else line | line <- lines text]) of
            Error e | want `isInfixOf` e -> Nothing
            Error e -> Just ("expected " ++ want ++ ", got: " ++ e)
            Ok _ -> Just ("unexpectedly parsed wire type: " ++ decl)
    cases =
        [ ("fnc 1 int int 0 0 0", "names do not match")
        , ("fnc 2 int int int 2 \"x\" \"x\" 0 0", "parameter names repeat")
        , ("fnc 0 int 0 1 0 0", "clause with no tokens")
        , ("fnc 0 int 0 1 1 q word 0", "a name was expected")
        , ("fnc 1 var -1 int 1 \"x\" 0 0", "negative or overflowing")
        ]

boxedDeclarationTransport :: IO TestResult
boxedDeclarationTransport = do
    result <- TersusParser.parseFileNative input "return 0;"
    pure (testAssertEq (fmap (declFieldTypes . snd) result) (Right fields))
  where
    contract = FnContract [] [FnClause [FnWord "list", FnWord "0007", FnWord "closure", FnName "x"]] []
    ty = TNamed "Holder" [ArgType (TBoxedClosure True (TFn [] (TFnContract [] TInt contract)))]
    fields = Map.singleton "Container" [("callback", ty)]
    input = emptyDecls{declFieldTypes = fields}

testParser :: Test
testParser = TestList "testParser"
    [ TestCase "native stdout roundtrip and exact equality" (compareWith seedPlainData tersusPlain "return 1;\n")
    , TestCase "thin function returns keep their declaration contracts byte-for-byte"
        (compareWith seedPlainData tersusPlain "fn thin() -> fn(Int) -> fn(Int) -> Int [{ affirm true; }] [{ affirm true; }] ~ { return 0; };")
    , TestCase "function type contracts survive AST and declaration transport" contractedFunctionTypes
    , TestCase "native parser preserves opaque clauses in boxed closure declaration transport" boxedDeclarationTransport
    , TestCase "function type contracts reject unsupported proof syntax" rejectFunctionTypeContracts
    , testCase "malformed function type contracts are rejected in declaration transport" wireFunctionTypeContracts
    , TestCase "large located arena exceeds former recursive stack limit" (compareWith seedData tersusData (concat ["x" ++ show i ++ " = " ++ show i ++ ";\n" | i <- [0 :: Int .. 4095]] ++ "return 0;\n"))
    , TestCase "many function-body arenas retain canonical order" (compareWith seedData tersusData (concat ["fn f" ++ show i ++ "() -> Int ~ { return " ++ show i ++ "; };\n" | i <- [0 :: Int .. 255]] ++ "return 0;\n"))
    , TestCase "native response framing and OS failures" responseVerdicts
    , TestCase "native fragments preserve strict ends and original source coordinates" fragmentEnds
    , TestCase "constructor-name conditions retain variable ASTs and later errors" constructorConditions
    , TestCase "diagnostic observation borrows the parser state without copying its arena" noArenaCopies
    , TestCase "many known-constructor variables preserve exact fallback ASTs" largeConstructorFallback
    , TestCase "imports are not linked yet" importsVerdict
    , TestCase "generated Eq and Clone retain ordered fields, variants and recursive prefixes" accumulatingImplParity
    , TestCase "generated snippet parity" snippetParity
    , TestCase "emitter helper corpus uses its program entry and proves requested source observation" preparedEmitterHelper
    , TestList "whole corpus parity"
        [TestCase (show batch ++ "/4") (corpusParity batch) | batch <- [1 .. 4]]
    ]
