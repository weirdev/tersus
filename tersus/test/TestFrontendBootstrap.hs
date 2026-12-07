-- REPLACING_HASKELL.md, "The frontend seed": F0 is the elaborator written in Tersus built from pinned IR, F1 the
-- elaborator as it is now elaborated by F0, and F2 the same elaborated by F1.
module TestFrontendBootstrap (testFrontendBootstrap, frontendCheckAuthority, frontendCheckWorker) where

import Control.Concurrent.MVar (MVar, modifyMVar, newMVar)
import Control.Exception (bracket, evaluate)
import Control.Monad (forM_, when)
import qualified Data.ByteString as B
import Data.Char (isHexDigit)
import Data.List (isInfixOf)
import qualified Data.Map.Strict as Map
import System.Directory (copyFile, createDirectory, doesFileExist, getModificationTime, getTemporaryDirectory, listDirectory, removeDirectoryRecursive, removeFile, setModificationTime)
import System.Environment (getEnvironment, getExecutablePath, lookupEnv, setEnv, unsetEnv)
import System.Exit (ExitCode (..))
import System.FilePath (takeFileName, (</>))
import System.IO (hClose, hPutStr)
import System.IO.Unsafe (unsafePerformIO)
import System.Process (CreateProcess (env), proc)
import System.Timeout (timeout)

import CacheLock (openTempFileCloexec)
import qualified Cli
import Differential (Answers, Asked (..), Outcome (..), Unit (..), bootstrapFrontend, compareAnswers, executableCandidate, unitRequests)
import qualified Modules as Mod
import ElaborateRequest (Extraction (..), LoadKind (..), LoadRequest (..), LoadResponse (..), Request (..), Response (..), writeLoadRequest)
import qualified FileParserProtocol as File
import Syntax (Expression (..), Statement (..), Value (..))
import ElaboratorNative (frontendStage, frontendStageIsSeed)
import ElaboratorTool (frontendSources, frontendToolFailure, nativeElaborator, nativeLoader)
import LibPackage (compileLibPackageWith, libPackage, libPackageWith)
import MirHousekeeping (emitterEntry, toolProgram, toolProgramWith, validationEntry)
import Native (cacheDirectory, cachedProgramIfPresent, cachedProgramIfPresentWithArtifacts, readProcessOutput, runCommandWithInputFull, runWithInputFull)
import ParsedFile (emptyDecls)
import Pipeline (checkSourceInput)
import qualified AstData as A
import DataCodec (Token (..), tokenize)
import PreludeSource (frontendSeedSha256, frontendSeedSources)
import Seed (cachedFrontendSeed, frontendSeedBytes, frontendSeedHash)
import TestHarness
import Utils

testFrontendBootstrap :: Test
testFrontendBootstrap =
    TestList "testFrontendBootstrap"
        [ testCase "the seed pin is a SHA-256 digest" (testAssertTrue (length frontendSeedSha256 == 64 && all isHexDigit frontendSeedSha256))
        , testCase "the pin records the elaborator's sources as they are (a change to them comes with a new seed)" $
            testAssertEq frontendSources (Ok frontendSeedSources)
        -- (each waits for stage 1, which one of them builds, and then they elaborate side by side; stage 1 is built
        -- first, as the longest step, and the refusals, which change the process's environment, run alone after them)
        , TestParallel "stages"
            [ TestCase "stage 1 answers the requests of the elaborator and the compiler libraries as the seed does" (stageAgrees 1)
            , TestCase "stage 2 answers the requests of the elaborator and the compiler libraries as the seed does" (stageAgrees 2)
            , TestCase "stage 2 is stage 1: stage 1 elaborates the elaborator as the seed does" stagesFixpoint
            , TestCase "the host's programs elaborated by stage 1 are the ones the seed gives" toolsAgree
            ]
        , TestCase "the seed and the stages are kept in the cache" kept
        , TestCase "the frontend seed's parse mode matches the parser seed across all request protocols" frontendParseModeAgrees
        , TestCase "the frontend seed's builtins mode matches BuiltinTable and builtins default agrees with explicit tables" frontendBuiltinsAgrees
        , TestCase "the frontend seed's snapshot mode matches Modules.captureFilesystemInput across packages, standalone files, and stdin" frontendSnapshotAgrees
        , TestCase "a source graph rechecks the explicit override before reusing F0" warmGraphOverride
        , TestCase "check retries explicit F0 in one process without sharing legacy std failures" frontendCheckAuthority
        , TestCase "a missing or corrupt seed is refused, and an elaborator that fails refuses the module" refusals
        ]

warmGraphOverride :: IO TestResult
warmGraphOverride = withScratch $ \home -> do
    frontend <- cachedFrontendSeed
    seed <- frontendSeedBytes
    case (frontend, seed) of
        (Ok f0, Ok bytes) | not (B.null bytes) -> do
            let dir = home </> "tersus"
                override = home </> "frontend.ll"
                options = Mod.defaultLoadOptions{Mod.noPrelude = True}
                graph source = evaluate $ Cli.runPackageFiles Cli.noWorld Cli.Assumptions
                    (Mod.sourceSnapshot options source)
                expected = Ok (("No assumptions", ""), [])
            createDirectory dir
            copyFile f0 (dir </> takeFileName f0)
            B.writeFile override bytes
            modified <- getModificationTime override
            withEnv [("XDG_CACHE_HOME", Just home), ("TERSUS_FRONTEND_SEED_FILE", Just override)] $ do
                before <- graph "return 1;"
                B.writeFile override (B.cons (B.head bytes + 1) (B.tail bytes))
                setModificationTime override modified
                corrupt <- graph "return 2;"
                removeFile override
                missing <- graph "return 3;"
                B.writeFile override bytes
                repaired <- graph "return 4;"
                pure $ firstFailure
                    [ testAssertEq before expected
                    , testAssertErrorContains "Elaborator tool failure: The frontend bootstrap seed" corrupt
                    , testAssertErrorContains "does not match bootstrap/frontend.sha256" corrupt
                    , testAssertErrorContains "Elaborator tool failure: Could not verify the frontend bootstrap seed" missing
                    , testAssertErrorContains "could not read it" missing
                    , testAssertEq repaired expected
                    ]
        (Error e, _) -> pure (Just e)
        (_, Error e) -> pure (Just e)
        _ -> pure (Just "empty frontend seed")

frontendCheckAuthority :: IO TestResult
frontendCheckAuthority = withScratch $ \home -> do
    seed <- frontendSeedBytes
    cache <- cacheDirectory
    case (seed, cache) of
        (Error e, _) -> pure (Just e)
        (_, Error e) -> pure (Just e)
        (Ok bytes, Ok source) -> do
            let warm = home </> "warm"
                cold = home </> "cold"
                input = home </> "verified-frontend.ll"
            B.writeFile input bytes
            copyTools (const True) source warm
            ready <- worker "warm" warm input
            case ready of
                Just e -> pure (Just e)
                Nothing -> do
                    copyTools (/= "frontend-seed-" ++ frontendSeedHash) (warm </> "tersus") cold
                    worker "legacy-failure" cold input
  where
    copyTools keep source home = do
        let target = home </> "tersus"
        createDirectory home
        createDirectory target
        createDirectory (home </> "tmp")
        names <- listDirectory source
        forM_ (filter keep names) $ \name -> do
            let input = source </> name
                output = target </> name
            regular <- doesFileExist input
            when regular $ do
                copyFile input output
                getModificationTime input >>= setModificationTime output
    worker mode home seed = do
        self <- getExecutablePath
        inherited <- getEnvironment
        let settings = [("XDG_CACHE_HOME", home), ("TMPDIR", home </> "tmp"),
                        ("TERSUS_FRONTEND_SEED_FILE", home </> "frontend.ll")]
            environment = settings ++ filter ((`notElem` map fst settings) . fst) inherited
            command = (proc self ["--frontend-check-worker", mode, home, seed, "+RTS", "-N2", "-RTS"]){env = Just environment}
        result <- timeout (1500 * 1000000) (readProcessOutput command "")
        pure $ case result of
            Just (ExitSuccess, _, _) -> Nothing
            Just (_, out, err) -> Just (mode ++ " frontend check worker: " ++ out ++ err)
            Nothing -> Just (mode ++ " frontend check worker timed out")

frontendCheckWorker :: String -> FilePath -> FilePath -> IO TestResult
frontendCheckWorker mode home seed = do
    bytes <- B.readFile seed
    let entry = home </> "entry.tersus"
        override = home </> "frontend.ll"
        check = checkSourceInput Mod.defaultLoadOptions entry Nothing >>= evaluate
        restore = B.writeFile override bytes
    writeFile entry "return 0;"
    case mode of
        "warm" -> do
            restore
            first <- check
            case first of
                Error e -> pure (Just ("initial scoped check: " ++ e))
                Ok () -> do
                    modified <- getModificationTime override
                    B.writeFile override (B.cons (B.head bytes + 1) (B.tail bytes))
                    setModificationTime override modified
                    corrupt <- check
                    removeFile override
                    missing <- check
                    restore
                    repaired <- check
                    implicit <- withEnv [("TERSUS_FRONTEND_SEED_FILE", Nothing)] check
                    writeFile entry "fn bad() -> Int { affirm 1 = 2; return 0; }; return bad();"
                    failedProof <- check
                    implicitProof <- withEnv [("TERSUS_FRONTEND_SEED_FILE", Nothing)] check
                    pure $ firstFailure
                        [ testAssertErrorContains "does not match bootstrap/frontend.sha256" corrupt
                        , testAssertErrorContains "Could not verify the frontend bootstrap seed" missing
                        , testAssertErrorContains "could not read it" missing
                        , testAssertEq repaired (Ok ())
                        , testAssertEq implicit (Ok ())
                        , testAssertErrorContains "Could not prove:" failedProof
                        , testAssertEq implicitProof failedProof
                        ]
        "legacy-failure" -> do
            present <- cachedProgramIfPresent "frontend-seed" frontendSeedHash
            case present of
                Ok Nothing -> do
                    failed <- evaluate libPackage
                    case failed of
                        Error e | override `isInfixOf` e && "could not read it" `isInfixOf` e -> do
                            restore
                            repaired <- check
                            shared <- evaluate (libPackageWith (const (NotLoaded "scoped check did not initialize std")))
                            legacy <- evaluate libPackage
                            pure $ firstFailure
                                [ testAssertEq repaired (Ok ())
                                , case shared of Ok _ -> Nothing; Error err -> Just err
                                , testAssertEq (mapResult (const ()) legacy) (Error e)
                                ]
                        Error e -> pure (Just ("wrong legacy std failure: " ++ e))
                        Ok _ -> pure (Just "legacy std unexpectedly loaded without F0")
                other -> pure (Just ("expected no cached F0 at worker start: " ++ show other))
        _ -> pure (Just ("unknown frontend check worker: " ++ mode))

-- (with a cache of its own, so that the seed in the shared cache is not what answers)
refusals :: IO TestResult
refusals = withScratch $ \home -> do
    (corrupt, handle) <- openTempFileCloexec home "frontend.ll"
    hPutStr handle "; not the seed\n"
    hClose handle
    corrupted <- withEnv [("XDG_CACHE_HOME", Just home), ("TERSUS_FRONTEND_SEED_FILE", Just corrupt)] cachedFrontendSeed
    missing <- withEnv [("XDG_CACHE_HOME", Just home), ("TERSUS_FRONTEND_SEED_FILE", Just (home </> "absent.ll"))] cachedFrontendSeed
    let sampleReq = Request (Mod.ModuleId "main" Nothing) False False NoInterface [] [] [] [[Return (Val (VInt 1))]]
    pure $ firstFailure
        [ refused "a corrupt seed" "does not match bootstrap/frontend.sha256" corrupted
        , refused "a missing seed" "frontend bootstrap seed" missing
        , case nativeElaborator (home </> "absent-elaborator") sampleReq of
            Refused e | frontendToolFailure e -> Nothing
            _ -> Just "an elaborator that cannot run did not refuse the module as a tool failure"
        , case nativeLoader (home </> "absent-elaborator") (Mod.loadRequest LoadGraph (Mod.sourceSnapshot Mod.defaultLoadOptions "return 1;")) of
            NotLoaded e | frontendToolFailure e -> Nothing
            _ -> Just "an elaborator that cannot run did not refuse the load as a tool failure"
        ]
  where
    refused what expected built = case built of
        Ok exe -> Just (what ++ " was built: " ++ exe)
        Error e
            | expected `isInfixOf` e -> Nothing
            | otherwise -> Just (what ++ " was refused for another reason: " ++ e)

-- The requests of the elaborator's own package and of the compiler libraries, with the seed's answers: asked once, while
-- stage 1 is built
{-# NOINLINE seedRequests #-}
seedRequests :: MVar (Maybe (Result [(Asked, Answers)] String))
seedRequests = unsafePerformIO (newMVar Nothing)

requestsOfTheSeed :: IO (Result [(Asked, Answers)] String)
requestsOfTheSeed = modifyMVar seedRequests $ \known -> case known of
    Just requests -> pure (known, requests)
    Nothing -> do
        own <- unitRequests bootstrapFrontend (EmbeddedPackage "lib/elaborate/elaborate.tersus")
        libraries <- unitRequests bootstrapFrontend Libraries
        let requests = own `bindResult` \a -> mapResult (a ++) libraries
        _ <- evaluate (either length length (case requests of Ok r -> Right r; Error e -> Left e))
        pure (Just requests, requests)

-- (stage 2 is stage 1's executable when the fixpoint holds, and a stage built from the seed's own IR is the seed: then
-- there is nothing to ask it)
stageAgrees :: Int -> IO TestResult
stageAgrees n = do
    stage <- frontendStage n
    one <- frontendStage 1
    seed <- frontendStageIsSeed n
    case (stage, one) of
        (Error e, _) -> pure (Just ("stage " ++ show n ++ ": " ++ e))
        (_, Error e) -> pure (Just ("stage 1: " ++ e))
        (Ok (exe, _), Ok (stageOne, _))
            | seed || (n > 1 && exe == stageOne) -> pure Nothing
            | otherwise -> do
                requests <- requestsOfTheSeed
                case requests of
                    Error e -> pure (Just ("the requests: " ++ e))
                    Ok answered
                        | null answered -> pure (Just "no requests")
                        | otherwise -> firstFailure <$> sequence [agree exe rq reference | (rq, reference) <- answered]
  where
    agree exe rq reference = do
        answer <- executableCandidate exe rq
        pure $ case answer of
            Ok response -> case compareAnswers reference response of
                Agree -> Nothing
                outcome -> Just (exe ++ " answered a request differently: " ++ show outcome)
            Error e -> Just (exe ++ " did not answer a request: " ++ e)

stagesFixpoint :: IO TestResult
stagesFixpoint = do
    one <- frontendStage 1
    two <- frontendStage 2
    pure $ case (one, two) of
        (Ok (_, a), Ok (_, b)) | a == b -> Nothing
        (Ok _, Ok _) -> Just "stage 1 elaborates the elaborator differently from the seed"
        (Error e, _) -> Just ("stage 1: " ++ e)
        (_, Error e) -> Just ("stage 2: " ++ e)

toolsAgree :: IO TestResult
toolsAgree = do
    one <- frontendStage 1
    seed <- frontendStageIsSeed 1
    case one of
        Error e -> pure (Just ("stage 1: " ++ e))
        Ok _ | seed -> pure Nothing
        -- (the compiler libraries stage 1 elaborates, once for every tool)
        Ok (exe, _) -> do
            let libraries = compileLibPackageWith (nativeLoader exe)
            firstFailure <$> boundedConcurrently 2 [same exe libraries entry | entry <- entries]
  where
    entries = [emitterEntry, "lib/mir/mir_verify/mir_verify.tersus", "lib/mir/mir_erase/mir_erase.tersus", "lib/ast_reader/ast_reader.tersus", validationEntry]
    same exe libraries entry = do
        pair <- boundedConcurrently 2
            [ Left <$> evaluate (toolProgramWith (nativeLoader exe) libraries entry)
            , Right <$> evaluate (toolProgram entry)
            ]
        pure $ case pair of
            [Left (Ok a), Right (Ok b)] | a == b -> Nothing
            [Left (Ok _), Right (Ok _)] -> Just (entry ++ ": elaborated by stage 1, it is another program")
            [Left (Error e), _] -> Just (entry ++ " elaborated by stage 1: " ++ e)
            [_, Right (Error e)] -> Just (entry ++ ": " ++ e)
            _ -> Just (entry ++ ": incomplete comparison")

kept :: IO TestResult
kept = do
    seed <- cachedProgramIfPresent "frontend-seed" frontendSeedHash
    one <- frontendStage 1
    stage <- case one of
        Ok (_, key) -> cachedProgramIfPresentWithArtifacts [".ll"] "frontend" key
        Error e -> pure (Error e)
    pure $ case (seed, stage) of
        (Ok (Just _), Ok (Just _)) -> Nothing
        (Ok Nothing, _) -> Just "the seed is not in the cache"
        (_, Ok Nothing) -> Just "stage 1 or its IR is not in the cache"
        (Error e, _) -> Just e
        (_, Error e) -> Just e

frontendParseModeAgrees :: IO TestResult
frontendParseModeAgrees = do
    frontend <- cachedFrontendSeed
    case frontend of
        Error e -> pure (Just ("frontend seed: " ++ e))
        Ok f0 -> do
            let sample = "import foo::bar { baz };\nstruct S { x: Int };\nfn f(s: S) -> Int { return s.x + 1; };\nreturn f(S { x: 41 });\n"
                badSample = "fn f( -> Int { return 1; };\n"
                fragmentReq kind src =
                    mapResult (\fileInput -> "tersus-fragment-parse 1\nfragment " ++ kind ++ "\n" ++ drop (length "tersus-file-parse 1\n") fileInput)
                        (File.writeFileRequest emptyDecls src)
                streamReq locate segs =
                    let encoded = map encodeUtf8 segs
                     in "tersus-parse 1\n" ++ (if locate then "1 " else "0 ") ++ show (length encoded) ++ "\n"
                            ++ concatMap (\s -> show (length s) ++ "\n" ++ s) encoded
                runReq label input check = do
                    (code, out, err) <- runCommandWithInputFull f0 ["parse"] input
                    pure (check label code out err)
                req label encoded check = case encoded of
                    Error e -> pure (Just (label ++ ": request encode failed: " ++ e))
                    Ok input -> runReq label input check
                okAst label code out err = case (code, err) of
                    (ExitSuccess, "") -> case A.readParsed out of
                        Ok _ -> Nothing
                        Error e -> Just (label ++ ": invalid AST: " ++ e)
                    _ -> Just (label ++ ": failed: " ++ show (code, err))
                okFile label code out err = case (code, err) of
                    (ExitSuccess, "") -> case File.readParsedFile out of
                        Ok _ -> Nothing
                        Error e -> Just (label ++ ": invalid parsed file: " ++ e)
                    _ -> Just (label ++ ": failed: " ++ show (code, err))
                okImports label code out err = case (code, err) of
                    (ExitSuccess, "") -> case File.readImportPrefix out of
                        Ok [_] -> Nothing
                        other -> Just (label ++ ": unexpected import prefix: " ++ show other)
                    _ -> Just (label ++ ": failed: " ++ show (code, err))
                okNames label code out err = case (code, err) of
                    (ExitSuccess, "") -> case File.readDeclarationNames out of
                        Ok names | "S" `elem` names -> Nothing
                        other -> Just (label ++ ": unexpected declaration names: " ++ show other)
                    _ -> Just (label ++ ": failed: " ++ show (code, err))
                refused label code out err = case code of
                    ExitSuccess | out == "1\n" && not (null err) -> Nothing
                    ExitFailure _ -> Nothing
                    _ -> Just (label ++ ": expected refusal, got " ++ show (code, take 80 out, err))
            firstFailure <$> sequence
                [ req "file-parse ok" (File.writeFileRequest emptyDecls sample) okFile
                , req "file-parse syntax error" (File.writeFileRequest emptyDecls badSample) refused
                , req "import-prefix" (File.writeImportPrefixRequest sample) okImports
                , req "declaration-names" (File.writeDeclarationNamesRequest sample) okNames
                , req "fragment expression" (fragmentReq "expression" "1 + 2 * 3") okFile
                , req "fragment statement" (fragmentReq "statement" "return 1") okFile
                , runReq "stream parse" (streamReq True ["fn g(n: Int) -> Int { return n; };", "return g(7);"]) okAst
                , runReq "bad parse header" "not-a-parser-header\n" refused
                ]

frontendBuiltinsAgrees :: IO TestResult
frontendBuiltinsAgrees = do
    frontend <- cachedFrontendSeed
    checkedIn <- readFile "lib/data/builtins.ast"
    case frontend of
        Error e -> pure (Just ("frontend seed: " ++ e))
        Ok f0 -> do
            (code, out, err) <- runCommandWithInputFull f0 ["builtins"] ""
            if code /= ExitSuccess || not (null err)
                then pure (Just ("frontend builtins mode failed: " ++ show code ++ ": " ++ err))
                else if out /= checkedIn
                    then pure (Just ("frontend builtins output differed from lib/data/builtins.ast (" ++ show (length (lines out)) ++ " vs " ++ show (length (lines checkedIn)) ++ " lines)"))
                    else do
                        let resolver = Mod.resolverFromFiles [("main.tersus", "fn add(a: Int, b: Int) -> Int { return a + b; }; return add(20, 22);")]
                            rq = LoadRequest LoadPackage False resolver (Just ("main.tersus", True)) []
                        case writeLoadRequest rq of
                            Error e -> pure (Just ("writeLoadRequest: " ++ e))
                            Ok defaultReq -> do
                                let explicitReq = replaceDefaultWithExplicit checkedIn defaultReq
                                got <- runWithInputFull f0 defaultReq
                                want <- runWithInputFull f0 explicitReq
                                pure $ if got == want
                                    then Nothing
                                    else Just ("builtins default diverged from explicit builtins block\nGOT: " ++ show got ++ "\nWANT: " ++ show want)
  where
    replaceDefaultWithExplicit table text =
        let (before, rest) = break (== "builtins default") (lines text)
            tableLines = lines table
         in case rest of
                "builtins default" : after ->
                    unlines (before ++ ["builtins", "data " ++ show (length tableLines)] ++ tableLines ++ after)
                _ -> text

frontendSnapshotAgrees :: IO TestResult
frontendSnapshotAgrees = do
    frontend <- cachedFrontendSeed
    case frontend of
        Error e -> pure (Just ("frontend seed: " ++ e))
        Ok f0 -> firstFailure <$> sequence
            [ checkCase f0 "standalone example" Mod.defaultLoadOptions "examples/arithmetic.tersus" Nothing
            , checkCase f0 "ast_reader package" Mod.defaultLoadOptions "lib/ast_reader/ast_reader.tersus" Nothing
            , checkCase f0 "emitter package" Mod.defaultLoadOptions "lib/mir/emit/emit.tersus" Nothing
            , checkCase f0 "stdin source" Mod.defaultLoadOptions{Mod.noPrelude = True} "<stdin>.tersus" (Just "return 42;")
            , checkCase f0 "missing file" Mod.defaultLoadOptions "no_such_snapshot_entry.tersus" Nothing
            ]
  where
    checkCase f0 label opts entry src = do
        host <- Mod.captureFilesystemInput opts entry src
        case host of
            Left err -> pure (Just (label ++ ": host capture failed: " ++ err))
            Right (resolver, resolvedEntry, _) -> do
                let req = buildReq opts entry src
                (code, out, err) <- runCommandWithInputFull f0 ["snapshot"] req
                if code /= ExitSuccess || not (null err)
                    then pure (Just (label ++ ": frontend snapshot failed: " ++ show (code, err)))
                    else case parseSnapOut out of
                        Left e -> pure (Just (label ++ ": invalid snapshot reply: " ++ e))
                        Right (gotEntry, gotCanon, gotDirs, gotFiles) ->
                            pure $ firstFailure
                                [ testAssertEq gotEntry resolvedEntry
                                , testAssertEq gotCanon (Mod.resolverCanonical resolver)
                                , testAssertEq gotDirs (Mod.resolverDirs resolver)
                                , testAssertEq gotFiles (Mod.resolverFiles resolver)
                                ]
    buildReq opts entry src =
        let roots = Map.toAscList (Mod.packageRoots opts)
            rootLine = "roots " ++ show (length roots) ++ concatMap (\(k, v) -> " " ++ quoteText k ++ " " ++ quoteText v) roots
            stdLine = maybe "std none" (\p -> "std " ++ quoteText p) (Mod.installedStdRoot opts)
            entryLine = "entry " ++ quoteText entry ++ if src == Nothing then " file" else " source"
            srcBlock = case src of
                Nothing -> ""
                Just text -> let bytes = encodeUtf8 text in show (length bytes) ++ "\n" ++ bytes ++ "\n"
         in unlines
                [ "tersus-snapshot 1"
                , "noPrelude " ++ if Mod.noPrelude opts then "true" else "false"
                , rootLine
                , stdLine
                , "cwd none"
                , entryLine
                ] ++ srcBlock
    quoteText s = "\"" ++ concatMap escapeChar s ++ "\""
      where
        escapeChar '\\' = "\\\\"
        escapeChar '"' = "\\\""
        escapeChar '\n' = "\\n"
        escapeChar '\r' = "\\r"
        escapeChar '\t' = "\\t"
        escapeChar c = [c]
    tokText (Word s) = s
    tokText (Str s) = s
    tokE line = case tokenize line of
        Ok ws -> Right (map tokText ws)
        Error e -> Left e
    parseSnapOut :: String -> Either String (FilePath, Map.Map FilePath FilePath, Map.Map FilePath ([String], [String]), Map.Map FilePath String)
    parseSnapOut raw = do
        (hdr, r0) <- takeLine raw
        if hdr /= "tersus-snapshot-out 1" then Left ("bad header: " ++ hdr) else Right ()
        (lEntry, r1) <- takeLine r0
        gotEntry <- case tokE lEntry of
            Right ["entry", e] -> Right e
            _ -> Left ("bad entry line: " ++ lEntry)
        (_, r2) <- takeLine r1 -- roots
        (_, r3) <- takeLine r2 -- std
        (lCanon, r4) <- takeLine r3
        gotCanon <- parsePairs "canonical" lCanon
        (lDirs, r5) <- takeLine r4
        nDirs <- case tokE lDirs of
            Right ["dirs", n] -> readCount n
            _ -> Left ("bad dirs line: " ++ lDirs)
        (gotDirs, r6) <- parseDirs nDirs Map.empty r5
        (_, r7) <- takeLine r6 -- selected
        (lFiles, r8) <- takeLine r7
        nFiles <- case tokE lFiles of
            Right ["files", n] -> readCount n
            _ -> Left ("bad files line: " ++ lFiles)
        (gotFiles, _) <- parseFiles nFiles Map.empty r8
        Right (gotEntry, gotCanon, gotDirs, gotFiles)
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

firstFailure :: [TestResult] -> TestResult
firstFailure results = case [e | Just e <- results] of
    e : _ -> Just e
    [] -> Nothing

withScratch :: (FilePath -> IO a) -> IO a
withScratch = bracket make removeDirectoryRecursive
  where
    make = do
        tmp <- getTemporaryDirectory
        (home, handle) <- openTempFileCloexec tmp "tersus-frontend-bootstrap-test"
        hClose handle
        removeFile home
        createDirectory home
        pure home

-- (the cases of the group run one at a time, so the environment of the group's process is theirs while they run)
withEnv :: [(String, Maybe String)] -> IO a -> IO a
withEnv settings action = bracket set restore (const action)
  where
    set = mapM (\(name, value) -> do
        old <- lookupEnv name
        maybe (unsetEnv name) (setEnv name) value
        pure (name, old)) settings
    restore = mapM_ (\(name, old) -> maybe (unsetEnv name) (setEnv name) old)
