module Cli
    ( Command (..)
    , RuntimeMode (..)
    , parseCommandLine
    , parseProgramArguments
    , parseCompilerOptions
    , parseCliOptions
    , makesIr
    , World (..)
    , noWorld
    , runSourceIn
    , runSourceFiles
    , runSourceFilesNoPrelude
    , runPackageFiles
    , runProgramIn
    , readWorldFile
    , writeWorldFiles
    , runSource
    , runSourceWith
    , runSourceStreams
    , renderValue
    , usage
    , readSourceFile
    , readInputBytes
    , useUtf8
    ) where

import Data.List (intercalate)
import Data.Char (isAlphaNum, isLetter)
import qualified Data.Map.Strict as Map
import qualified Modules
import Control.Exception (IOException, try)
import GHC.IO.Handle (hDuplicate)
import System.IO
import System.IO.Unsafe (unsafePerformIO)

import ElaboratorTool (sourceLoader)
import Mir (Program, renderProgram)
import MirData (writeOwnedProgram, writeProgramWithGhosts)
import Modules (Snapshot)
import MirEval (Outcome (..), RunEnv (..), renderMirValue, runProgramEnv)
import ParsedFile (fileBody)
import Pipeline
import Types
import Syntax
import Utils

-- `Check` parses a program, lowers it to the MIR and validates that. `Run` is how a program is run: it validates it, compiles it
-- to native code (the same as `Build`, to an executable that is run and removed) and runs that. `Interpret` (`tersus eval`) runs the validated MIR with
-- the executor of MirEval instead, which is the reference that the native code is tested against and needs no compiler.
-- `Mir` prints the MIR instead, and `Owned` the MIR that native code is made from, with the owner of each value in it. `MirText` (`mir --data`)
-- prints that as data for a program to read (MirData).
-- `Llvm` prints the LLVM IR of the validated program, and `Build` compiles that to the
-- executable at the path.
-- `Assumptions` lists what the program takes on trust, which the validator does not prove.
data Command = Check | CheckAll (Maybe [String]) | Run | Interpret | Mir | MirText | GhostText | Owned | Llvm | Build FilePath | Assumptions deriving (Show, Eq)

data RuntimeMode = PortableRuntime | FreestandingRuntime Bool deriving (Show, Eq)

usage :: String
usage =
    unlines
        [ "Usage: tersus [--package-root <name>=<directory>] [--std-root <directory>] [--no-prelude] [--freestanding|--freestanding-checked] <command> <file> [-o <output>]"
        , ""
        , "Commands:"
        , "  check <file>  Parse and validate a program"
        , "  check --all <file>"
        , "                Validate every function in a program and report all refusals"
        , "  check --fn <name> [--fn <name> ...] <file>"
        , "                Validate only the named function(s) and report all refusals"
        , "  run <file> [args]"
        , "                Validate a program, compile it to native code (needs clang), run it with the arguments and print its return value"
        , "  eval <file> [args]"
        , "                Validate a program, then run its MIR with the reference interpreter (no compiler needed)"
        , "  mir <file>    Validate a program, then print its MIR"
        , "  mir --data <file>"
        , "                Validate a program, then print the MIR that native code is made from as data (see MirData)"
        , "  mir --ghost-data <file>"
        , "                Validate a program, then print its MIR before its ghosts are erased, as data for the eraser written in Tersus (lib/mir/mir_erase/mir_erase.tersus)"
        , "  owned <file>  Validate a program, then print its MIR with moves, copies and frees for native code"
        , "  llvm <file>   Validate a program, then print its LLVM IR"
        , "  assumptions <file>"
        , "                Print what the program takes on trust, which the validator does not prove: each assume, Block::assume, Block::assumeShared, extern fn and axiom"
        , "  build <file> -o <output>"
        , "                Validate a program, then compile it to an executable with clang"
        , ""
        , "Use - as the file to read the program from standard input."
        , ""
        , "llvm, build and run write the LLVM IR with the emitter that is written in Tersus (lib/mir/emit/emit.tersus; see Bootstrap), which is built with clang the"
        , "first time (from the bootstrap seed, a release asset pinned by bootstrap/emitter.sha256; $TERSUS_SEED_FILE overrides it) and kept in the cache."
        ]

-- Splits the command line into a command and the file it applies to.
parseCommandLine :: [String] -> Maybe (Command, FilePath)
parseCommandLine ("check" : rest) = parseCheckArgs False [] rest
  where
    parseCheckArgs allFlag fns ("--all" : xs)
        | not allFlag && null fns = parseCheckArgs True fns xs
        | otherwise = Nothing
    parseCheckArgs allFlag fns ("--fn" : name : xs)
        | not allFlag && not (null name) = parseCheckArgs False (fns ++ [name]) xs
        | otherwise = Nothing
    parseCheckArgs allFlag fns [file]
        | file == "--all" || file == "--fn" = Nothing
        | allFlag = Just (CheckAll Nothing, file)
        | not (null fns) = Just (CheckAll (Just fns), file)
        | otherwise = Just (Check, file)
    parseCheckArgs _ _ _ = Nothing
parseCommandLine ["run", file] = Just (Run, file)
parseCommandLine ["eval", file] = Just (Interpret, file)
parseCommandLine ["mir", file] = Just (Mir, file)
parseCommandLine ["mir", "--data", file] = Just (MirText, file)
parseCommandLine ["mir", "--ghost-data", file] = Just (GhostText, file)
parseCommandLine ["owned", file] = Just (Owned, file)
parseCommandLine ["llvm", file] = Just (Llvm, file)
parseCommandLine ["build", file, "-o", output] = Just (Build output, file)
parseCommandLine ["assumptions", file] = Just (Assumptions, file)
parseCommandLine _ = Nothing

-- The commands that make LLVM IR, and so have it written by the emitter in Tersus
makesIr :: Command -> Bool
makesIr Llvm = True
makesIr Run = True
makesIr (Build _) = True
makesIr _ = False

-- The same, with the arguments that `run` and `eval` give to the program after its file
parseProgramArguments :: [String] -> Maybe (Command, FilePath, [String])
parseProgramArguments ("run" : file : args) = Just (Run, file, args)
parseProgramArguments ("eval" : file : args) = Just (Interpret, file, args)
parseProgramArguments args = (\(command, file) -> (command, file, [])) <$> parseCommandLine args

parseCompilerOptions :: [String] -> Maybe (Modules.LoadOptions, [String])
parseCompilerOptions args = case parseCliOptions args of
    Just (PortableRuntime, opts, rest) -> Just (opts, rest)
    _ -> Nothing

parseCliOptions :: [String] -> Maybe (RuntimeMode, Modules.LoadOptions, [String])
parseCliOptions = go PortableRuntime Modules.defaultLoadOptions
  where
    go PortableRuntime options ("--freestanding" : rest) = go (FreestandingRuntime False) options rest
    go PortableRuntime options ("--freestanding-checked" : rest) = go (FreestandingRuntime True) options rest
    go (FreestandingRuntime _) _ ("--freestanding" : _) = Nothing
    go (FreestandingRuntime _) _ ("--freestanding-checked" : _) = Nothing
    go mode options ("--no-prelude" : rest)
        | not (Modules.noPrelude options) = go mode options{Modules.noPrelude = True} rest
        | otherwise = Nothing
    go mode options ("--std-root" : root : rest)
        | not (null root), Modules.installedStdRoot options == Nothing = go mode options{Modules.installedStdRoot = Just root} rest
        | otherwise = Nothing
    go mode options ("--package-root" : binding : rest) = case break (== '=') binding of
        (name, '=' : root)
            | validName name, not (null root) -> case Map.lookup name (Modules.packageRoots options) of
                Just old | Modules.normalizePath old /= Modules.normalizePath root -> Nothing
                _ -> go mode options{Modules.packageRoots = Map.insert name root (Modules.packageRoots options)} rest
        _ -> Nothing
    go _ _ ("--std-root" : []) = Nothing
    go _ _ ("--package-root" : []) = Nothing
    go mode options rest = Just (mode, options, rest)
    validName (first : rest) = (isLetter first || first == '_') && all (\c -> isAlphaNum c || c == '_') rest
    validName [] = False

-- What a program is run in, besides its source: the bytes of the standard input, and the bytes of each of its arguments (as characters from 0 to 255:
-- `Utils.encodeUtf8` for a text). An executable has its own.
data World = World
    { worldInput :: String
    , worldArgs :: [String]
    , worldFile :: FilePath -> Maybe String -- the files it can read: the contents of the file at a path, or Nothing (both as bytes)
    }

noWorld :: World
noWorld = World "" [] (const Nothing)

-- Runs a command over program source. Ok holds the text to print on success, which is
-- empty when there is nothing to report; Error holds the message for a failure.
runSource :: Command -> String -> Result String String
runSource = runSourceWith ""

-- The same for a program that has input (the bytes of the standard input, as characters from 0 to 255), which `Interpret` gives to `readByte`;
-- an executable reads its own
runSourceWith input command source = mapResult fst (runSourceStreams input command source)

-- The same with what a program wrote to the standard error too: the text for the standard output, and the text for the standard error
runSourceStreams :: String -> Command -> String -> Result (String, String) String
runSourceStreams input = runSourceIn noWorld{worldInput = input}

-- The same for a program that has a world
runSourceIn :: World -> Command -> String -> Result (String, String) String
runSourceIn world command source = mapResult fst (runSourceFiles world command source)

-- The same with the files that the program wrote (each path once, with what the file holds at the end), which `Interpret` does not write itself
runSourceFiles :: World -> Command -> String -> Result ((String, String), [(FilePath, String)]) String
runSourceFiles = runSourceFilesNoPrelude False

runSourceFilesNoPrelude :: Bool -> World -> Command -> String -> Result ((String, String), [(FilePath, String)]) String
runSourceFilesNoPrelude noPrelude world command source = case command of
    Check -> mapResult (\_ -> (("OK", ""), [])) compiled
    CheckAll wanted -> case unsafePerformIO (checkSourceInputAll wanted Modules.defaultLoadOptions{Modules.noPrelude = noPrelude} "-" (Just source)) of
        Error e -> Error e
        Ok [] -> Ok (("OK", ""), [])
        Ok refusals -> Error (intercalate "\n" refusals)
    Interpret -> compiled `bindResult` runProgramIn world
    Mir -> output renderProgram compiled
    Owned -> output renderProgram owned
    MirText -> owned `bindResult` writeOwnedProgram `bindResult` \text -> Ok ((text, ""), [])
    GhostText -> output writeProgramWithGhosts (validatedSourceNoPrelude noPrelude source)
    Assumptions -> output (\found -> if null found then "No assumptions" else intercalate "\n" found) (assumptionsOfNoPrelude noPrelude source)
    _ -> Error "not a command that is run on its own"
  where
    compiled = compileSourceNoPrelude noPrelude source
    owned = compiled `bindResult` ownedOfProgram
    output render = mapResult (\value -> ((render value, ""), []))

-- What a validated program does when the reference interpreter runs it (what `Interpret` does after `compileSource`): the text it wrote to the
-- standard output and to the standard error, and the files it wrote. A test that runs the same program in several ways compiles it once and calls this.
runProgramIn :: World -> Program -> Result ((String, String), [(FilePath, String)]) String
runProgramIn world program =
    case runProgramEnv RunEnv{envArgs = worldArgs world, envInput = worldInput world, envFile = worldFile world} program of
        Error e -> Error ("Evaluation failed: " ++ e)
        -- (what the program wrote, then its value: the same text as an executable prints)
        Ok o -> Ok ((decodeUtf8 (outStdout o) ++ maybe "" renderMirValue (outValue o), decodeUtf8 (outStderr o)), outFiles o)

runPackageFiles :: World -> Command -> Snapshot -> Result ((String, String), [(FilePath, String)]) String
runPackageFiles _ Check pkg = mapResult (\_ -> (("OK", ""), [])) (compileModulesToProgram pkg)
runPackageFiles _ (CheckAll wanted) pkg = case unsafePerformIO (checkModulesAll wanted pkg) of
    Error e -> Error e
    Ok [] -> Ok (("OK", ""), [])
    Ok refusals -> Error (intercalate "\n" refusals)
runPackageFiles world Interpret pkg = compileModulesToProgram pkg `bindResult` runProgramIn world
runPackageFiles _ Mir pkg = mapResult (\program -> ((renderProgram program, ""), [])) (compileModulesToProgram pkg)
runPackageFiles _ Owned pkg = mapResult (\program -> ((renderProgram program, ""), [])) (compileModulesToOwned pkg)
runPackageFiles _ MirText pkg = compileModulesToOwned pkg `bindResult` writeOwnedProgram `bindResult` \text -> Ok ((text, ""), [])
runPackageFiles _ GhostText pkg = mapResult (\program -> ((writeProgramWithGhosts program, ""), [])) (compileModulesValidated pkg)
runPackageFiles _ Assumptions pkg
    | Modules.entryModuleOf pkg == Modules.ModuleId "" Nothing = case Modules.graphResult pkg sourceLoader of
        Left err -> Error err
        Right (Modules.StandaloneResult _ parsed) -> render (assumptionsOfStatements (fileBody parsed))
        Right (Modules.PackageResult loaded) ->
            render
                [ prefix ++ line
                | m <- Modules.packageModules loaded
                , let name = Modules.renderModuleId (Modules.loadedModuleId m)
                      prefix = if null name then "" else "in module " ++ name ++ ": "
                , f <- Modules.loadedModuleFiles m
                , line <- assumptionsOfStatements (fileBody (Modules.loadedParsed f))
                ]
    | otherwise = case compileModules pkg of
        Error err -> Error err
        Ok compiled -> assumptionsOfPackage compiled `bindResult` render
  where
    render found = Ok ((if null found then "No assumptions" else intercalate "\n" found, ""), [])
runPackageFiles _ _ _ = Error "not a command that is run on its own"

renderValue :: Value -> String
renderValue (VInt i) = show i
renderValue (VData name []) = name
renderValue (VData name fields) = name ++ " { " ++ intercalate ", " [f ++ ": " ++ renderValue v | (f, v) <- fields] ++ " }"
renderValue (VList l) = "[" ++ intercalate ", " (map renderValue l) ++ "]"
renderValue (VBool True) = "true"
renderValue (VBool False) = "false"
renderValue VFunct{} = "<function>"
renderValue VFnRef{} = "<function>"

-- Source text is UTF-8 whatever the locale is (the parser accepts any letter in a name), and so is what is printed
readSourceFile :: FilePath -> IO String
readSourceFile "-" = readStandardInput utf8
readSourceFile file = do
    handle <- openFile file ReadMode
    hSetEncoding handle utf8
    hGetContents handle

-- The file at a path (as the bytes of the path), as the bytes of its contents, or Nothing when it cannot be read. The path is looked at when the program
-- asks, not before: the files a program may read are not known until it runs.
readWorldFile :: FilePath -> Maybe String
readWorldFile path = unsafePerformIO $ do
    outcome <- try (do
        handle <- openBinaryFile path ReadMode
        contents <- hGetContents handle
        length contents `seq` hClose handle
        return contents)
    return (either (\e -> const Nothing (e :: IOException)) Just outcome)

-- Writes the files that a program wrote, and gives the paths that could not be written
writeWorldFiles :: [(FilePath, String)] -> IO [FilePath]
writeWorldFiles files = concat <$> mapM write files
  where
    write (path, contents) = do
        outcome <- try (withBinaryFile path WriteMode (\handle -> hPutStr handle contents))
        return (either (\e -> const [path] (e :: IOException)) (const []) outcome)

-- The standard input as bytes (characters from 0 to 255), read as the program asks for them
readInputBytes :: IO String
readInputBytes = readStandardInput char8

-- Reading to the end closes the handle, and closing stdin would free descriptor 0 for the next file opened.
-- createProcess moves a child's streams into place one at a time, so a child given that file as its output would
-- write to its own input instead.
readStandardInput :: TextEncoding -> IO String
readStandardInput encoding = do
    handle <- hDuplicate stdin
    hSetEncoding handle encoding
    hGetContents handle

useUtf8 :: IO ()
useUtf8 = mapM_ (`hSetEncoding` utf8) [stdout, stderr]
