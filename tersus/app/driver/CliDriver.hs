module CliDriver (runCli) where

import Control.Monad (unless)
import System.Environment (getArgs)
import System.Exit (ExitCode (..), exitWith)
import GHC.IO.Encoding (char8, setFileSystemEncoding)
import System.IO (hPutStr, hPutStrLn, stderr)

import Cli
import Freestanding (buildFreestanding, runFreestanding)
import qualified Modules
import Native (buildExecutable, runExecutable)
import Mir (Program)
import MirHousekeeping (BootstrapInputs)
import Pipeline (checkSourceInput, checkSourceInputAll, compileSourceInputWith)
import Utils

runCli :: (BootstrapInputs -> Program -> IO (Result String String)) -> IO ()
runCli compileLlvm = do
    useUtf8
    -- (the arguments are the bytes they were given as, whatever the locale is: they are the arguments of the program too)
    setFileSystemEncoding char8
    args <- getArgs
    case parseCliOptions args >>= \(mode, options, rest) -> (\(command, file, programArgs) -> (mode, options, command, file, programArgs)) <$> parseProgramArguments rest of
        Nothing -> hPutStr stderr usage >> exitWith (ExitFailure 2)
        Just (_, options, Check, file, _) -> do
            source <- if file == "-" then Just <$> readSourceFile file else pure Nothing
            result <- checkSourceInput options file source
            case result of
                Error e -> failWith e
                Ok () -> putStrLn "OK"
        Just (_, options, CheckAll wanted, file, _) -> do
            source <- if file == "-" then Just <$> readSourceFile file else pure Nothing
            result <- checkSourceInputAll wanted options file source
            case result of
                Error e -> failWith e
                Ok [] -> putStrLn "OK"
                Ok refusals -> mapM_ (hPutStrLn stderr) refusals >> exitWith (ExitFailure 1)
        Just (mode, options, command, file, programArgs) -> do
            source <- if file == "-" then Just <$> readSourceFile file else pure Nothing
            result <- if makesIr command
                then mapResult (\ir -> ((ir, ""), [])) <$> compileSourceInputWith compileLlvm options file source
                else do
                    captured <- Modules.captureSnapshot options file source
                    case captured of
                        Left err -> pure (Error err)
                        Right pkg -> do
                            -- (a program that is read from the standard input has none left to read)
                            input <- if command == Interpret && file /= "-" then readInputBytes else return ""
                            pure (runPackageFiles (World input programArgs readWorldFile) command pkg)
            case result of
                Error e -> failWith e
                Ok ((output, errors), files) -> case command of
                    Build executable -> do
                        built <- case mode of
                            PortableRuntime -> buildExecutable executable output
                            FreestandingRuntime checked -> buildFreestanding checked executable output
                        case built of
                            Error e -> failWith e
                            Ok () -> return ()
                    Run -> do
                        ran <- case mode of
                            PortableRuntime -> runExecutable output programArgs
                            FreestandingRuntime checked -> runFreestanding checked output programArgs
                        case ran of
                            Error e -> failWith e
                            Ok ExitSuccess -> return ()
                            Ok code -> exitWith code
                    _ -> do
                        -- (the files that the program wrote are written when it has run, whatever it printed)
                        failed <- writeWorldFiles files
                        mapM_ (\path -> hPutStrLn stderr ("could not write " ++ path)) failed
                        hPutStr stderr errors >> unless (null output) (putStrLn output)

failWith :: String -> IO ()
failWith e = hPutStrLn stderr e >> exitWith (ExitFailure 1)
