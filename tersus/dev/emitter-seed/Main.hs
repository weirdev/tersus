module Main (main) where

import Control.Concurrent (forkFinally, newEmptyMVar, putMVar, readMVar)
import Control.Exception (evaluate, throwIO)
import System.Environment (getArgs)
import System.Exit (ExitCode (..))
import System.Process (readProcessWithExitCode)

import Bootstrap (cachedSourceEmitter, cachedSeed, emitWith, seedSha256)
import EmitterProvenance (ordinaryBuildProfile, emitterBuildDescription, emitterSourcesMatch, checkEmitterOutputs)
import Seed (emitterSeedFile)
import PreludeSource (emitterSourceFiles)
import MirData (writeOwnedProgram)
import MirHousekeeping (emitterConstruction, emitterEntry, emitterIdentity, emitterOwnedProgram, ownedToolWith, prepareBootstrap)
import qualified ValidatorNative
import Mir (Program)
import Utils

main :: IO ()
main = do
    args <- getArgs
    case args of
        ["profile"] -> do
            print ordinaryBuildProfile
            print emitterBuildDescription
            emitterConstruction >>= print
        ["candidate-pin"] -> do
            before <- emitterConstruction
            current <- emitterSourcesMatch
            case before of
                Ok (Just identity) | current -> putStrLn (seedSha256 ++ " " ++ identity)
                _ -> fail "the candidate needs an ordinary configured build and unchanged source"
        ["warm-seeds"] -> do
            ready <- prepareBootstrap
            case ready of Error e -> fail e; Ok () -> pure ()
        ["source-executable"] -> do
            source <- cachedSourceEmitter
            case source of Error e -> fail e; Ok path -> putStrLn path
        ["check-validator-operation"] -> do
            producer <- emitterIdentity
            namespace <- ValidatorNative.validatorKey
            case (producer, namespace) of
                (Error e, _) -> fail e
                (_, Error e) -> fail e
                (Ok selected@(pinned, _, _), Ok key) -> do
                    putStrLn ("[VALIDATOR_OPERATION_MODE] " ++ if pinned then "PIN" else "SOURCE")
                    checked <- ValidatorNative.withValidatorOperation selected key (\get -> get >> pure (Ok ()))
                    case checked of
                        Error e -> fail e
                        Ok () -> pure ()
        ["advance", output] -> do
            one <- cachedSourceEmitter
            case one of
                Error e -> fail ("stage 1: " ++ e)
                Ok stageOne -> do
                    owned <- ownedToolWith stageOne emitterEntry
                    case owned of
                        Error e -> fail ("stage 1 owning the emitter: " ++ e)
                        Ok program -> emitOwned stageOne program >>= written output
        ["emit", output] -> regenerate >>= written output
        ["certify", output, association] -> do
            before <- emitterConstruction
            current <- emitterSourcesMatch
            construction <- case before of
                Ok (Just identity) | current -> pure identity
                _ -> fail "certification needs an ordinary configured build and unchanged source"
            inputs <- emitterInputs
            preflight <- checkEmitterOutputs inputs [output, association]
            case preflight of Error e -> fail e; Ok () -> pure ()
            result <- regenerate
            ir <- case result of Error e -> fail e; Ok text -> pure text
            (status, digest, _) <- readProcessWithExitCode "sha256sum" [] ir
            after <- emitterConstruction
            unchanged <- emitterSourcesMatch
            if status /= ExitSuccess || takeWhile (/= ' ') digest /= seedSha256
                then fail "source stage 1 did not reproduce the complete published emitter pin"
                else if before /= after || not unchanged
                    then fail "emitter construction changed during certification"
                    else do
                        finalPaths <- checkEmitterOutputs inputs [output, association]
                        case finalPaths of Error e -> fail e; Ok () -> pure ()
                        writeFile output ir
                        writeFile association (seedSha256 ++ " " ++ construction ++ "\n")
        _ -> fail "usage: emitter-seed profile | candidate-pin | source-executable | advance <output.ll> | emit <output.ll> | certify <output.ll> <candidate.pin>"

regenerate :: IO (Result String String)
regenerate = do
    zero <- cachedSeed
    one <- cachedSourceEmitter
    case (zero, one) of
        (Error e, _) -> pure (Error ("stage 0: " ++ e))
        (_, Error e) -> pure (Error ("stage 1: " ++ e))
        (Ok stageZero, Ok stageOne) -> do
            (owned0, owned1) <- inTwo (ownedToolWith stageZero emitterEntry) (evaluate emitterOwnedProgram)
            case (owned0, owned1) of
                (Ok a, Ok b)
                    | a /= b -> pure (Error "stage 0 and source stage 1 own the emitter differently")
                    | otherwise -> do
                        (ir0, ir1) <- inTwo (emitOwned stageZero a) (emitOwned stageOne b)
                        pure $ case (ir0, ir1) of
                            (Error e, _) -> Error ("stage 0 emitting the emitter: " ++ e)
                            (_, Error e) -> Error ("source stage 1 emitting the emitter: " ++ e)
                            (Ok x, Ok y) | x /= y -> Error "stage 0 and source stage 1 write different IR for the emitter"
                                        | otherwise -> Ok y
                (Error e, _) -> pure (Error ("stage 0 owning the emitter: " ++ e))
                (_, Error e) -> pure (Error ("source stage 1 owning the emitter: " ++ e))

inTwo :: IO a -> IO b -> IO (a, b)
inTwo first second = do
    slot <- newEmptyMVar
    _ <- forkFinally second (putMVar slot)
    a <- first
    b <- readMVar slot >>= either throwIO pure
    pure (a, b)

-- (the owned emitter is given with its checked ownership facts, as Bootstrap.stageOne gives it: without them it has no drop
-- for an instance of a checked type)
emitOwned :: FilePath -> Program -> IO (Result String String)
emitOwned stage program = case writeOwnedProgram program of
    Error e -> pure (Error e)
    Ok text -> emitWith stage text

written :: FilePath -> Result String String -> IO ()
written _ (Error e) = fail e
written output (Ok text) = do
    inputs <- emitterInputs
    checked <- checkEmitterOutputs inputs [output]
    case checked of Error e -> fail e; Ok () -> writeFile output text

emitterInputs :: IO [FilePath]
emitterInputs = do
    verified <- emitterSeedFile
    seed <- case verified of Error e -> fail e; Ok path -> pure path
    pure (seed : ["bootstrap/emitter.sha256", "bootstrap/frontend.sha256", "bootstrap/parser.sha256"] ++ map fst emitterSourceFiles)
