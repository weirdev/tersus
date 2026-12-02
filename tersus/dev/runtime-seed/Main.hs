module Main (main) where

import System.Environment (getArgs)
import System.Exit (ExitCode (..))
import System.Process (readProcessWithExitCode)

import Bootstrap (cachedSeed)
import Freestanding (freestandingRuntimeIr, freestandingRuntimeIrWith)
import PreludeSource (runtimeSeedSha256)
import Utils (Result (..))

main :: IO ()
main = do
    args <- getArgs
    case args of
        ["advance", output] -> do
            res <- freestandingRuntimeIrWith cachedSeed
            case res of
                Error e -> fail e
                Ok ir -> writeFile output ir
        ["emit", output] -> do
            res <- freestandingRuntimeIr
            case res of
                Error e -> fail e
                Ok ir -> writeFile output ir
        ["check"] -> do
            res <- freestandingRuntimeIr
            case res of
                Error e -> fail e
                Ok ir -> do
                    (status, digest, _) <- readProcessWithExitCode "sha256sum" [] ir
                    if status == ExitSuccess && takeWhile (/= ' ') digest == runtimeSeedSha256
                        then putStrLn ("OK runtime.ll matches bootstrap/runtime.sha256 (" ++ runtimeSeedSha256 ++ ")")
                        else fail ("runtime.ll digest mismatch: expected " ++ runtimeSeedSha256 ++ ", got " ++ takeWhile (/= ' ') digest)
        _ -> fail "usage: runtime-seed emit <output.ll> | check"
