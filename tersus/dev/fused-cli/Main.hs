module Main (main) where

import CliDriver (runCli)
import MirHousekeeping (emitFusedPrunedWith)
import Pipeline (prepareForNativeUsing)
import Utils (Result (..))
import ValidatorNative (cachedBootstrapSourceEmitterUsing)

main :: IO ()
main = runCli $ \inputs program -> case prepareForNativeUsing inputs program of
    Error err -> pure (Error err)
    Ok lowered -> emitFusedPrunedWith (cachedBootstrapSourceEmitterUsing inputs) lowered
