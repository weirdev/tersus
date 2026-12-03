module Main (main) where

import Bootstrap (llvmOfOwnedWith)
import CliDriver (runCli)
import Pipeline (ownedModuleProgramUsing)
import ValidatorNative (cachedBootstrapEmitterUsing)
import Utils (Result (..))

main :: IO ()
main = runCli $ \inputs program -> case ownedModuleProgramUsing inputs program of
    Error err -> pure (Error err)
    Ok owned -> llvmOfOwnedWith (cachedBootstrapEmitterUsing inputs) owned
