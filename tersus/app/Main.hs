module Main (main) where

import Control.Exception (finally)

import Bootstrap (llvmOfOwnedWith)
import CliDriver (runCli)
import qualified ElaboratorTool
import qualified MirPass
import Pipeline (ownedModuleProgramUsing)
import ValidatorNative (cachedBootstrapEmitterUsing)
import Utils (Result (..))

main :: IO ()
main =
    runCli (\inputs program -> case ownedModuleProgramUsing inputs program of
        Error err -> pure (Error err)
        Ok owned -> llvmOfOwnedWith (cachedBootstrapEmitterUsing inputs) owned)
        `finally` (ElaboratorTool.closeAllWorkers >> MirPass.closeAllWorkers)
