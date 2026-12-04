{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

module MirMoves
    ( checkMoves
    , finishLowered
    , checkSpawns
    , operandLocal
    ) where

import Data.List (stripPrefix)
import Data.Maybe (fromMaybe)
import Data.Set (Set)
import qualified Data.Set as Set
import System.IO.Unsafe (unsafePerformIO)

import Mir (Local, Lowered (..), Operand (..), Program (..))
import MirData (writeCheckedLowered)
import MirPass (checkSpawnsRequest, movesRequest, programData, runMovesPassWith)
import Seed (cachedSeed)
import Types (Name)
import Utils (Result (..), bindResult, mapResult)

-- Finish a lowered module using the native `pass moves` implementation in `lib/mir/moves/`:
-- completes instances, checks move/linearity/borrow rules, strips source positions, and drops stubs.
{-# NOINLINE finishLowered #-}
finishLowered :: Lowered -> Result Program String
finishLowered lowered =
    writeCheckedLowered lowered `bindResult` \wire ->
        mapResult
            (\program -> program{progCaptureStorage = progCaptureStorage (lowProgram lowered)})
            (unsafePerformIO (runMovesPassWith cachedSeed (movesRequest wire)))

-- A thread shares nothing with the program that starts it (lib/std/thread/thread.tersus): each copy of the thread library's spawn
-- is refused when the closure it is given, or the Thread it gives, can hold a reference.
{-# NOINLINE checkSpawns #-}
checkSpawns :: Set Name -> Program -> Result Program String
checkSpawns library program
    | spawn `Set.notMember` library = Ok program
    | otherwise =
        programData program `bindResult` \wire ->
            mapResult (const program) (unsafePerformIO (runMovesPassWith cachedSeed (checkSpawnsRequest library wire)))
  where
    spawn = "<std$thread$thread$Thread>::spawn"

-- Check raw MIR programs directly in unit tests via the native `pass moves` entry point.
checkMoves :: Set Name -> Set Name -> Set Name -> Program -> [String]
checkMoves copies linear drops program =
    case finishLowered (Lowered program copies linear drops Set.empty Set.empty Set.empty []) of
        Ok _ -> []
        Error msg -> [fromMaybe line (stripPrefix "Move error: " line) | line <- lines msg]

operandLocal :: Operand -> Maybe Local
operandLocal (Copy l) = Just l
operandLocal (Move l) = Just l
operandLocal (Const _) = Nothing
