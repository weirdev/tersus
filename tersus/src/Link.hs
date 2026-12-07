{-# LANGUAGE MagicHash #-}
{-# OPTIONS_GHC -fno-cse -fno-full-laziness #-}
module Link
    ( linkPrograms
    , linkWithLibraries
    , linkWithLibrariesUsing
    , linkValidatedPrograms
    , pruneProgram
    , completeSpecEnvs
    , standaloneCopies
    ) where

import Control.Concurrent.MVar (MVar, modifyMVar, newMVar)
import qualified Data.ByteString as B
import qualified Data.ByteString.Char8 as Bytes
import qualified Data.Map.Strict as Map
import Data.Maybe (isJust)
import qualified Data.Set as Set
import GHC.Exts (isTrue#, reallyUnsafePtrEquality#)
import System.IO.Unsafe (unsafePerformIO)

import DataCodec (quote)
import Hash (fingerprint)
import qualified Mir as M
import MirCopiesNameProfile (nameProfilePrefix)
import MirMoves (checkSpawns)
import MirPass (programData, runPassWith, runPassWithWorker)
import PackageData (ModuleId (..))
import Seed (cachedSeed)
import Types (Name)
import Utils

data CachedUnit = CachedUnit
    { cuProgram :: !M.Program
    , cuKey :: !String
    , cuLines :: !Int
    , cuText :: !String
    , cuBytes :: !B.ByteString
    , cuAscii :: !Bool
    }

{-# NOINLINE stdUnitCache #-}
stdUnitCache :: MVar (Map.Map ModuleId CachedUnit)
stdUnitCache = unsafePerformIO (newMVar Map.empty)

sameProgramPtrOrEq :: M.Program -> M.Program -> Bool
sameProgramPtrOrEq a b = isTrue# (reallyUnsafePtrEquality# a b) || a == b

cachedUnitData :: (ModuleId, M.Program) -> IO (Result (ModuleId, CachedUnit) String)
cachedUnitData (modId, program) = do
    hit <- modifyMVar stdUnitCache $ \cache -> case Map.lookup modId cache of
        Just existing | sameProgramPtrOrEq (cuProgram existing) program -> pure (cache, Just existing)
        _ -> pure (cache, Nothing)
    case hit of
        Just existing -> pure (Ok (modId, existing))
        Nothing -> case programData program of
            Error e -> pure (Error e)
            Ok text -> do
                let bs = Bytes.pack text
                    nLines = if B.null bs || B.last bs == 10 then B.count 10 bs else length (lines text)
                    key = fingerprint [text]
                    ascii = null (nameProfilePrefix [text])
                    entry = CachedUnit program key nLines text bs ascii
                modifyMVar stdUnitCache $ \cache -> pure (Map.insert modId entry cache, Ok (modId, entry))

linkPrograms :: [(ModuleId, M.Program)] -> Result M.Program String
linkPrograms = linkWithLibraries []

linkWithLibraries :: [(ModuleId, M.Program)] -> [(ModuleId, M.Program)] -> Result M.Program String
linkWithLibraries = linkWithLibrariesUsing cachedSeed

linkWithLibrariesUsing :: IO (Result FilePath String) -> [(ModuleId, M.Program)] -> [(ModuleId, M.Program)] -> Result M.Program String
linkWithLibrariesUsing tool = linkWith tool True

linkValidatedPrograms :: [(ModuleId, M.Program)] -> Result M.Program String
linkValidatedPrograms libraries = linkWith cachedSeed False libraries []

-- The selected library prefix is explicit; a user's package name does not confer library status.
linkWith :: IO (Result FilePath String) -> Bool -> [(ModuleId, M.Program)] -> [(ModuleId, M.Program)] -> Result M.Program String
linkWith _ _ [] [] = Error "link error: no modules to link"
linkWith tool recording libraries own =
    unsafePerformIO (linkWithIO tool recording libraries own)
        `bindResult` checkedReceipt programs
        `bindResult` \linked ->
            checkSpawns threadLibrary linked{M.progCaptureStorage = captureStorage linked}
  where
    captureStorage program
        | any packs (M.progMain program : Map.elems (M.progFunctions program)) = Map.fromList
            [ (name, declaration)
            | (ModuleId "std" (Just "core"), storage) <- libraries
            , (name, declaration) <- Map.toList (M.progCaptureStorage storage)
            , Just invariant <- [Map.lookup name (M.progInvariants storage)]
            , Map.lookup name (M.progGenerics program) == Just declaration
            , Map.lookup name (M.progInvariants program) == Just invariant
            ]
        | otherwise = Map.empty
    packs fn = or [True | block <- Map.elems (M.fnBlocks fn), M.Assign _ M.PackClosure{} <- M.blockStatements block]
    programs = map snd (libraries ++ own)
    threadLibrary = Set.fromList [n | (ModuleId "std" (Just "thread"), p) <- libraries, n <- Map.keys (M.progBounded p)]

linkWithIO :: IO (Result FilePath String) -> Bool -> [(ModuleId, M.Program)] -> [(ModuleId, M.Program)] -> IO (Result M.Program String)
linkWithIO tool recording libraries own = do
    libResults <- mapM cachedUnitData libraries
    case sequenceResults libResults of
        Error e -> pure (Error e)
        Ok libCached -> case flatResultMap ownUnitData own of
            Error e -> pure (Error e)
            Ok ownParts ->
                let totalCount = length libraries + length own
                    policy = if recording then "record" else "validate"
                    header = unwords ["merge-copies", show totalCount, show (length libraries), policy] ++ "\n"
                    ownProfileText = [cuText u | (_, u) <- libCached, not (cuAscii u)] ++ [text | (_, _, text, _) <- ownParts]
                    profileBytes = Bytes.pack (nameProfilePrefix ownProfileText)
                    ownChunks = concatMap ownUnitBytes ownParts
                    buildWorkerBody workerCached =
                        let (libChunks, newPuts) = encodeLibraryUnits workerCached Set.empty libCached
                         in pure (B.concat (Bytes.pack "pass link\n" : Bytes.pack header : libChunks ++ ownChunks ++ [profileBytes]), newPuts)
                    fallbackRequest =
                        let body = header ++ concatMap libUnitText libCached ++ concatMap ownUnitText ownParts
                         in "pass link\n" ++ body ++ nameProfilePrefix [body]
                 in runPassWithWorker tool "the linker written in Tersus" buildWorkerBody fallbackRequest
  where
    maxCachedUnits = 28
    sequenceResults [] = Ok []
    sequenceResults (Error e : _) = Error e
    sequenceResults (Ok x : rest) = mapResult (x :) (sequenceResults rest)
    ownUnitData (modId, program) = programData program `bindResult` \text ->
        let bs = Bytes.pack text
            nLines = if B.null bs || B.last bs == 10 then B.count 10 bs else length (lines text)
         in Ok (modId, nLines, text, bs)
    modHeader (ModuleId pkg modu) = quote pkg ++ " " ++ maybe "none" (\n -> "some " ++ quote n) modu
    ownUnitBytes (modId, nLines, _, bs) =
        [Bytes.pack ("unit " ++ modHeader modId ++ " " ++ show nLines ++ "\n"), bs]
    ownUnitText (modId, nLines, text, _) =
        "unit " ++ modHeader modId ++ " " ++ show nLines ++ "\n" ++ text
    libUnitText (modId, u) =
        "unit " ++ modHeader modId ++ " " ++ show (cuLines u) ++ "\n" ++ cuText u
    encodeLibraryUnits _ newPuts [] = ([], newPuts)
    encodeLibraryUnits workerCached newPuts ((modId, u) : rest)
        | Set.member (cuKey u) workerCached || Set.member (cuKey u) newPuts =
            let chunk = Bytes.pack ("unit-use " ++ quote (cuKey u) ++ " " ++ modHeader modId ++ "\n")
                (more, puts') = encodeLibraryUnits workerCached newPuts rest
             in (chunk : more, puts')
        | cuAscii u && Set.size workerCached + Set.size newPuts < maxCachedUnits =
            let hdr = Bytes.pack ("unit-put " ++ quote (cuKey u) ++ " " ++ modHeader modId ++ " " ++ show (cuLines u) ++ "\n")
                (more, puts') = encodeLibraryUnits workerCached (Set.insert (cuKey u) newPuts) rest
             in (hdr : cuBytes u : more, puts')
        | otherwise =
            let hdr = Bytes.pack ("unit " ++ modHeader modId ++ " " ++ show (cuLines u) ++ "\n")
                (more, puts') = encodeLibraryUnits workerCached newPuts rest
             in (hdr : cuBytes u : more, puts')

standaloneCopies :: Set.Set Name -> M.Program -> Result M.Program String
standaloneCopies library program
    | Map.null (M.progBounded program) && Map.null (M.progInstances program) = Ok program
    | otherwise = programData program `bindResult` \text ->
        let header = unwords (["copies", show (length (lines text)), "record"] ++ map quote (Set.toList library))
         in profiledLinkPass (header ++ "\n" ++ text) `bindResult` checkedReceipt [program]

checkedReceipt :: [M.Program] -> M.Program -> Result M.Program String
checkedReceipt inputs output
    | isJust (M.progOwnership output) /= any (isJust . M.progOwnership) inputs = Error "the linker changed checked ownership transport"
    | M.progProtocols output /= Map.unions (map M.progProtocols inputs) = Error "the linker changed checked protocol providers"
    | otherwise = Ok output

profiledLinkPass :: String -> Result M.Program String
profiledLinkPass request = linkPass (request ++ nameProfilePrefix [request])

{-# NOINLINE pruneProgram #-}
pruneProgram :: M.Program -> Result M.Program String
pruneProgram program = programData program `bindResult` \text -> linkPass ("prune\n" ++ text)

{-# NOINLINE completeSpecEnvs #-}
completeSpecEnvs :: M.Program -> Result M.Program String
completeSpecEnvs program = programData program `bindResult` \text -> linkPass ("environments\n" ++ text)

{-# NOINLINE linkPass #-}
linkPass :: String -> Result M.Program String
linkPass request = unsafePerformIO (runPassWith cachedSeed "the linker written in Tersus" ("pass link\n" ++ request))
