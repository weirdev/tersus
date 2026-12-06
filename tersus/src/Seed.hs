module Seed
    ( seedHash
    , seedSha256
    , seedUrl
    , emitterSeedFile
    , compilerSnapshotHash
    , stageZero
    , cachedSeed
    , frontendSeedHash
    , frontendSeedSha256
    , frontendSeedUrl
    , cachedFrontendSeed
    , selectFrontendSeed
    , selectExplicitFrontendSeed
    , frontendSeedOverride
    , frontendSeedFile
    , frontendSeedBytes
    , runtimeSeedHash
    , runtimeSeedSha256
    , runtimeSeedUrl
    , runtimeSeedFile
    , verifySeedFile
    ) where

import qualified Data.ByteString as B
import System.Environment (lookupEnv)

import Hash (fingerprint)
import EmitterProvenance (emitterBuildInputs)
import Native
    ( assetUrl
    , buildSeedExecutable
    , cachedProgram
    , cachedProgramIfPresent
    , readSeedSnapshot
    , runtimeIdentity
    , runtimeSeedFile
    , runtimeSeedHash
    , runtimeSeedUrl
    , seedBytes
    , seedFile
    , verifySeedFile
    )
import PreludeSource
    ( compilerSourceHash
    , frontendSeedSha256
    , libPackageFiles
    , mirPackageFiles
    , runtimeSeedSha256
    , seedSha256
    , stdlibSource
    )
import Utils

seedUrl :: String
seedUrl = assetUrl "emitter" seedSha256

frontendSeedUrl :: String
frontendSeedUrl = assetUrl "frontend" frontendSeedSha256

seedHash :: String
seedHash = fingerprint ([seedSha256, runtimeIdentity] ++ emitterBuildInputs)

frontendSeedHash :: String
frontendSeedHash = fingerprint ([frontendSeedSha256, runtimeIdentity] ++ emitterBuildInputs)

compilerSnapshotHash :: String
compilerSnapshotHash =
    fingerprint
        ( [seedHash, frontendSeedHash, runtimeSeedHash]
            ++ concatMap (\(path, contents) -> [path, contents]) (mirPackageFiles ++ libPackageFiles)
            ++ [stdlibSource, compilerSourceHash]
        )

emitterSeedFile :: IO (Result FilePath String)
emitterSeedFile = seedFile "emitter" seedSha256 seedHash "TERSUS_SEED_FILE"

stageZero :: FilePath -> IO (Result () String)
stageZero = buildSeed "emitter" seedSha256 seedHash "TERSUS_SEED_FILE"

buildSeed :: String -> String -> String -> String -> FilePath -> IO (Result () String)
buildSeed name digest hash override output = do
    seed <- seedBytes name digest hash override
    case seed of
        Error e -> pure (Error e)
        Ok bytes -> buildSeedExecutable output bytes

cachedSeed :: IO (Result FilePath String)
cachedSeed = cachedProgram "seed" seedHash "the seed of the emitter written in Tersus" stageZero

cachedFrontendSeed :: IO (Result FilePath String)
cachedFrontendSeed = cachedFrontendExecutable (buildSeed "frontend" frontendSeedSha256 frontendSeedHash frontendSeedOverride)

selectFrontendSeed :: IO (Result FilePath String)
selectFrontendSeed = do
    override <- lookupEnv frontendSeedOverride
    case override of
        Nothing -> cachedFrontendSeed
        Just path -> selectExplicitFrontendSeed path

selectExplicitFrontendSeed :: FilePath -> IO (Result FilePath String)
selectExplicitFrontendSeed path = do
    existing <- cachedProgramIfPresent "frontend-seed" frontendSeedHash
    case existing of
        Error e -> pure (Error e)
        Ok cached -> do
            verified <- readSeedSnapshot "frontend" frontendSeedSha256 path
            case verified of
                Error e -> pure (Error e)
                Ok bytes -> case cached of
                    Just exe -> pure (Ok exe)
                    Nothing -> cachedFrontendExecutable (`buildSeedExecutable` bytes)

cachedFrontendExecutable :: (FilePath -> IO (Result () String)) -> IO (Result FilePath String)
cachedFrontendExecutable = cachedProgram "frontend-seed" frontendSeedHash "the pinned elaborator seed"

frontendSeedOverride :: String
frontendSeedOverride = "TERSUS_FRONTEND_SEED_FILE"

frontendSeedFile :: IO (Result FilePath String)
frontendSeedFile = seedFile "frontend" frontendSeedSha256 frontendSeedHash frontendSeedOverride

frontendSeedBytes :: IO (Result B.ByteString String)
frontendSeedBytes = seedBytes "frontend" frontendSeedSha256 frontendSeedHash frontendSeedOverride
