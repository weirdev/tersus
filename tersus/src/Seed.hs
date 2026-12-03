module Seed
    ( seedHash
    , seedSha256
    , seedUrl
    , emitterSeedFile
    , compilerSnapshotHash
    , stageZero
    , cachedSeed
    , parserSeedHash
    , parserSeedSha256
    , parserSeedUrl
    , cachedParserSeed
    , frontendSeedHash
    , frontendSeedSha256
    , frontendSeedUrl
    , cachedFrontendSeed
    , frontendSeedFile
    , runtimeSeedHash
    , runtimeSeedSha256
    , runtimeSeedUrl
    , runtimeSeedFile
    , verifySeedFile
    ) where

import Control.Exception (Exception, SomeException, throwIO, try)

import Hash (fingerprint)
import EmitterProvenance (emitterBuildInputs)
import Native
    ( assetUrl
    , buildExecutable
    , cachedProgram
    , cachedProgramIfPresent
    , parallelBuilds
    , readSeedText
    , runtimeIdentity
    , runtimeSeedFile
    , runtimeSeedHash
    , runtimeSeedUrl
    , seedFile
    , verifySeedFile
    )
import PreludeSource
    ( compilerSourceHash
    , frontendSeedSha256
    , libPackageFiles
    , mirPackageFiles
    , parserSeedSha256
    , runtimeSeedSha256
    , seedSha256
    , stdlibSource
    )
import Utils

seedUrl :: String
seedUrl = assetUrl "emitter" seedSha256

parserSeedUrl :: String
parserSeedUrl = assetUrl "parser" parserSeedSha256

frontendSeedUrl :: String
frontendSeedUrl = assetUrl "frontend" frontendSeedSha256

seedHash :: String
seedHash = fingerprint ([seedSha256, runtimeIdentity] ++ emitterBuildInputs)

parserSeedHash :: String
parserSeedHash = fingerprint ([parserSeedSha256, runtimeIdentity] ++ emitterBuildInputs)

frontendSeedHash :: String
frontendSeedHash = fingerprint ([frontendSeedSha256, runtimeIdentity] ++ emitterBuildInputs)

compilerSnapshotHash :: String
compilerSnapshotHash =
    fingerprint
        ( [seedHash, parserSeedHash, frontendSeedHash, runtimeSeedHash]
            ++ concatMap (\(path, contents) -> [path, contents]) (mirPackageFiles ++ libPackageFiles)
            ++ [stdlibSource, compilerSourceHash]
        )

emitterSeedFile :: IO (Result FilePath String)
emitterSeedFile = seedFile "emitter" seedSha256 seedHash "TERSUS_SEED_FILE"

stageZero :: FilePath -> IO (Result () String)
stageZero = buildSeed "emitter" seedSha256 seedHash "TERSUS_SEED_FILE"

buildSeed :: String -> String -> String -> String -> FilePath -> IO (Result () String)
buildSeed name digest hash override output = do
    seed <- seedText name digest hash override
    case seed of
        Error e -> pure (Error e)
        Ok text -> buildExecutable output text

seedText :: String -> String -> String -> String -> IO (Result String String)
seedText name digest hash variable = do
    file <- seedFile name digest hash variable
    case file of
        Error e -> pure (Error e)
        Ok path -> readSeedText name path

cachedSeed :: IO (Result FilePath String)
cachedSeed = cachedProgram "seed" seedHash "the seed of the emitter written in Tersus" stageZero

cachedParserSeed :: IO (Result FilePath String)
cachedParserSeed = do
    present <- cachedProgramIfPresent "parser-seed" parserSeedHash
    case present of
        Ok (Just exe) -> pure (Ok exe)
        _ -> do
            built <- try (parallelBuilds [buildParserSeed >>= stopOnRefusal, besides cachedSeed, besidesFrontend])
            pure $ case built of
                Left (SeedRefused e) -> Error e
                Right results -> head results
  where
    buildParserSeed = cachedProgram "parser-seed" parserSeedHash "the pinned native parser seed" (buildSeed "parser" parserSeedSha256 parserSeedHash "TERSUS_PARSER_SEED_FILE")
    stopOnRefusal result = case result of
        Error e -> throwIO (SeedRefused e)
        ok -> pure ok
    besides build = (try build :: IO (Either SomeException (Result FilePath String))) >> pure (Error "unused")
    besidesFrontend = do
        ok <- try emitterSeedFile :: IO (Either SomeException (Result FilePath String))
        case ok of
            Right (Ok _) -> besides cachedFrontendSeed
            _ -> pure (Error "unused")

newtype SeedRefused = SeedRefused String
    deriving (Show)

instance Exception SeedRefused

cachedFrontendSeed :: IO (Result FilePath String)
cachedFrontendSeed = cachedProgram "frontend-seed" frontendSeedHash "the pinned elaborator seed" (buildSeed "frontend" frontendSeedSha256 frontendSeedHash "TERSUS_FRONTEND_SEED_FILE")

frontendSeedFile :: IO (Result FilePath String)
frontendSeedFile = seedFile "frontend" frontendSeedSha256 frontendSeedHash "TERSUS_FRONTEND_SEED_FILE"
