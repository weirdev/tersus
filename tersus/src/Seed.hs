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
    , cachedParserSeedWith
    , selectParserSeedForSnapshot
    , selectParserSeedForSnapshotWith
    , cachedParserSeedLeaf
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

import Control.Exception (Exception, SomeException, throwIO, try)
import qualified Data.ByteString as B
import System.Environment (lookupEnv)

import Hash (fingerprint)
import EmitterProvenance (emitterBuildInputs)
import Native
    ( assetUrl
    , buildSeedExecutable
    , cachedProgram
    , cachedProgramIfPresent
    , parallelBuilds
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
    seed <- seedBytes name digest hash override
    case seed of
        Error e -> pure (Error e)
        Ok bytes -> buildSeedExecutable output bytes

cachedSeed :: IO (Result FilePath String)
cachedSeed = cachedProgram "seed" seedHash "the seed of the emitter written in Tersus" stageZero

cachedParserSeed :: IO (Result FilePath String)
cachedParserSeed = cachedParserSeedWith cachedFrontendSeed

cachedParserSeedWith :: IO (Result FilePath String) -> IO (Result FilePath String)
cachedParserSeedWith frontend = cachedParserSeedWithSiblings [cachedSeed, besidesFrontend frontend]

cachedParserSeedLeaf :: IO (Result FilePath String)
cachedParserSeedLeaf = cachedParserSeedWithSiblings []

cachedParserSeedWithSiblings :: [IO (Result FilePath String)] -> IO (Result FilePath String)
cachedParserSeedWithSiblings siblings = do
    present <- cachedProgramIfPresent "parser-seed" parserSeedHash
    case present of
        Ok (Just exe) -> pure (Ok exe)
        _ -> buildParserSeed siblings (buildSeed "parser" parserSeedSha256 parserSeedHash parserSeedOverride)

parserSeedOverride :: String
parserSeedOverride = "TERSUS_PARSER_SEED_FILE"

selectParserSeedForSnapshot :: IO (Result FilePath String)
selectParserSeedForSnapshot = selectParserSeedForSnapshotWith cachedFrontendSeed

selectParserSeedForSnapshotWith :: IO (Result FilePath String) -> IO (Result FilePath String)
selectParserSeedForSnapshotWith frontend = do
    override <- lookupEnv parserSeedOverride
    case override of
        Nothing -> cachedParserSeedWith frontend
        Just path -> do
            present <- cachedProgramIfPresent "parser-seed" parserSeedHash
            case present of
                Error e -> pure (Error e)
                Ok cached -> do
                    verified <- readSeedSnapshot "parser" parserSeedSha256 path
                    case verified of
                        Error e -> pure (Error e)
                        Ok bytes -> case cached of
                            Just exe -> pure (Ok exe)
                            Nothing -> buildParserSeed [cachedSeed, besidesFrontend frontend] (`buildSeedExecutable` bytes)

buildParserSeed :: [IO (Result FilePath String)] -> (FilePath -> IO (Result () String)) -> IO (Result FilePath String)
buildParserSeed siblings build = do
    built <- try (parallelBuilds ((parser >>= stopOnRefusal) : map besides siblings))
    pure $ case built of
        Left (SeedRefused e) -> Error e
        Right results -> head results
  where
    parser = cachedProgram "parser-seed" parserSeedHash "the pinned native parser seed" build
    stopOnRefusal result = case result of
        Error e -> throwIO (SeedRefused e)
        ok -> pure ok
    besides other = (try other :: IO (Either SomeException (Result FilePath String))) >> pure (Error "unused")

besidesFrontend :: IO (Result FilePath String) -> IO (Result FilePath String)
besidesFrontend frontend = do
    ok <- try emitterSeedFile :: IO (Either SomeException (Result FilePath String))
    case ok of
        Right (Ok _) -> frontend
        _ -> pure (Error "unused")

newtype SeedRefused = SeedRefused String
    deriving (Show)

instance Exception SeedRefused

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
