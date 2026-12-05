module TestScheduling
    ( Arguments (..)
    , parseArguments
    , selectGroupNames
    , optInGroups
    , isOptIn
    , useWorkerProcesses
    , childCapabilities
    , assignShards
    , ciShardCount
    , runnerSpan
    , groupWeight
    , estimatedPeakMiB
    , memoryBudgetMiB
    , admitGroup
    , launchOrder
    , splitTestGroups
    , groupName
    , leafPaths
    , testScheduling
    ) where

import Control.Exception (evaluate)
import Data.Char (isDigit)
import Data.IORef (modifyIORef', newIORef, readIORef, writeIORef)
import Data.List (foldl', isInfixOf, isPrefixOf, minimumBy, sort, sortBy)
import System.Environment (getEnvironment, getExecutablePath)
import System.Exit (ExitCode (..))
import System.Process (CreateProcess (..), proc)
import Native (availableProcessors, readProcessOutput)
import System.Timeout (timeout)
import Data.Ord (comparing)
import qualified Data.Map.Strict as Map
import TestHarness (Test (..), TestResult, batchItems, testAssertEq, testAssertTrue, testCase)
import TestParserBootstrap (testParserBootstrap, parserBootstrapGroups)
import TestPipeline (selfHostedFamilyManifest)

data Arguments = Arguments
    { argumentJobs :: Maybe Int
    , argumentGroups :: [String]
    , argumentChild :: Bool
    , argumentShard :: Maybe (Int, Int)
    }
    deriving (Eq, Show)

parseArguments :: [String] -> Either String Arguments
parseArguments = go (Arguments Nothing [] False Nothing)
  where
    go arguments []
        | argumentChild arguments && argumentShard arguments /= Nothing = Left "--child cannot be combined with --shard"
        | otherwise = Right arguments
    go arguments ("--child" : rest) = go arguments{argumentChild = True} rest
    go arguments ("-j" : number : rest) = withJobs arguments number rest
    go arguments ("--jobs" : number : rest) = withJobs arguments number rest
    go arguments ("--shard" : shard : rest) = withShard arguments shard rest
    go _ ["-j"] = Left "-j needs a number of jobs"
    go _ ["--jobs"] = Left "--jobs needs a number of jobs"
    go _ ["--shard"] = Left "--shard needs k/n (1 <= k <= n)"
    go arguments (argument : rest)
        | "--jobs=" `isPrefixOf` argument = withJobs arguments (drop (length "--jobs=") argument) rest
        | "--shard=" `isPrefixOf` argument = withShard arguments (drop (length "--shard=") argument) rest
        | "-j" `isPrefixOf` argument && length argument > 2 = withJobs arguments (drop 2 argument) rest
        | "-" `isPrefixOf` argument = Left ("unknown option: " ++ argument)
        | otherwise = go arguments{argumentGroups = argumentGroups arguments ++ [argument]} rest
    withJobs arguments number rest = case positiveInt number of
        Just jobs -> go arguments{argumentJobs = Just jobs} rest
        Nothing -> Left ("-j needs a number of jobs (at least 1), not " ++ show number)
    withShard arguments text rest
        | argumentShard arguments /= Nothing = Left "--shard may only be specified once"
        | otherwise = case break (== '/') text of
            (indexText, '/' : countText) -> case (positiveInt indexText, positiveInt countText) of
                (Just index, Just count) | index <= count -> go arguments{argumentShard = Just (index, count)} rest
                _ -> invalidShard
            _ -> invalidShard
      where
        invalidShard = Left ("--shard needs k/n (1 <= k <= n), not " ++ show text)

positiveInt :: String -> Maybe Int
positiveInt text
    | null text || not (all isDigit text) = Nothing
    | otherwise = case reads text :: [(Integer, String)] of
        [(number, "")] | number >= 1 && number <= toInteger (maxBound :: Int) -> Just (fromInteger number)
        _ -> Nothing

-- Groups that run only when they are named (with the groups registered for them), and never in a shard: too slow
-- for every run of the suite
optInGroups :: [String]
optInGroups = ["testHostValidation", "testElaborateMutant", "testMirLists", "testMirMovesProof"]

isOptIn :: String -> Bool
isOptIn name = takeWhile (/= ':') name `elem` optInGroups

selectGroupNames :: Arguments -> [String] -> Either String [String]
selectGroupNames arguments names
    | not (null unknown) = Left ("unknown test groups: " ++ unwords unknown)
    | argumentShard arguments /= Nothing && any isOptIn expanded = Left "opt-in groups run only without --shard"
    | otherwise = Right [name | name <- names, requested name, inShard name]
  where
    chosen = argumentGroups arguments
    expansion name = [registered | registered <- names,
        registered == name || (name ++ ":") `isPrefixOf` registered]
    unknown = [name | name <- chosen, null (expansion name)]
    expanded = concatMap expansion chosen
    requested name = if null chosen then not (isOptIn name) else name `elem` expanded
    assignments = case argumentShard arguments of
        Nothing -> []
        Just (_, count) -> assignShards count (filter (not . isOptIn) names)
    inShard name = case argumentShard arguments of
        Nothing -> True
        Just (index, _) -> lookup name assignments == Just index

useWorkerProcesses :: Arguments -> Int -> Int -> Bool
useWorkerProcesses arguments jobs selectedCount =
    not (argumentChild arguments) && jobs > 1 && selectedCount > 0

-- A child's share of the processors the run may use: a runner left with fewer groups than workers (a bootstrap runner
-- with its one group) gives each of them the processors the missing workers would have had.
childCapabilities :: Int -> Int -> Int -> Int
childCapabilities jobs processors groups = max 1 (min jobs processors `div` max 1 (min jobs groups))

-- The runners of the CI matrix (.github/workflows/ci.yml) besides the host runner
ciShardCount :: Int
ciShardCount = 15

assignShards :: Int -> [String] -> [(String, Int)]
assignShards count names
    | count <= 0 = []
    -- Run 41883710449: sibling compiler tests contended with the private cold bootstrap.
    | count == ciShardCount && not (null isolated) =
        [(name, normalShards !! (index - 1))
            | (name, index) <- assignShards (length normalShards) (filter (\name -> name `notElem` map fst isolated) names)]
        ++ isolated
    | otherwise = [(name, index) | (index, assigned) <- zip [1 ..] (foldl' place (replicate (min count (length names)) []) ordered), name <- assigned]
  where
    isolated = [(name, index) | (name, index) <- zip bootstrapGroups [count - 3 ..], name `elem` names]
    normalShards = [index | index <- [1 .. count], index `notElem` map snd isolated]
    -- Longest first, then place where memory admission leaves the earliest finish.
    -- Co-locate groups that share the expensive nativeCopiesProbe build so cold CI builds it once instead of four times.
    copiesProbeGroups = ["testMirCopiesParity", "testMirCopiesFused", "testMirPacks", "testMirCopyKeys"]
    copiesBundle = [g | g <- copiesProbeGroups, g `elem` names]
    copiesLeader = case copiesBundle of g : _ -> Just g; [] -> Nothing
    copiesFollowers = drop 1 copiesBundle
    ordered = sortBy (comparing (negate . unitWeight)) (filter (`notElem` copiesFollowers) names)
    unitWeight name
        | Just name == copiesLeader = sum (map groupWeight copiesBundle)
        | otherwise = groupWeight name
    bundleFor name
        | Just name == copiesLeader = copiesBundle
        | otherwise = [name]
    place shards name =
        let adding = bundleFor name
            cost (index, assigned) =
                let shardSpan = runnerSpan (assigned ++ adding)
                 in (not (null assigned), if shardSpan >= 715 then shardSpan else 0, sum (map groupWeight assigned), shardSpan, index :: Int)
            target = (\(_, _, _, _, index) -> index) (minimum (map cost (zip [1 ..] shards)))
         in [if index == target then assigned ++ adding else assigned | (index, assigned) <- zip [1 ..] shards]

-- The worker processes of a CI runner (.github/workflows/ci.yml: -j 4)
ciWorkers :: Int
ciWorkers = 4

-- When each group of a runner starts, as the harness runs them (TestTersus.runInParallel): in launch order, as many at
-- once as there are workers and the memory budget admits, each taking its weight; with the groups running and the
-- memory charged once it has started
admissionTrace :: [String] -> [(Int, Int, Int, String)]
admissionTrace = go 0 [] . launchOrder id
  where
    go now running queue = case (if length running < ciWorkers then admitGroup memoryBudgetMiB estimatedPeakMiB (charged running) queue else Nothing) of
        Just (name, rest) ->
            let started = (now + groupWeight name, name) : running
             in (now, length started, charged started, name) : go now started rest
        Nothing -> case sort running of
            (finish, _) : others -> go finish others queue
            [] -> []
    charged running = sum [estimatedPeakMiB name | (_, name) <- running]

-- How long a runner takes for the groups
runnerSpan :: [String] -> Int
runnerSpan names = maximum (0 : [start + groupWeight name | (start, _, _, name) <- admissionTrace names])

-- Rebuilds its validator in each process rather than reading the old, much larger decoded cache entry.
-- Recent CI batches topped out at 2.3 GiB in the worker; charge 4.5 GiB for cold and subprocess headroom.
isSelfHosted :: String -> Bool
isSelfHosted = isPrefixOf "testMirSelfHosted:"

-- Material timing changes use the median of min(CPU, wall) from recent CI logs (dev/ci_weights.py).
-- The rebatched emitter rows estimate one shared link/ownership preparation and per-worker native startup.
groupWeight :: String -> Int
groupWeight name = Map.findWithDefault 1 name weightTable

-- (looked up for every step of every runner's simulation while the shards are assigned)
weightTable :: Map.Map String Int
weightTable = Map.fromList measuredWeights

measuredWeights :: [(String, Int)]
measuredWeights =
    [ ("testArrays", 40)
    , ("testAstData:1/4", 30)
    , ("testAstData:2/4", 152)
    , ("testAstData:3/4", 206)
    , ("testAstData:4/4", 25)
    , ("testAstReader:1/4", 86)
    , ("testAstReader:2/4", 42)
    , ("testAstReader:3/4", 57)
    , ("testAstReader:4/4", 346)
    , ("testBootstrap", 1804)
    , ("testBorrow", 121)
    , ("testBox", 47)
    , ("testBuiltinRegistry", 1)
    , ("testBytes", 52)
    , ("testCallsAndReturnJoin", 26)
    , ("testCallsUseContracts", 66)
    , ("testCfgValidation", 36)
    , ("testCli", 246)
    , ("testClosures", 51)
    , ("testConnectives", 54)
    , ("testControlFlow", 28)
    , ("testCopies", 66)
    , ("testCrashRegression", 14)
    , ("testCrlf", 7)
    , ("testDataCodec", 158)
    , ("testDeref", 13)
    , ("testDifferential:1/4", 23)
    , ("testDifferential:2/4", 246)
    , ("testDifferential:3/4", 62)
    , ("testDifferential:4/4", 9)
    , ("testEmitterProvenance", 1)
    , ("testEnumCast", 30)
    , ("testEnums", 44)
    , ("testEq", 23)
    , ("testEqualityByParts", 12)
    , ("testErgonomics", 91)
    , ("testExamples", 76)
    , ("testFirstLast", 10)
    , ("testFncReview", 115)
    , ("testForLoops", 25)
    , ("testForallInstantiation", 18)
    , ("testForallLoops", 11)
    , ("testForallProof", 12)
    , ("testForallSyntax", 25)
    , ("testFreestanding", 46)
    , ("testFrontendBootstrap", 604)
    , ("testFunctionCalls", 18)
    , ("testGenericLists", 14)
    , ("testGenerics", 35)
    , ("testGoalSlices", 22)
    , ("testHashMap", 35)
    , ("testHashSet", 22)
    , ("testHaskellParity", 10)
    , ("testHeldReferences", 50)
    , ("testHostValidation:astReader", 77)
    , ("testHostValidation:elaborator", 680)
    , ("testHostValidation:emitter", 370)
    , ("testHostValidation:mirErase", 89)
    , ("testHostValidation:mirReader", 51)
    , ("testHostValidation:mirVerify", 108)
    , ("testHostValidation:parser", 235)
    , ("testIfJoin", 24)
    , ("testInferredInvariants", 48)
    , ("testIntRange", 21)
    , ("testLibModules", 16)
    , ("testLinearArithmetic", 33)
    , ("testLink", 94)
    , ("testLinkNative", 165)
    , ("testListProofs", 12)
    , ("testLists", 29)
    , ("testMir", 24)
    , ("testMirCopies", 1)
    , ("testMirCopiesFused", 4)
    , ("testMirCopiesParity", 87)
    , ("testMirCopyKeys", 1)
    , ("testMirData", 118)
    , ("testMirEmit:1/4", 370)
    , ("testMirEmit:2/4", 634)
    , ("testMirEmit:3/4", 64)
    , ("testMirEmit:4/4", 24)
    , ("testMirEmitPrograms", 145)
    , ("testMirEmitRecords", 8)
    , ("testMirEncodeCore", 291)
    , ("testMirErase", 267)
    , ("testMirEvalLists", 11)
    , ("testMirFusedPasses", 23)
    , ("testMirLowered:1/4", 51)
    , ("testMirLowered:2/4", 326)
    , ("testMirLowered:3/4", 536)
    , ("testMirLowered:4/4", 53)
    , ("testMirMono", 318)
    , ("testMirMonoOwnership", 12)
    , ("testMirMoves", 423)
    , ("testMirOwnership", 194)
    , ("testMirPacks", 2)
    , ("testMirReader", 479)
    , ("testMirSelfHosted:1/4", 50)
    , ("testMirSelfHosted:2/4", 79)
    , ("testMirSelfHosted:3/4", 52)
    , ("testMirSelfHosted:4/4", 42)
    , ("testMirSupport", 440)
    , ("testMirValidationMono", 137)
    , ("testMirVerify:1/4", 82)
    , ("testMirVerify:2/4", 72)
    , ("testMirVerify:3/4", 92)
    , ("testMirVerify:4/4", 67)
    , ("testMirVerifyPrograms", 219)
    , ("testModules:1/4", 121)
    , ("testModules:2/4", 66)
    , ("testModules:3/4", 146)
    , ("testModules:4/4", 91)
    , ("testModulo", 18)
    , ("testMulDivNegative", 14)
    , ("testNative:1/4", 166)
    , ("testNative:2/4", 118)
    , ("testNative:3/4", 158)
    , ("testNative:4/4", 156)
    , ("testNativeErgonomics", 79)
    , ("testNativeStorageModules:contracts", 11)
    , ("testNativeStorageModules:emitter", 308)
    , ("testNativeStorageModules:helpers", 22)
    , ("testNativeStorageModules:parser", 114)
    , ("testOwnership", 236)
    , ("testOwnershipCodec", 114)
    , ("testOwnershipInterpreted", 190)
    , ("testOwnershipMetadata", 1)
    , ("testParity:mirReader", 85)
    , ("testParity:validation:1/4", 169)
    , ("testParity:validation:2/4", 157)
    , ("testParity:validation:3/4", 108)
    , ("testParity:validation:4/4", 64)
    , ("testParse", 7)
    , ("testParseEval", 10)
    , ("testParseVal", 12)
    , ("testParseValFail", 17)
    , ("testParser:1/4", 668)
    , ("testParser:2/4", 278)
    , ("testParser:3/4", 402)
    , ("testParser:4/4", 226)
    , ("testParserBootstrap:1/2", 1141)
    , ("testParserBootstrap:2/2", 961)
    , ("testParserOracle", 50)
    , ("testParserUnicode", 23)
    , ("testPhase1Cache", 103)
    , ("testPhase1Packages", 28)
    , ("testPhase2Packages", 48)
    , ("testPipeline", 11)
    , ("testPointers", 67)
    , ("testPrecedence", 9)
    , ("testPrettyProofs", 9)
    , ("testRecursion", 21)
    , ("testRefinedArithmetic", 18)
    , ("testScheduling", 41)
    , ("testSeedInput", 1)
    , ("testSequence", 61)
    , ("testSharedCache:1/4", 83)
    , ("testSharedCache:2/4", 495)
    , ("testSharedCache:3/4", 46)
    , ("testSharedCache:4/4", 124)
    , ("testSharedCacheProbe", 1)
    , ("testSolverCache", 8)
    , ("testStdGraph", 31)
    , ("testStorageErasureRetry", 2)
    , ("testStrings", 97)
    , ("testStructs", 38)
    , ("testTermination", 23)
    , ("testThreads", 37)
    , ("testTraits", 84)
    , ("testTypeCheck", 15)
    , ("testUserRewriteValidation", 15)
    , ("testValidateWithExpectedMatch", 8)
    , ("testValidateWithExpectedMismatch", 7)
    , ("testValidationCache", 31)
    , ("testValidationFail", 41)
    , ("testVariadic", 83)
    , ("testVerdictLocks", 18)
    ]

-- The budget leaves the OS and runner of the 16 GB CI machine about 3.6 GiB.
-- Use observed process peaks plus headroom (dev/ci_weights.py --peaks). These are admission estimates, not limits.
estimatedPeakMiB :: String -> Int
estimatedPeakMiB name
    | isSelfHosted name = 3072
    | otherwise = Map.findWithDefault 1024 name peakTable

peakTable :: Map.Map String Int
peakTable = Map.fromList measuredPeaksMiB

-- Any of the four shared MIR probes can own the cold build; charge it in each.
measuredPeaksMiB :: [(String, Int)]
measuredPeaksMiB =
    [ ("testArrays", 6400)
    , ("testAstData:1/4", 3328)
    , ("testAstData:2/4", 3328)
    , ("testAstData:3/4", 4096)
    , ("testAstData:4/4", 1792)
    , ("testAstReader:1/4", 4096)
    , ("testAstReader:2/4", 3584)
    , ("testAstReader:3/4", 4608)
    , ("testAstReader:4/4", 4096)
    , ("testBootstrap", 11776)
    , ("testBorrow", 4352)
    , ("testBox", 2816)
    , ("testBytes", 2816)
    , ("testCallsAndReturnJoin", 2816)
    , ("testCallsUseContracts", 2816)
    , ("testCfgValidation", 10240)
    , ("testCli", 3072)
    , ("testClosures", 2816)
    , ("testConnectives", 2816)
    , ("testControlFlow", 2816)
    , ("testCopies", 2816)
    , ("testCrashRegression", 2816)
    , ("testCrlf", 2816)
    , ("testDataCodec", 3584)
    , ("testDeref", 2560)
    , ("testDifferential:1/4", 2304)
    , ("testDifferential:2/4", 5376)
    , ("testDifferential:3/4", 2048)
    , ("testEmitterProvenance", 1536)
    , ("testEnumCast", 2816)
    , ("testEnums", 2816)
    , ("testEq", 2816)
    , ("testEqualityByParts", 2816)
    , ("testErgonomics", 2816)
    , ("testExamples", 2816)
    , ("testFirstLast", 2816)
    , ("testForLoops", 2816)
    , ("testForallInstantiation", 2816)
    , ("testForallLoops", 2816)
    , ("testForallProof", 2816)
    , ("testForallSyntax", 2816)
    , ("testFreestanding", 2816)
    , ("testFrontendBootstrap", 14336)
    , ("testFunctionCalls", 2816)
    , ("testGenericLists", 2816)
    , ("testGenerics", 2816)
    , ("testGoalSlices", 2816)
    , ("testHashMap", 2816)
    , ("testHashSet", 2816)
    , ("testHaskellParity", 2816)
    , ("testHeldReferences", 2816)
    , ("testHostValidation:astReader", 1536)
    , ("testHostValidation:elaborator", 14336)
    , ("testHostValidation:emitter", 9472)
    , ("testHostValidation:mirErase", 1536)
    , ("testHostValidation:mirReader", 1536)
    , ("testHostValidation:mirVerify", 1792)
    , ("testHostValidation:parser", 3072)
    , ("testIfJoin", 2816)
    , ("testInferredInvariants", 2816)
    , ("testIntRange", 2816)
    , ("testLibModules", 2816)
    , ("testLinearArithmetic", 2816)
    , ("testLink", 5120)
    , ("testLinkNative", 5888)
    , ("testListProofs", 2816)
    , ("testLists", 2816)
    , ("testMir", 2816)
    , ("testMirCopiesFused", 8704)
    , ("testMirCopiesParity", 8704)
    , ("testMirCopyKeys", 8704)
    , ("testMirData", 2816)
    , ("testMirEmit:1/4", 9216)
    , ("testMirEmit:2/4", 7680)
    , ("testMirEmit:3/4", 6912)
    , ("testMirEmit:4/4", 2560)
    , ("testMirEmitPrograms", 2560)
    , ("testMirEmitRecords", 2560)
    , ("testMirEncodeCore", 7680)
    , ("testMirErase", 3584)
    , ("testMirEvalLists", 2816)
    , ("testMirFusedPasses", 2816)
    , ("testMirLowered:1/4", 2304)
    , ("testMirLowered:2/4", 5376)
    , ("testMirLowered:3/4", 3584)
    , ("testMirLowered:4/4", 2560)
    , ("testMirMono", 8192)
    , ("testMirMonoOwnership", 2048)
    , ("testMirOwnership", 2816)
    , ("testMirPacks", 8704)
    , ("testMirReader", 3328)
    , ("testMirSupport", 8704)
    , ("testMirVerify:1/4", 3328)
    , ("testMirVerify:2/4", 5632)
    , ("testMirVerify:3/4", 5120)
    , ("testMirVerify:4/4", 7680)
    , ("testMirVerifyPrograms", 3584)
    , ("testModules:1/4", 3840)
    , ("testModules:2/4", 4096)
    , ("testModules:3/4", 3328)
    , ("testModules:4/4", 2560)
    , ("testModulo", 2816)
    , ("testMulDivNegative", 2816)
    , ("testNative:1/4", 2816)
    , ("testNative:2/4", 2816)
    , ("testNative:3/4", 2816)
    , ("testNative:4/4", 2816)
    , ("testNativeErgonomics", 2560)
    , ("testNativeStorageModules:emitter", 9216)
    , ("testNativeStorageModules:helpers", 2816)
    , ("testNativeStorageModules:parser", 3328)
    , ("testOwnership", 3072)
    , ("testOwnershipCodec", 5376)
    , ("testOwnershipInterpreted", 8192)
    , ("testParity:mirReader", 3328)
    , ("testParity:validation:1/4", 2816)
    , ("testParity:validation:2/4", 2816)
    , ("testParity:validation:3/4", 2816)
    , ("testParity:validation:4/4", 3072)
    , ("testParse", 2816)
    , ("testParseEval", 2816)
    , ("testParseVal", 2816)
    , ("testParseValFail", 2816)
    , ("testParser:1/4", 4864)
    , ("testParser:2/4", 4096)
    , ("testParser:3/4", 5120)
    , ("testParser:4/4", 4352)
    , ("testParserBootstrap:1/2", 11008)
    , ("testParserBootstrap:2/2", 6912)
    , ("testParserOracle", 4352)
    , ("testParserUnicode", 2816)
    , ("testPhase1Cache", 7424)
    , ("testPhase1Packages", 2816)
    , ("testPhase2Packages", 2560)
    , ("testPipeline", 2816)
    , ("testPointers", 2816)
    , ("testPrecedence", 2816)
    , ("testPrettyProofs", 2816)
    , ("testRecursion", 2816)
    , ("testRefinedArithmetic", 2816)
    , ("testSequence", 2816)
    , ("testSharedCache:1/4", 4608)
    , ("testSharedCache:2/4", 5888)
    , ("testSharedCache:3/4", 4608)
    , ("testSharedCache:4/4", 5120)
    , ("testSolverCache", 2816)
    , ("testStdGraph", 2816)
    , ("testStrings", 2816)
    , ("testStructs", 2816)
    , ("testTermination", 2816)
    , ("testThreads", 2816)
    , ("testTraits", 2816)
    , ("testTypeCheck", 2816)
    , ("testUserRewriteValidation", 2560)
    , ("testValidateWithExpectedMismatch", 2560)
    , ("testValidationCache", 2816)
    , ("testValidationFail", 2816)
    , ("testVariadic", 2816)
    , ("testVerdictLocks", 3328)
    , ("testMirMoves", 5888)
    , ("testFncReview", 3584)
    , ("testMirSelfHosted:1/4", 2816)
    , ("testMirSelfHosted:2/4", 2816)
    , ("testMirSelfHosted:4/4", 2816)
    , ("testMirValidationMono", 3584)
    , ("testNativeStorageModules:contracts", 2816)
    , ("testValidateWithExpectedMatch", 2560)
    ]

memoryBudgetMiB :: Int
memoryBudgetMiB = 12288

-- The first queued group whose estimate fits beside the running ones; with none running, the first group,
-- however large, so that a group estimated over the budget runs alone instead of never.
admitGroup :: Int -> (a -> Int) -> Int -> [a] -> Maybe (a, [a])
admitGroup budget estimate used queue = case break fits queue of
    (before, item : after) -> Just (item, before ++ after)
    (_, []) -> Nothing
  where
    fits item = used == 0 || used + estimate item <= budget

-- Launch groups over half the memory budget first so medium-memory groups cannot cascade and starve them at the tail;
-- longest first within each tier.
launchOrder :: (a -> String) -> [a] -> [a]
launchOrder name = sortBy (comparing (\item -> (estimatedPeakMiB (name item) <= memoryBudgetMiB `div` 2, negate (groupWeight (name item)))))

groupName :: Test -> String
groupName (TestCase name _) = name
groupName (TestList name _) = name
groupName (TestParallel name _) = name

leafTests :: Test -> [Test]
leafTests test@TestCase{} = [test]
-- Groups that share an expensive fixture or overwrite the same native test file must stay in one process.
leafTests test@(TestList name _) | name `elem` ["memory", "linked emitter"] = [test]
leafTests (TestList name tests) = [TestList name [leaf] | test <- tests, leaf <- leafTests test]
leafTests (TestParallel name tests) = [TestParallel name [leaf] | test <- tests, leaf <- leafTests test]

leafActions :: Test -> [([String], IO TestResult)]
leafActions (TestCase name action) = [([name], action)]
leafActions (TestList name tests) = under name tests
leafActions (TestParallel name tests) = under name tests

under :: String -> [Test] -> [([String], IO TestResult)]
under name tests = [(name : path, action) | test <- tests, (path, action) <- leafActions test]

leafPaths :: Test -> [[String]]
leafPaths = map fst . leafActions

splitTestGroups :: Int -> Test -> [Test]
splitTestGroups count original
    | count <= 1 = [original]
    | otherwise =
        [TestList (groupName original ++ ":" ++ show index ++ "/" ++ show batchCount)
            (map snd (sortBy (comparing fst) leaves))
        | (_, index, leaves) <- bins]
  where
    units = zip [0 :: Int ..] (leafTests original)
    batchCount = min count (length units)
    bins = foldl' assign [(0, index, []) | index <- [1 .. batchCount]]
        (sortBy (comparing (negate . unitWeight . snd)) units)
    assign batches unit@(_, test) =
        let (_, target, _) = minimumBy (comparing (\(weight, index, _) -> (weight, index))) batches
         in [if index == target then (weight + unitWeight test, index, unit : leaves) else batch
            | batch@(weight, index, leaves) <- batches]
    unitWeight :: Test -> Int
    unitWeight test = case concat (leafPaths test) of
        path | any (`elem` path) ["a candidate's mistakes are not agreements", "the elaborator's refusal words, arena checks and renumbering"] -> 200
        path | "the text protocol loses nothing" `elem` path -> 70
        path | any (`elem` path) ["first storage demand retries after parser seed repair", "embedded reuse requires identical loaded compiler input"] -> 120
        path | any (`elem` path) ["changed core, driver and wire certificates cannot publish a checked validator", "frozen tool reuse keeps the full freshly validated program"] -> 70
        path | any (`elem` path) ["whole corpus parity", "whole parsed and elaborated source corpus", "whole corpus native round trip", "the text protocol loses nothing over the corpus"] -> 60
        path | "linked emitter" `elem` path -> 60
        path | "validator package keeps bare helpers and reference calls never run driver main" `elem` path -> 250
        path | "late top-level definitions consume expression types once" `elem` path && last path == "0" -> 110
        path | "native-module-loader" `elem` path && "lib/parser/parser.tersus" `elem` path -> 85
        path | "lib/mir/emit/emit.tersus" `elem` path || "lib/mir/mir_reader/mir_reader.tersus" `elem` path -> 30
        path | "the IR of a loop, interpreted" `elem` path || "raw lists and Boxes library" `elem` path -> 30
        path | "products" `elem` path && last path == "3" -> 70
        path | "MIR sequences" `elem` path && last path `elem` ["19", "11", "23"] -> 50
        path | "MIR sequences" `elem` path && last path `elem` ["27", "3"] -> 25
        path | "MIR loops" `elem` path && last path `elem` ["19", "11"] -> 32
        path | "MIR data" `elem` path && last path == "19" -> 32
        path | "MIR list updates" `elem` path && last path `elem` ["6", "14", "2"] -> 24
        path | "MIR loops" `elem` path -> 32
        path | "corpus" `elem` path && any (`elem` path) ["examples", "lib/elaborate/elaborate.tersus"] -> 60
        path | "diagnostic observation borrows the parser state without copying its arena" `elem` path -> 40
        path | any (`elem` path) ["compileFromValidated reuses the exact validated sentinel", "changed embedded source still fails validation independently", "truncated named List declaration is refused natively"] -> 60
        path | "MIR branches" `elem` path -> 16
        path | any (`elem` path) ["MIR contracts", "MIR sequences", "MIR data", "MIR list updates"] -> 8
        path | "interpreted" `elem` path || "pre-erasure, interpreted" `elem` path
            || "function-list identity, interpreted" `elem` path || "call metadata, interpreted" `elem` path -> 5
        _ -> length (leafPaths test)

-- Observe the real dispatch through the existing no-compiler probe group.
routingProbe :: [String] -> Maybe Int -> Bool -> Bool -> IO TestResult
routingProbe arguments capabilities worker summarized = do
    self <- getExecutablePath
    inherited <- getEnvironment
    let environment = [("TERSUS_TEST_ROUTING_PROBE", "1"), ("TERSUS_TEST_RTS_STATS", "1")]
            ++ [(key, value) | (key, value) <- inherited, key `notElem` ["TERSUS_TEST_ROUTING_PROBE", "TERSUS_TEST_RTS_STATS"]]
    outcome <- timeout 30000000 (readProcessOutput
        (proc self (arguments ++ ["+RTS", "-N2", "-RTS"])){env = Just environment} "")
    pure $ case outcome of
        Nothing -> Just "routing probe did not finish"
        Just (code, output, errors) ->
            let actualCaps = [line | line <- lines output, "[CAPABILITIES]" `isPrefixOf` line]
                expectedCaps = maybe [] (\count -> ["[CAPABILITIES] " ++ show count]) capabilities
                starts = length [() | line <- lines output, "[START] testSharedCacheProbe" `isPrefixOf` line]
                times = length [() | line <- lines output, "[TIME] testSharedCacheProbe" `isPrefixOf` line]
                passes = length [() | line <- lines output, "[PASS] testSharedCacheProbe" `isPrefixOf` line]
                expectedPasses = maybe 0 (const 1) capabilities
             in if code == ExitSuccess && actualCaps == expectedCaps
                    && starts == (if worker then 1 else 0) && times == starts
                    && passes == expectedPasses
                    && ("Summary:" `isInfixOf` output) == summarized
                    && (not worker || maybe False (\count -> ("using -N" ++ show count) `isInfixOf` errors) capabilities)
                    then Nothing
                    else Just ("unexpected worker routing: " ++ show (code, output, errors))

testScheduling :: [String] -> [(Test, [Test])] -> Test
testScheduling names batches = TestList "testScheduling"
    [ testCase "no flags select every group but the opt-in ones" $
        testAssertEq (parseArguments [] >>= (`selectGroupNames` names)) (Right suite)
    , testCase "job forms and group filters are preserved" $
        testAssertTrue (all (== Right (Arguments (Just 2) ["testCli"] False Nothing))
            [parseArguments ["testCli", "-j", "2"], parseArguments ["--jobs", "2", "testCli"],
             parseArguments ["-j2", "testCli"], parseArguments ["--jobs=2", "testCli"]])
    , testCase "both shard forms parse alongside jobs and filters" $
        testAssertTrue (all (== Right (Arguments (Just 4) ["testCli"] False (Just (2, 3))))
            [parseArguments ["--shard", "2/3", "-j", "4", "testCli"],
             parseArguments ["testCli", "--jobs=4", "--shard=2/3"]])
    , testCase "malformed, duplicate and child shard flags are rejected" $
        testAssertTrue (all isLeft
            ([parseArguments ["--shard", text] | text <- invalidShards]
                ++ map parseArguments [["--shard"], ["--shard="], ["--shard", "1/3", "--shard=2/3"],
                    ["--child", "--shard", "1/3"], ["--shard=1/3", "--child"]]))
    , testCase "invalid jobs and unknown options are rejected before tests" $
        testAssertTrue (all (isLeft . parseArguments)
            [["-j"], ["--jobs"], ["-j0"], ["--jobs=-1"], ["-j", "wat"], ["--shrad=1/3"]])
    , testCase "child arguments select the original single group without a shard" $
        testAssertEq (parseArguments ["testCli", "--child"] >>= (`selectGroupNames` names)) (Right ["testCli"])
    , testCase "worker dispatch preserves child, serial and empty routing" $
        let arguments child = Arguments (Just 4) [] child Nothing
         in testAssertTrue (useWorkerProcesses (arguments False) 4 1
            && useWorkerProcesses (arguments False) 4 2
            && not (useWorkerProcesses (arguments True) 4 1)
            && not (useWorkerProcesses (arguments False) 1 1)
            && not (useWorkerProcesses (Arguments Nothing [] False Nothing) 1 1)
            && not (useWorkerProcesses (arguments False) 4 0))
    , TestCase "explicit parallel single group uses one worker with the run's processors and RTS statistics" $ do
        processors <- availableProcessors
        routingProbe ["-j", "4", "testSharedCacheProbe"] (Just (min 4 processors)) True True
    , testCase "children share the run's processors among the groups that run at once" $
        testAssertEq [childCapabilities 4 4 40, childCapabilities 4 4 1, childCapabilities 4 4 2, childCapabilities 4 96 1, childCapabilities 4 2 1, childCapabilities 1 4 1, childCapabilities 4 4 0]
            [1, 4, 2, 4, 2, 1, 4]
    , TestCase "default single group retains the parent RTS" $
        routingProbe ["testSharedCacheProbe"] (Just 2) False True
    , TestCase "serial single group retains the parent RTS" $
        routingProbe ["-j", "1", "testSharedCacheProbe"] (Just 2) False True
    , TestCase "explicit parallel child stays in process and cannot recurse" $
        routingProbe ["-j", "4", "testSharedCacheProbe", "--child"] (Just 2) False False
    , TestCase "empty explicit parallel selection launches no child" $
        routingProbe ["-j", "4", "--shard", "999/999", "testSharedCacheProbe"] Nothing False True
    , testCase "all registered group names are unique" $
        testAssertEq (length names) (length (unique names))
    , testCase "the native-storage alias selects all four independent groups" $
        testAssertEq (filter ("testNativeStorageModules:" `isPrefixOf`) names)
            ["testNativeStorageModules:" ++ suffix | suffix <- ["helpers", "contracts", "parser", "emitter"]]
        <> testAssertEq (selectGroupNames (Arguments Nothing ["testNativeStorageModules"] False Nothing) names)
            (Right ["testNativeStorageModules:" ++ suffix | suffix <- ["helpers", "contracts", "parser", "emitter"]])
    , testCase "every group belongs to exactly one shard for every tested count" $
        testAssertTrue (all complete [1 .. length names + 1])
    , testCase "the CI shards reserve the last four for the bootstrap groups, one each" $
        let assigned = assignShards ciShardCount names
         in testAssertTrue (and [[name | (name, shard) <- assigned, shard == index] == [group]
                | (group, index) <- zip bootstrapGroups [ciShardCount - 3 ..]]
            && [(name, shard) | (name, shard) <- assigned, name `notElem` bootstrapGroups]
                == assignShards (ciShardCount - 4) (filter (`notElem` bootstrapGroups) names))
    , testCase "CI shard isolation retains aliases and filtered bootstrap selection" $
        testAssertTrue (all (\index ->
            selectGroupNames (Arguments Nothing ["testBootstrap"] False (Just (index, ciShardCount))) names
                == Right ["testBootstrap" | index == ciShardCount - 1]
            && selectGroupNames (Arguments Nothing ["testParserBootstrap"] False (Just (index, ciShardCount))) names
                == Right (["testParserBootstrap:1/2" | index == ciShardCount - 3] ++ ["testParserBootstrap:2/2" | index == ciShardCount - 2])
            && selectGroupNames (Arguments Nothing ["testFrontendBootstrap"] False (Just (index, ciShardCount))) names
                == Right ["testFrontendBootstrap" | index == ciShardCount]
            && selectGroupNames (Arguments Nothing ["testNative"] False (Just (index, ciShardCount))) names
                == Right [name | name <- names, "testNative:" `isPrefixOf` name,
                    lookup name (assignShards ciShardCount suite) == Just index]) [1 .. ciShardCount])
    , testCase "bootstrap isolation is limited to the CI shard count and handles sparse inputs" $
        let c = ciShardCount
         in testAssertTrue
            ( assignShards c ["testBootstrap"] == [("testBootstrap", c - 1)]
              && assignShards c ["testParserBootstrap:2/2"] == [("testParserBootstrap:2/2", c - 2)]
              && assignShards c ["testParserBootstrap:1/2"] == [("testParserBootstrap:1/2", c - 3)]
              && assignShards c ["testFrontendBootstrap"] == [("testFrontendBootstrap", c)]
              && assignShards c ["testParserBootstrap:2/2", "newA", "newB", "newC", "newD", "newE", "newF", "newG"]
                  == [("newA", 1), ("newB", 2), ("newC", 3), ("newD", 4), ("newE", 5), ("newF", 6), ("newG", 7), ("testParserBootstrap:2/2", c - 2)]
              && assignShards c ["testBootstrap", "testParserBootstrap:1/2", "testParserBootstrap:2/2"]
                  == [("testParserBootstrap:1/2", c - 3), ("testParserBootstrap:2/2", c - 2), ("testBootstrap", c - 1)]
              && assignShards c ["newA", "newB"] == [("newA", 1), ("newB", 2)]
              && assignShards 1 ["testBootstrap", "newA"] == [("testBootstrap", 1), ("newA", 1)]
              && sort (map snd (assignShards 2 ["testBootstrap", "newA"])) == [1, 2]
              && map snd (assignShards 7 ["testFrontendBootstrap"]) == [1]
              && null (assignShards 0 ["testBootstrap"])
              && null (assignShards c []))
    , testCase "examples and strings remain unbatched to avoid duplicate cold startup" $
        testAssertTrue (all (`elem` names) ["testExamples", "testStrings"]
            && not (any (\name -> "testExamples:" `isPrefixOf` name || "testStrings:" `isPrefixOf` name) names))
    , testCase "empty groups and invalid partition counts are safe" $
        testAssertTrue (null (assignShards 3 []) && null (assignShards 0 names) && null (assignShards (-1) names))
    , testCase "unprofiled groups are retained and ties are deterministic" $
        testAssertEq (assignShards 2 ["newA", "newB", "newC"]) [("newA", 1), ("newC", 1), ("newB", 2)]
    , testCase "largest measured registered groups are spread before small groups" $
        let groups = ["testNative:1/4", "testMirVerify:1/4", "testMirEmit:1/4", "testBootstrap"]
            assigned = assignShards 3 groups
            heaviest = take 3 (sortBy (comparing (negate . groupWeight)) groups)
         in testAssertEq (sort [shard | (name, shard) <- assigned, name `elem` heaviest]) [1, 2, 3]
    , testCase "every ordinary CI shard has a simulated test span below twelve minutes" $
        if maximum loads < 720 then Nothing else Just ("simulated spans: " ++ show loads)
    , testCase "CLI and cold bootstrap are covered exactly once" $
        testAssertTrue (all (\name -> length (filter ((== name) . fst) assignments) == 1)
            ("testCli" : bootstrapGroups))
    , testCase "explicit filters intersect the full-suite shard assignment" $
        testAssertTrue (all filtered [1 .. 3])
    , testCase "unknown explicit groups fail even on an empty shard" $
        testAssertTrue (isLeft (selectGroupNames (Arguments Nothing ["noSuchGroup"] False (Just (99, 99))) names))
    , testCase "huge valid shard counts do not allocate one bin per empty shard" $
        testAssertEq (selectGroupNames (Arguments Nothing [] False (Just (maxBound, maxBound))) names) (Right [])
    , testCase "corpus batches retain every indexed occurrence, duplicates and source order" $
        let values = zip [0 :: Int ..] ["same", "other", "same", "last", "same", "tail"]
            parts = [batchItems 4 batch values | batch <- [1 .. 4]]
         in testAssertTrue (sort (concat parts) == values && all (\part -> sort part == part) parts
            && null (batchItems 0 1 values) && null (batchItems 4 0 values) && null (batchItems 4 5 values))
    , testCase "AST and parser batches each retain one complete corpus chunk" $
        testAssertTrue (all (\(original, split) ->
            if groupName original `elem` ["testAstData", "testParser", "testAstReader"] then
                let label = case groupName original of
                        "testAstData" -> "whole parsed and lowered source corpus"
                        "testAstReader" -> "whole corpus native round trip"
                        _ -> "whole corpus parity"
                    chunks batch = [last path | path <- leafPaths batch, label `elem` path]
                 in all ((== 1) . length . chunks) split
                    && sort (concatMap chunks split) == ["1/4", "2/4", "3/4", "4/4"]
            else True) batches)
    , testCase "parser bootstrap partitions retain the original ten cold and four primed cases" $
        testAssertTrue (map (length . leafPaths) parserBootstrapGroups == [10,4]
            && sort (concatMap (map (drop 1) . leafPaths) parserBootstrapGroups) == sort (leafPaths testParserBootstrap)
            && map last (leafPaths (last parserBootstrapGroups))
                == ["default whole Pipeline refuses failed native bootstrap", "public emitter bootstrap failures repair before tool and library CAF initialization", "same-process transient failures repair without stale library or executable caches", "P0 P1 current-source fixpoint regenerates identical IR and P2 behavior"])
    , testCase "parser bootstrap aliases and child names select the two registered partitions" $
        testAssertTrue (aliasComplete (testParserBootstrap, parserBootstrapGroups)
            && all (\batch -> selectGroupNames (Arguments Nothing [groupName batch] True Nothing) names
                == Right [groupName batch]) parserBootstrapGroups)
    , testCase "all old leaf paths occur exactly once in the registered batches" $
        testAssertTrue (all (\(original, split) ->
            sort (leafPaths original) == sort (concatMap (map (drop 1) . leafPaths) split)) batches)
    , testCase "each expensive group has four nonempty registered batches (fewer if it has fewer cases) and no original duplicate" $
        testAssertTrue (all (\(original, split) -> length split == min 4 (length (leafTests original))
            && groupName original `notElem` names
            && all (\batch -> groupName batch `elem` names && not (null (leafPaths batch))) split) batches)
    -- The unprofiled fallback is weight 1, so weight > 1 for every batched and
    -- measured tail group catches a fallback to weight 1 without snapshotting
    -- the measured values themselves.
    , testCase "batched and measured tail groups retain weights above the unprofiled fallback" $
        testAssertTrue (all (> 1) ([groupWeight (groupName batch) | (_, split) <- batches, batch <- split]
                ++ map groupWeight ["testParity:validation:1/4", "testParity:validation:2/4", "testParity:validation:3/4", "testParity:validation:4/4", "testParity:mirReader", "testMirData", "testOwnership", "testMirEmitPrograms"]
                ++ map (groupWeight . groupName) parserBootstrapGroups)
            && all (> 0) (map groupWeight names))
    , testCase "old aliases expand to all batches without duplicates" $
        testAssertTrue (all aliasComplete batches)
    , testCase "alias filters intersect the full-suite shard assignment" $
        testAssertTrue (all (\batch -> all (aliasFiltered batch) [1 .. 4]) batches)
    , testCase "child batch names with punctuation select only that batch" $
        testAssertTrue (all (\(_, split) -> all (\batch ->
            (parseArguments [groupName batch, "--child"] >>= (`selectGroupNames` names))
                == Right [groupName batch]) split) batches)
    , TestCase "mixed fixed and parallel leaves execute once with every prefix retained" $ do
        seen <- newIORef ([] :: [Int])
        let action index = modifyIORef' seen (++ [index]) >> pure (Just ("result " ++ show index))
            leaf index = TestCase "duplicate label" (action index)
            fixture = TestList "root"
                [ TestParallel "parallel" [leaf 1, leaf 2]
                , TestList "fixed" [leaf 3, leaf 4]
                , TestList "memory" [leaf 5, leaf 6]
                ]
            split = splitTestGroups 4 fixture
            paths = concatMap (map (drop 1) . leafPaths) split
            actions = [map snd (leafActions batch) | batch <- split]
            traces = [[5,6], [1,4], [2], [3]]
            expected = [(trace, [Just ("result " ++ show index) | index <- trace]) | trace <- traces]
            observe = mapM (\batch -> do
                writeIORef seen []
                results <- sequence batch
                trace <- readIORef seen
                pure (trace, results))
            replace batch = case batch of
                [] -> []
                _ : rest -> action 99 : rest
            wrap original = modifyIORef' seen (++ [0]) >> original
        _ <- evaluate (sum (map length paths))
        beforeExecution <- readIORef seen
        actual <- observe actions
        equivalent <- observe (map (map (>>= pure)) actions)
        changed <- mapM observe
            [ map (drop 1) actions
            , map (\batch -> batch ++ take 1 batch) actions
            , map replace actions
            , map (map wrap) actions
            , map reverse actions
            ]
        pure (testAssertEq beforeExecution []
            <> testAssertEq actual expected
            <> testAssertEq equivalent expected
            <> testAssertTrue (all (/= expected) changed)
            <> testAssertEq (sort paths) (sort (leafPaths fixture)))
    , -- (the queries that compared the Haskell engine with the Tersus one went with the engine)
      testCase "every self-hosted query assertion remains in its family" $
        testAssertEq selfHostedFamilyManifest
            [("products", 225), ("relations", 27), ("entailment cache", 2), ("execution", 61), ("driver", 54),
             ("MIR contracts", 60), ("MIR arithmetic", 22), ("MIR sequences", 32), ("MIR data", 21),
             ("MIR list updates", 19), ("MIR branches", 14), ("MIR loops", 22), ("bridges", 19),
             ("join hull", 35), ("loop candidate provenance", 7), ("goal slices", 17)]
    , testCase "self-hosted batches can use separate CI runners" $
        let assigned = assignShards ciShardCount suite
         in testAssertTrue (length (unique [index | (name, index) <- assigned, isSelfHosted name]) > 1)
    , testCase "other original groups remain individually shardable" $
        testAssertEq (map snd (assignShards 4 ["testNative:1/4", "testNative:2/4", "testNative:3/4", "testNative:4/4"]))
            [1,2,3,4]
    , testCase "independent self-hosted batches can overlap within the memory budget" $
        let selfHosted = filter isSelfHosted names
         in testAssertTrue (runnerSpan selfHosted < sum (map groupWeight selfHosted))
    , testCase "fixed native memory_limit users stay ordered in one batch" $
        testAssertTrue (all (sameBatch "memory") batches)
    , testCase "linked emitter checks share one worker and stay in order" $
        testAssertTrue (all (sameBatch "linked emitter") batches
            && length [path | (original, _) <- batches, path <- leafPaths original, "linked emitter" `elem` path] == 3)
    , testCase "small and empty trees never create empty batches" $
        testAssertTrue (null (splitTestGroups 4 (TestList "empty" []))
            && map groupName (splitTestGroups 4 (testCase "single" Nothing)) == ["single:1/1"])
    , testCase "every MIR probe group can be charged as the cold build owner" $
        testAssertTrue (all ((>= 4608) . estimatedPeakMiB) ["testMirPacks", "testMirCopyKeys", "testMirCopiesParity", "testMirCopiesFused"])
    , testCase "every CI shard's groups launch once, with estimated memory within the budget whenever two run" $
        testAssertTrue (all (\index -> case selectGroupNames (Arguments Nothing [] False (Just (index, ciShardCount))) names of
            Right shard -> let trace = admissionTrace shard
                 in sort [name | (_, _, _, name) <- trace] == sort shard
                    && all (\(_, running, used, _) -> running < 2 || used <= memoryBudgetMiB) trace
            Left _ -> False) [1 .. ciShardCount])
    , testCase "the host runner's groups launch once, with estimated memory within the budget whenever two run" $
        case selectGroupNames (Arguments Nothing ["testHostValidation"] False Nothing) names of
            Right host -> let trace = admissionTrace host
                 in testAssertTrue (length host == 7 && sort [name | (_, _, _, name) <- trace] == sort host
                    && all (\(_, running, used, _) -> running < 2 || used <= memoryBudgetMiB) trace)
            Left e -> Just e
    , testCase "naming an opt-in group with a shard is refused" $
        testAssertTrue (isLeft (selectGroupNames (Arguments Nothing ["testHostValidation"] False (Just (1, ciShardCount))) names))
    , testCase "opt-in groups take no part in the shard assignment" $
        testAssertTrue (any isOptIn names && all (\count -> all (\index ->
            fmap (any isOptIn) (selectGroupNames (Arguments Nothing [] False (Just (index, count))) names) == Right False)
            [1 .. count]) [1, 3, 7])
    , testCase "a memory-heavy emitter check admits a small filler, not another large MIR group" $
        testAssertEq (admitWhileRoom ["testMirEmit:1/4", "testMirSupport", "testCli"]) ["testMirEmit:1/4", "testCli"]
    , testCase "the cold MIR encoder probe cannot overlap the emitter snapshot" $
        testAssertEq (admitWhileRoom ["testMirEncodeCore", "testMirEmit:1/4"]) ["testMirEncodeCore"]
    , testCase "cold CFG validation and arrays each run apart from the emitter check" $
        testAssertEq [admitWhileRoom ["testMirEmit:1/4", group] | group <- ["testCfgValidation", "testArrays"]]
            [["testMirEmit:1/4"], ["testMirEmit:1/4"]]
    , testCase "cold MIR snapshots and borrow checks do not share a worker-memory budget" $
        testAssertEq (admitWhileRoom ["testMirSupport", "testBorrow"]) ["testMirSupport"]
    , testCase "an oversized group runs alone, and launch order is longest work first with stable ties" $
        testAssertEq
            ( admitGroup 1000 snd 0 [("big", 4000 :: Int), ("small", 10)]
            , admitGroup 1000 snd 4000 [("big", 4000 :: Int), ("small", 10)]
            , launchOrder id ["newA", "testCli", "newB"]
            , launchOrder id ["testParity:validation:2/4", "testMirEmit:1/4"] )
            ( Just (("big", 4000), [("small", 10)])
            , Nothing
            , ["testCli", "newA", "newB"]
            , ["testMirEmit:1/4", "testParity:validation:2/4"] )
    ]
  where
    admitWhileRoom = go 0
      where
        go used queue = case admitGroup memoryBudgetMiB estimatedPeakMiB used queue of
            Just (name, rest) -> name : go (used + estimatedPeakMiB name) rest
            Nothing -> []
    suite = filter (not . isOptIn) names
    assignments = assignShards 3 suite
    normalCount = ciShardCount - length bootstrapGroups
    loads = [runnerSpan [name | (name, assigned) <- assignShards normalCount (filter (`notElem` bootstrapGroups) suite), assigned == index] | index <- [1 .. normalCount]]
    -- (the selections, which assign the shards again for each index, only for the counts CI could use)
    complete count =
        let assigned = assignShards count names
            selected = [selectGroupNames (Arguments Nothing [] False (Just (index, count))) names | index <- [1 .. count]]
         in sort (map fst assigned) == sort names
            && all (\(_, index) -> index >= 1 && index <= count) assigned
            && (count > ciShardCount || fmap (sort . concat) (sequence selected) == Right (sort suite))
    filtered index =
        let chosen = ["testCli", "testBootstrap"] ++ [groupName batch | (_, split) <- batches, batch <- take 1 split]
         in selectGroupNames (Arguments Nothing chosen False (Just (index, 3))) names
            == Right [name | name <- names, name `elem` chosen, lookup name assignments == Just index]
    aliasComplete (original, split) =
        let alias = groupName original
            expected = map groupName split
         in selectGroupNames (Arguments Nothing [alias] False Nothing) names == Right expected
            && selectGroupNames (Arguments Nothing (alias : expected ++ [alias]) False Nothing) names == Right expected
    aliasFiltered (original, split) index =
        selectGroupNames (Arguments Nothing [groupName original] False (Just (index, 4))) names
            == Right [groupName batch | batch <- split,
                lookup (groupName batch) (assignShards 4 suite) == Just index]
    sameBatch label (original, split) =
        let originalPaths = filter (elem label) (leafPaths original)
            holders = [filter (elem label) (map (drop 1) (leafPaths batch)) | batch <- split]
         in null originalPaths || filter (not . null) holders == [originalPaths]
    unique :: Eq a => [a] -> [a]
    unique = foldl' (\seen name -> if name `elem` seen then seen else name : seen) []
    invalidShards = ["", "1", "0/3", "1/0", "4/3", "-1/3", "1/-3", "1/3/2", "1//3", "/3", "1/", "one/3", "1/three", "1.0/3", " 1/3", "1/3 ", "1/+3", show (toInteger (maxBound :: Int) + 1) ++ "/3", "1/" ++ show (toInteger (maxBound :: Int) + 1)]
    isLeft (Left _) = True
    isLeft (Right _) = False

-- (in the order of the last four CI shards they are given)
bootstrapGroups :: [String]
bootstrapGroups = ["testParserBootstrap:1/2", "testParserBootstrap:2/2", "testBootstrap", "testFrontendBootstrap"]
