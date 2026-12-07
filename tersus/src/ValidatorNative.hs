-- The validator written in Tersus (lib/validation/), compiled to
-- native code and run as a program: this is how every program is
-- validated. The native encoder in the emitter (lib/mir/encode/, via
-- pass validation-encode / pass validation-mono-encode) serializes each
-- function into the text the validator's driver
-- (lib/validation/driver.tersus) reads; this module runs the compiled
-- validator on it, reads its verdict back, and looks up obligation notes
-- on demand (pass validation-note / pass validation-mono-note) when a
-- check is refused. The validator is built as
-- MirHousekeeping builds the checker and the eraser (by the emitter in the
-- cache) and kept in the cache under a name made of everything it is made
-- of. It is built without being validated: it is the bootstrap, and it is
-- used only once it has validated its own source, native storage and
-- freestanding runtime support. The
-- interpreted validator (SelfHostedMir.validateMirSubset) remains for
-- that test; nothing else runs it.
module ValidatorNative (withValidatorOperation, validateCompiled, validateCompiledUsing, validateCompiledUncached, validationRefusals, validationRefusalsFiltered, inBatches, validateLibrary, validationCacheHits, withVerdictLock, inParallel, cachedBootstrapEmitter, cachedBootstrapEmitterUsing, prepareCheckedBootstrap, cachedBootstrapSourceEmitter, cachedBootstrapSourceEmitterUsing, validatorKey, certificateKey, encodeSelfCheck, readSelfCheck, prepareTexts, prepareValidationWith, ValidationNotes (..), validateTexts, raiseStack, warmNativeTools) where

import Control.Concurrent.MVar (MVar, modifyMVar, modifyMVar_, newMVar, takeMVar, withMVar)
import Data.Bits ((.&.))
import Data.List (intercalate, isSuffixOf, sortOn, stripPrefix)
import Data.Ord (Down (..))
import Control.Exception (IOException, bracket, evaluate, try)
import Data.IORef (IORef, atomicModifyIORef', newIORef, readIORef)
import qualified Data.ByteString.Char8 as BS
import qualified Data.Map.Strict as Map
import System.Directory (createDirectoryIfMissing, doesFileExist, renameFile)
import System.Exit (ExitCode (..))
import System.FilePath (takeDirectory, (</>))
import GHC.IO.Handle.Lock (LockMode (..), hLock)
import System.IO (hClose)
import System.IO.Unsafe (unsafePerformIO)

import qualified Mir as M
import CacheLock (copyFileCloexec, openLockHandle, openTempFileCloexec)
import Hash (fingerprint, fingerprintBytes)
import MirHousekeeping (BootstrapInputs, bootstrapInputs, bootstrapInputsFor, cachedEmitter, cachedEmitterUsing,
    cachedParser, cachedSourceEmitterUsing, cachedUncheckedValidatorFromUsing, emitterIdentity, emitterIdentityUsing,
    emitterForIdentityUsing, guardEmitterDirectory, cachedEmitterContentKeyFor, prepareValidatorForUsing,
    nativeStorageUsing, prepareBootstrapUsing, prepareBootstrapSelecting, prepareColdToolInputs, cachedPreparedInput,
    bootstrapPackageLoader, bootstrapLibraries)
import MirPass (programData, programDataBytes, runValidationEncodePassBytesBSWith, runValidationNotePassBSWith,
    validationEncodeRequestBytes, validationMonoEncodeRequestBytes, validationMonoNoteRequestBytes,
    validationMonoRequest, validationNoteRequestBytes)
import EmitterProvenance (emitterSourcesMatch)
import Native (cacheDirectory, cacheLock, cachedProgram, cachedProgramIfPresent, availableProcessors, parallelBuilds, runCommandWithInputBytes, raiseStack)
import RuntimeSource (lowerRuntimeRawWith)
import SelfHostedMir (needsValidationMono, retainValidationTemplates, validationView)
import Syntax (parseImplCheckName)
import Utils (Result (..), mapResult)

-- Validate a program (one the MIR checker has accepted) with the compiled
-- Tersus validator. A program the bridge does not model is refused, not
-- waved through: there is no other validator to fall back to. The
-- messages are the ones the interpreted validator gives (see
-- SelfHostedMir.validateByTersus).
--
-- The verdict on a function is a function of the data the bridge makes
-- of it alone (that data holds the contracts of what it calls, the
-- invariants of the types it makes and the rules it uses), so a verdict
-- is kept for the rest of the process under that data, and a function
-- met again (a library's, in the next program) is not checked again.
validateCompiled :: M.Program -> Result () String
validateCompiled = validateCompiledUsing bootstrapInputs

validateCompiledUsing :: BootstrapInputs -> M.Program -> Result () String
validateCompiledUsing inputs = validateWith inputs False True

-- The same, with every function checked, for the tests of the cache
validateCompiledUncached :: M.Program -> Result () String
validateCompiledUncached = validateWith bootstrapInputs False False

-- The native storage library (lib/std/lists/lists.tersus and lib/std/box/box.tersus, linked),
-- with a List and a Box as the structs they are (physical validation encoding)
validateLibrary :: M.Program -> Result () String
validateLibrary = validateWith bootstrapInputs True True

{-# NOINLINE validateWith #-}
validateWith :: BootstrapInputs -> Bool -> Bool -> M.Program -> Result () String
validateWith inputs physical caching program = unsafePerformIO $ do
    encoded <- encodeNativeBytesUsing inputs physical program
    case encoded of
        Error e -> pure (Error e)
        Ok (producer, needsMono, mirBytes, entries) ->
            validateTextBytes
                (verdictsBytes inputs (Just producer) caching)
                (NativeNotes (nativeNoteFor producer (emitterForIdentityUsing inputs producer) physical needsMono mirBytes))
                entries

type EmitterProducer = (Bool, String, FilePath)

encodeRequest :: Bool -> Bool -> BS.ByteString -> BS.ByteString
encodeRequest physical needsMono input
    | needsMono = validationMonoEncodeRequestBytes physical input
    | otherwise = validationEncodeRequestBytes physical input

noteRequest :: Bool -> Bool -> String -> Int -> Int -> BS.ByteString -> BS.ByteString
noteRequest physical needsMono name block step input
    | needsMono = validationMonoNoteRequestBytes physical name block step input
    | otherwise = validationNoteRequestBytes physical name block step input

prepareViewData :: Bool -> M.Program -> Result (Bool, BS.ByteString) String
prepareViewData physical raw = case validationView physical raw of
    Left what -> Error (unmodeledFeature what)
    Right view ->
        let needsMono = needsValidationMono view
         in needsMono `seq` mapResult ((,) needsMono) (programDataBytes view)

encodeViewBytesWith :: EmitterProducer -> IO (Result FilePath String) -> Bool -> Bool -> BS.ByteString -> IO (Result [(String, BS.ByteString)] String)
encodeViewBytesWith producer emitter physical needsMono mirBytes = do
    encoded <- guardEmitterDirectory producer $
        runValidationEncodePassBytesBSWith emitter (encodeRequest physical needsMono mirBytes)
    pure $ case encoded of
        Error e -> Error e
        Ok (Left refusal) -> Error (unmodeledFeature refusal)
        Ok (Right entries) -> Ok entries

encodeNativeBytes :: Bool -> M.Program -> IO (Result (EmitterProducer, Bool, BS.ByteString, [(String, BS.ByteString)]) String)
encodeNativeBytes = encodeNativeBytesUsing bootstrapInputs

encodeNativeBytesUsing :: BootstrapInputs -> Bool -> M.Program -> IO (Result (EmitterProducer, Bool, BS.ByteString, [(String, BS.ByteString)]) String)
encodeNativeBytesUsing inputs physical raw = case prepareViewData physical raw of
    Error e -> pure (Error e)
    Ok (needsMono, mirBytes) -> do
        selected <- emitterIdentityUsing inputs
        case selected of
            Error e -> pure (Error e)
            Ok producer -> mapResult (\entries -> (producer, needsMono, mirBytes, entries)) <$>
                encodeViewBytesWith producer (emitterForIdentityUsing inputs producer) physical needsMono mirBytes

encodeViewWith :: EmitterProducer -> IO (Result FilePath String) -> Bool -> Bool -> BS.ByteString -> IO (Result [(String, String)] String)
encodeViewWith producer emitter physical needsMono mirBytes =
    mapResult (map (\(name, bytes) -> (name, BS.unpack bytes))) <$>
        encodeViewBytesWith producer emitter physical needsMono mirBytes

nativeNoteFor :: EmitterProducer -> IO (Result FilePath String) -> Bool -> Bool -> BS.ByteString -> String -> Int -> Int -> IO (Maybe String)
nativeNoteFor producer emitter physical needsMono mirBytes name block step = do
    result <- guardEmitterDirectory producer $
        runValidationNotePassBSWith emitter (noteRequest physical needsMono name block step mirBytes)
    pure $ case result of
        Ok note -> note
        Error _ -> Nothing

prepareValidationWith :: (String -> IO (Result (a, M.Program) String)) -> Bool -> M.Program -> IO (Result (Maybe a, M.Program) String)
prepareValidationWith run physical raw = case validationView physical raw of
    Left what -> pure (Error (unmodeledFeature what))
    Right view
        | not (needsValidationMono view) -> pure (Ok (Nothing, view))
        | otherwise -> case programData view of
            Error e -> pure (Error e)
            Ok input -> fmap (mapResult (\(producer, mono) -> (Just producer, retainValidationTemplates view mono))) (run (validationMonoRequest input))

-- Encoded validator wire texts for a program, produced by the native emitter pass
prepareTexts :: Bool -> M.Program -> Result [(String, String)] String
prepareTexts physical program = unsafePerformIO $
    mapResult (\(_, _, _, entries) -> [(name, BS.unpack bytes) | (name, bytes) <- entries]) <$>
        encodeNativeBytes physical program

unmodeledFeature :: String -> String
unmodeledFeature what = "the program uses a feature the Tersus validator does not model yet: " ++ what

newtype ValidationNotes = NativeNotes (String -> Int -> Int -> IO (Maybe String))

validateEntries :: ([a] -> IO (Result [Maybe (Int, Int, Int)] String)) -> ValidationNotes -> [(String, a)] -> IO (Result () String)
validateEntries check (NativeNotes lookupNote) entries = do
    checked <- check (map snd entries)
    case checked of
        Error e -> pure (Error e)
        Ok results -> case [(index, verdict) | (index, Just verdict@(status, _, _)) <- zip [0 ..] results, status /= 0] of
            [] -> pure (Ok ())
            (index, verdict@(status, block, step)) : _ -> do
                let name = fst (entries !! index)
                note <- if isUnprovedStatus status || status == 2 then lookupNote name block step else pure Nothing
                pure (Error (refusalMessage note name verdict))

validateTexts :: ([String] -> IO (Result [Maybe (Int, Int, Int)] String)) -> ValidationNotes -> [(String, String)] -> IO (Result () String)
validateTexts = validateEntries

validateTextBytes :: ([BS.ByteString] -> IO (Result [Maybe (Int, Int, Int)] String)) -> ValidationNotes -> [(String, BS.ByteString)] -> IO (Result () String)
validateTextBytes = validateEntries

isUnprovedStatus :: Int -> Bool
isUnprovedStatus status = status == 1 || status >= 16

hintReasons :: Int -> [String]
hintReasons mask =
    [label | (bit, label) <-
        [ (1, "slice capped")
        , (2, "saturation budget exhausted")
        , (4, "read-over-write split budget exhausted")
        , (8, "forall template cap reached")
        ]
    , mask .&. bit /= 0
    ]

splitNote :: Maybe String -> (Maybe String, [String])
splitNote Nothing = (Nothing, [])
splitNote (Just raw) = case stripPrefix "op:" raw of
    Just _ -> (Nothing, [])
    Nothing -> case break (== '\t') raw of
        (body, '\t' : ctx) | not (null ctx) -> (Just body, [ctx])
        (body, _) -> (Just body, [])

opNote :: Maybe String -> Maybe String
opNote (Just raw) = stripPrefix "op:" raw
opNote Nothing = Nothing

refusalMessage :: Maybe String -> String -> (Int, Int, Int) -> String
refusalMessage note name (status, block, step)
    | isUnprovedStatus status =
        let (cleanNote, ctxParts) = splitNote note
            limitParts = if status >= 16
                then case hintReasons (status - 16) of
                    [] -> []
                    rs -> ["validator limit: " ++ intercalate "; " rs]
                else []
            extra = ctxParts ++ limitParts
            suffix = if null extra then "" else " [" ++ intercalate "; " extra ++ "]"
         in case (cleanNote, parseImplCheckName name) of
                (Just text, Just (trait, owner, function)) -> "impl " ++ trait ++ " for " ++ owner ++ ": " ++ function ++ " does not meet what " ++ trait ++ " declares: could not prove " ++ text ++ suffix
                (Just text, Nothing) -> "Could not prove: " ++ text ++ " (in " ++ shown ++ ")" ++ suffix
                _ -> "Could not prove: an obligation could not be proved by the Tersus validator (in " ++ shown ++ ", block " ++ show block ++ ", step " ++ show step ++ ")" ++ suffix
    | status == 2 =
        let detail = case opNote note of
                Just op -> " (" ++ op ++ ")"
                Nothing -> ""
         in unmodeledMessage ("an operation in " ++ name ++ ", block " ++ show block ++ ", step " ++ show step ++ detail)
    | status == 3 = unmodeledMessage ("the control flow of " ++ name)
    | otherwise = unmodeledMessage ("a loop of " ++ name ++ " at block " ++ show block)
  where
    unmodeledMessage what = "the program uses a feature the Tersus validator does not model yet: " ++ what
    -- (MirCopies.packContracts: the reads of the pack in a variadic function's contracts)
    shown
        | "$contract" `isSuffixOf` name = "the contracts of " ++ take (length name - length "$contract") name
        | otherwise = name

-- Every function of a program checked, not only those before the first refused (as validateCompiled checks them),
-- with the verdicts validateCompiled keeps on disk: what each function refused, or that the validator could not
-- check it, in the program's order.
validationRefusals :: M.Program -> IO (Result [String] String)
validationRefusals = validationRefusalsFiltered Nothing

validationRefusalsFiltered :: Maybe [String] -> M.Program -> IO (Result [String] String)
validationRefusalsFiltered wanted raw = do
    encoded <- encodeNativeBytes False raw
    case encoded of
        Error e -> pure (Error e)
        Ok (producer, needsMono, mirBytes, entries) -> case selectEntries wanted entries of
            Error e -> pure (Error e)
            Ok selected -> stream producer needsMono mirBytes selected
  where
    matchesTarget target entryName =
        entryName == target
            || ("$" ++ target) `isSuffixOf` entryName
            || entryName == target ++ "$contract"
            || ("$" ++ target ++ "$contract") `isSuffixOf` entryName
    selectEntries Nothing entries = Ok entries
    selectEntries (Just targets) entries =
        case [t | t <- targets, not (any (matchesTarget t . fst) entries)] of
            (missing : _) -> Error ("No function named " ++ missing ++ " to check")
            [] -> Ok [entry | entry@(entryName, _) <- entries, any (`matchesTarget` entryName) targets]
    stream producer needsMono mirBytes entries = guardEmitterDirectory producer $ do
        namespace <- validatorKeyFor producer
        built <- validatorExecutableFor producer
        case (namespace, built) of
            (Error e, _) -> pure (Error e)
            (_, Error e) -> pure (Error e)
            (Ok key, Ok exe) -> do
                _ <- evaluate (fullyEvaluated key `seq` fullyEvaluated exe `seq` forcedEntries entries)
                checked <- inParallelBy (BS.length . snd) (\(_, bytes) -> storedOrCheckedBytes key (pure (Ok exe)) bytes) entries
                messages <- mapM (\((name, _), outcome) -> failure producer needsMono mirBytes name outcome) (zip entries checked)
                pure (Ok [message | Just message <- messages])
    forcedEntries items = foldr (\(name, bytes) rest -> fullyEvaluated name `seq` bytes `seq` rest) () items
    failure _ _ _ name (Error e) = pure (Just ("the compiled validator could not check " ++ name ++ ": " ++ e))
    failure producer needsMono mirBytes name (Ok verdict@(status, block, step))
        | status == 0 = pure Nothing
        | isUnprovedStatus status || status == 2 = do
            note <- nativeNoteFor producer (emitterForIdentityUsing bootstrapInputs producer) False needsMono mirBytes name block step
            pure (Just (refusalMessage note name verdict))
        | otherwise = pure (Just (refusalMessage Nothing name verdict))

inBatches :: Int -> ([a] -> IO (Result [String] String)) -> [a] -> IO (Result [String] String)
inBatches size work items = go items []
  where
    go [] done = pure (Ok (concat (reverse done)))
    go remaining done = case splitAt (max 1 size) remaining of
        (taken, rest) -> do
            answered <- work taken
            case answered of
                Error e -> pure (Error e)
                Ok found -> do
                    _ <- evaluate (foldr (seq . fullyEvaluated) () found)
                    go rest (found : done)

-- The verdicts already known, by the text of a function's data, and how
-- many times one has been used
{-# NOINLINE verdictCache #-}
verdictCache :: IORef (Map.Map String (Map.Map BS.ByteString (Int, Int, Int)))
verdictCache = unsafePerformIO (newIORef Map.empty)

{-# NOINLINE cacheHitCount #-}
cacheHitCount :: IORef Int
cacheHitCount = unsafePerformIO (newIORef 0)

validationCacheHits :: IO Int
validationCacheHits = readIORef cacheHitCount

-- The verdict on each function, in order, as far as the first that fails:
-- the validator checks the functions in order and stops at the first it
-- refuses, so a function after it has none (Nothing), and is never
-- reached when the verdicts are read in order
verdictsBytes :: BootstrapInputs -> Maybe EmitterProducer -> Bool -> [BS.ByteString] -> IO (Result [Maybe (Int, Int, Int)] String)
verdictsBytes inputs producer False = uncachedVerdictsBytes (maybe (validatorExecutableUsing inputs) (validatorExecutableForUsing inputs) producer)
verdictsBytes inputs producer True = \entries -> do
    selected <- maybe (emitterIdentityUsing inputs) (pure . Ok) producer
    case selected of
        Error e -> pure (Error e)
        Ok identity -> do
            namespace <- validatorKeyForUsing inputs identity
            case namespace of
                Error e -> pure (Error e)
                Ok key -> withValidatorOperationUsing inputs identity key (\exe -> cachedVerdictsBytes key exe entries)

uncachedVerdictsBytes :: IO (Result FilePath String) -> [BS.ByteString] -> IO (Result [Maybe (Int, Int, Int)] String)
uncachedVerdictsBytes exe entries = do
    _ <- evaluate (foldr seq () entries)
    checked <- inParallelBy BS.length (checkOneBytes exe) entries
    pure $ case [e | Error e <- checked] of
        e : _ -> Error e
        [] -> Ok [Just verdict | Ok verdict <- checked]

uncachedVerdicts :: IO (Result FilePath String) -> [String] -> IO (Result [Maybe (Int, Int, Int)] String)
uncachedVerdicts exe = uncachedVerdictsBytes exe . map BS.pack

-- Keep misses on one certified namespace; source drift must refuse, not mix producers.
withValidatorOperation :: (Bool, String, FilePath) -> String -> (IO (Result FilePath String) -> IO (Result a String)) -> IO (Result a String)
withValidatorOperation = withValidatorOperationUsing bootstrapInputs

withValidatorOperationUsing :: BootstrapInputs -> EmitterProducer -> String -> (IO (Result FilePath String) -> IO (Result a String)) -> IO (Result a String)
withValidatorOperationUsing inputs producer key use = guardEmitterDirectory producer $ do
    saved <- newMVar Nothing
    let current = do
            let (pinned, _, _) = producer
            same <- if pinned then emitterSourcesMatch else pure True
            selected <- if same then emitterIdentityUsing inputs else pure (Error "validator source changed during validation")
            case selected of
                Error e -> pure (Error e)
                Ok actual | actual /= producer -> pure (Error "validator producer changed during validation")
                Ok _ -> do
                    namespace <- validatorKeyForUsing inputs producer
                    pure $ case namespace of
                        Ok actual | actual == key -> Ok ()
                        Error e -> Error e
                        _ -> Error "validator certificate changed during validation"
        acquire = guardEmitterDirectory producer $ modifyMVar saved $ \previous -> do
            present <- case previous of
                Just exe -> doesFileExist exe
                Nothing -> pure False
            result <- case previous of
                Just exe | present -> pure (Ok exe)
                _ -> do
                    fresh <- current
                    case fresh of
                        Error e -> pure (Error e)
                        Ok () -> validatorExecutableForUsing inputs producer
            let keep = case result of Ok exe -> Just exe; Error _ -> Nothing
            pure (keep, result)
    result <- use acquire
    case result of
        Error e -> pure (Error e)
        Ok answer -> do
            fresh <- current
            pure $ case fresh of Error e -> Error e; Ok () -> Ok answer

cachedVerdictsBytes :: String -> IO (Result FilePath String) -> [BS.ByteString] -> IO (Result [Maybe (Int, Int, Int)] String)
cachedVerdictsBytes namespace exe entries = do
    allKnown <- readIORef verdictCache
    let inMemory = Map.findWithDefault Map.empty namespace allKnown
        bytesByIndex = Map.fromList (zip [0 :: Int ..] entries)
        unknownBytes = Map.fromList [(bytes, ()) | bytes <- entries, Map.notMember bytes inMemory]
    onDisk <- fmap (Map.fromList . concat) (mapM (\bytes -> maybe [] (\v -> [(BS.copy bytes, v)]) <$> diskVerdictBytes namespace bytes) (Map.keys unknownBytes))
    _ <- atomicModifyIORef' verdictCache (\cache -> (Map.insertWith Map.union namespace onDisk cache, ()))
    let known = Map.union inMemory onDisk
        missing = [(index, bytes) | (index, bytes) <- zip [0 :: Int ..] entries, Map.notMember bytes known]
        hits = length entries - length missing
    _ <- atomicModifyIORef' cacheHitCount (\n -> (n + hits, ()))
    checked <- if null missing then pure (Ok Map.empty) else oneAtATimeBytes namespace exe (map snd missing) Map.empty
    case checked of
        Error e -> pure (Error e)
        Ok found -> do
            let fresh = Map.fromList [(index, verdict) | (position, (index, _)) <- zip [0 ..] missing, Just verdict <- [Map.lookup position found]]
                freshByBytes = Map.foldlWithKey' (\byBytes index verdict -> Map.insertWith (\_new existing -> existing) (BS.copy (bytesByIndex Map.! index)) verdict byBytes) Map.empty fresh
            _ <- atomicModifyIORef' verdictCache (\cache -> (Map.insertWith Map.union namespace freshByBytes cache, ()))
            mapM_ (\(bytes, verdict) -> storeVerdictBytes namespace bytes verdict) (Map.toList freshByBytes)
            pure (Ok [if Map.member bytes known then Map.lookup bytes known else Map.lookup index fresh | (index, bytes) <- zip [0 ..] entries])

-- The functions not known yet, checked one at a time in order, as far as
-- the first refused, each under a lock of its own: a process that asks for
-- a function another process is checking waits for that verdict instead of
-- checking it too (the groups of the tests start together, and share most
-- of the libraries' functions)
oneAtATimeBytes :: String -> IO (Result FilePath String) -> [BS.ByteString] -> Map.Map Int (Int, Int, Int) -> IO (Result (Map.Map Int (Int, Int, Int)) String)
oneAtATimeBytes _ _ [] found = pure (Ok found)
oneAtATimeBytes namespace exe (bytes : rest) found = do
    verdict <- storedOrCheckedBytes namespace exe bytes
    case verdict of
        Error e -> pure (Error e)
        Ok v@(status, _, _) ->
            let found' = Map.insert (Map.size found) v found
             in if status /= 0 then pure (Ok found') else oneAtATimeBytes namespace exe rest found'

storedOrCheckedBytes :: String -> IO (Result FilePath String) -> BS.ByteString -> IO (Result (Int, Int, Int) String)
storedOrCheckedBytes namespace exe bytes = do
    file <- verdictFileBytes namespace bytes
    -- Verdict files are published atomically via renameFile, so a cache hit needs no lock.
    fast <- diskVerdictAt file bytes
    case fast of
        Just v -> pure (Ok v)
        Nothing -> withVerdictLockAt file $ do
            stored <- diskVerdictAt file bytes
            case stored of
                Just v -> pure (Ok v)
                Nothing -> do
                    checked <- checkOneBytes exe bytes
                    case checked of
                        Error e -> pure (Error e)
                        Ok v -> storeVerdictAt file bytes v >> pure (Ok v)

withVerdictLock :: String -> String -> IO a -> IO a
withVerdictLock namespace text action = verdictFile namespace text >>= (`withVerdictLockAt` action)

withVerdictLockAt :: Maybe FilePath -> IO a -> IO a
withVerdictLockAt Nothing action = action
withVerdictLockAt (Just path) action = do
    createDirectoryIfMissing True (takeDirectory path)
    -- (the threads of one process take turns first: a process may not open one file for writing twice, and
    -- the second open fails instead of waiting)
    lock <- cacheLock ("verdict " ++ path)
    withMVar lock $ \_ ->
        bracket (openLockHandle (path ++ ".lock")) hClose (\handle -> hLock handle ExclusiveLock >> action)

-- Each text checked, as many at once as the machine has processors, the longest first
inParallel :: (String -> IO (Result a String)) -> [String] -> IO [Result a String]
inParallel check texts = do
    _ <- evaluate (foldr (seq . fullyEvaluated) () texts)
    inParallelBy length check texts

-- The same for any items, the largest by the given size first. GHC 9.6's runtime can lose the wakeup of a thread
-- blocked on a thunk that other threads force too (GHC #26324), so the items must have nothing left to evaluate.
inParallelBy :: (t -> Int) -> (t -> IO b) -> [t] -> IO [b]
inParallelBy size check items = do
    workers <- availableProcessors
    pending <- evaluate (forcedQueue (sortOn (Down . fst) [(size item, (index, item)) | (index, item) <- zip [0 :: Int ..] items]))
    queue <- newMVar (map snd pending)
    found <- newMVar Map.empty
    let next = modifyMVar queue $ \queued -> pure $ case queued of
            [] -> ([], Nothing)
            item : rest -> (rest, Just item)
        worker = do
            item <- next
            case item of
                Nothing -> pure ()
                Just (index, value) -> do
                    checked <- check value
                    modifyMVar_ found (pure . Map.insert index checked)
                    worker
    _ <- parallelBuilds (replicate (max 1 workers) worker)
    Map.elems <$> takeMVar found
  where
    forcedQueue queued = foldr (\(itemSize, (index, _)) rest -> itemSize `seq` index `seq` rest) () queued `seq` queued

fullyEvaluated :: String -> ()
fullyEvaluated = foldr seq ()

checkOneBytes :: IO (Result FilePath String) -> BS.ByteString -> IO (Result (Int, Int, Int) String)
checkOneBytes exe bytes = do
    checked <- runValidatorBytes exe [bytes]
    pure $ case checked of
        Error e -> Error e
        Ok answers -> maybe (Error "the compiled validator gave no verdict") Ok (Map.lookup 0 answers)

runValidatorBytes :: IO (Result FilePath String) -> [BS.ByteString] -> IO (Result (Map.Map Int (Int, Int, Int)) String)
runValidatorBytes validator entries = do
    exe <- validator
    case exe of
        Error e -> pure (Error e)
        Ok path -> do
            -- (the checker recurses over the facts it holds, deeper than a default
            -- stack of 8 MB for a large function, so the limit is raised first)
            let payload = BS.concat (BS.pack (show (length entries) ++ "\n") : entries)
            (code, out, err) <- runCommandWithInputBytes "/bin/sh" ["-c", raiseStack, path] payload
            pure $ case (code, map readInt (words (takeWhile (/= '\n') out))) of
                (ExitSuccess, [Just 0, _, _, _]) -> Ok (Map.fromList [(i, (0, -1, -1)) | i <- [0 .. length entries - 1]])
                (ExitSuccess, [Just status, Just block, Just step, Just index]) | index >= 0 && index < length entries ->
                    Ok (Map.fromList ([(i, (0, -1, -1)) | i <- [0 .. index - 1]] ++ [(index, (status, block, step))]))
                _ -> Error ("the compiled validator did not answer (exit " ++ show code ++ ", output: " ++ take 200 out ++ ", error: " ++ take 200 err ++ ")")
  where
    readInt text = case reads text of
        [(n, "")] -> Just n
        _ -> Nothing

-- Overlap full validator self-validation with the other post-E1 tool builds.
cachedBootstrapEmitter :: IO (Result FilePath String)
cachedBootstrapEmitter = cachedBootstrapEmitterUsing bootstrapInputs

cachedBootstrapEmitterUsing :: BootstrapInputs -> IO (Result FilePath String)
cachedBootstrapEmitterUsing inputs = do
    prepared <- prepareBootstrapUsing inputs
    case prepared of
        Error e -> pure (Error e)
        Ok () -> checkedBootstrap inputs

prepareCheckedBootstrap :: IO (Result FilePath String) -> IO (Result BootstrapInputs String)
prepareCheckedBootstrap frontend = do
    selected <- prepareBootstrapSelecting frontend
    case selected of
        Error e -> pure (Error e)
        Ok executable -> do
            let inputs = bootstrapInputsFor executable
            mapResult (const inputs) <$> checkedBootstrap inputs

checkedBootstrap :: BootstrapInputs -> IO (Result FilePath String)
checkedBootstrap inputs = do
    results <- parallelBuilds [cachedEmitterUsing inputs, validatorExecutableUsing inputs]
    pure $ case results of
        [Ok emitter, Ok _] -> Ok emitter
        [Error e, _] -> Error e
        [_, Error e] -> Error e
        _ -> Error "incomplete checked bootstrap"

cachedBootstrapSourceEmitter :: IO (Result FilePath String)
cachedBootstrapSourceEmitter = cachedBootstrapSourceEmitterUsing bootstrapInputs

cachedBootstrapSourceEmitterUsing :: BootstrapInputs -> IO (Result FilePath String)
cachedBootstrapSourceEmitterUsing inputs = do
    results <- parallelBuilds [cachedSourceEmitterUsing inputs, validatorExecutableUsing inputs]
    pure $ case results of
        [Ok emitter, Ok _] -> Ok emitter
        [Error e, _] -> Error e
        [_, Error e] -> Error e
        _ -> Error "incomplete checked source bootstrap"

-- The compiled validator in the cache. It is built from its source without
-- being validated (no validator is there yet: uncheckedValidator), and then
-- it validates what it is made of: the native storage library its lists and
-- Boxes are built with, the freestanding runtime, and its own source.
type CertificateSide = (ValidationNotes, [(String, String)])
type PreparedCertificate = (String, String, FilePath, FilePath, CertificateSide, CertificateSide, CertificateSide)
type ProofTexts = [(String, String)]
type CertificateData = (String, FilePath, ProofTexts, ProofTexts, ProofTexts)

{-# NOINLINE certificateCache #-}
certificateCache :: MVar (Map.Map (FilePath, String) CertificateData)
certificateCache = unsafePerformIO (newMVar Map.empty)

certificateKey :: String -> [String] -> [String] -> [String] -> String
certificateKey unchecked library own support = fingerprint [show
    (unchecked, map ("1\n" ++) library, map ("1\n" ++) own, map ("1\n" ++) support)]

-- The prepared self-check receipt: the three sides' wire proofs in a length-framed transport
-- (reading gigabytes of proofs back through `reads` dominated cold certificate preparation).
selfCheckVersion :: String
selfCheckVersion = "v3"

encodeSelfCheck :: ProofTexts -> ProofTexts -> ProofTexts -> String
encodeSelfCheck a b c = "checks-" ++ selfCheckVersion ++ "\n" ++ encodeList a ++ encodeList b ++ encodeList c
  where
    encodeList items =
        show (length items) ++ "\n"
            ++ concatMap (\(n, p) -> show (length n) ++ " " ++ show (length p) ++ "\n" ++ n ++ p ++ "\n") items

readSelfCheck :: String -> Maybe (ProofTexts, ProofTexts, ProofTexts)
readSelfCheck text = case break (== '\n') text of
    (header, '\n' : r0) | header == "checks-" ++ selfCheckVersion -> do
        (a, r1) <- decodeSide r0
        (b, r2) <- decodeSide r1
        (c, r3) <- decodeSide r2
        if null r3 then Just (a, b, c) else Nothing
    _ -> Nothing
  where
    decodeSide rest = case break (== '\n') rest of
        (cnt, '\n' : after) | [(n, "")] <- reads cnt :: [(Int, String)], n >= 0 -> decodeList n after
        _ -> Nothing
    decodeList 0 rest = Just ([], rest)
    decodeList k rest = case break (== '\n') rest of
        (hdr, '\n' : after) -> case words hdr of
            [ns, ps] | [(nl, "")] <- reads ns :: [(Int, String)], [(pl, "")] <- reads ps :: [(Int, String)], nl >= 0, pl >= 0 ->
                let (name, r1) = splitAt nl after
                    (payload, r2) = splitAt pl r1
                 in if length name == nl && length payload == pl
                        then case r2 of
                            '\n' : r3 -> fmap (\(more, rem') -> ((name, payload) : more, rem')) (decodeList (k - 1) r3)
                            _ -> Nothing
                        else Nothing
            _ -> Nothing
        _ -> Nothing

selfCheckFlags :: EmitterProducer -> [String]
selfCheckFlags (pinned, producer, _) = ["producer=" ++ show (pinned, producer)]

prepareCertificateFor :: BootstrapInputs -> (Bool, String, FilePath) -> IO (Result PreparedCertificate String)
prepareCertificateFor inputs producer@(_, _, directory) = guardEmitterDirectory producer $ do
    prepared <- prepareValidatorForUsing inputs producer
    case prepared of
        Error e -> pure (Error e)
        Ok (unchecked, own, input) -> do
            executable <- cachedUncheckedValidatorFromUsing inputs producer unchecked input
            case executable of
                Error e -> pure (Error e)
                Ok exe -> do
                    savedEmitter <- newMVar Nothing
                    let emitter = modifyMVar savedEmitter $ \saved -> case saved of
                            Just path -> pure (saved, Ok path)
                            Nothing -> do
                                built <- emitterForIdentityUsing inputs producer
                                pure (case built of Ok path -> Just path; Error _ -> Nothing, built)
                        buildSide physical raw = case prepareViewData physical raw of
                            Error e -> pure (Error e)
                            Ok (needsMono, mirBytes) -> mapResult (\texts -> ((needsMono, mirBytes), texts)) <$>
                                encodeViewWith producer emitter physical needsMono mirBytes
                        libraryRaw = mapResult snd (nativeStorageUsing inputs)
                        supportRaw = lowerRuntimeRawWith (bootstrapPackageLoader inputs) (bootstrapLibraries inputs)
                        describe fresh (key, _, libraryTexts, ownTexts, supportTexts) =
                            let notesFor physical raw expectedTexts pick = case fresh of
                                    Just triple ->
                                        let (needsMono, mirBytes) = pick triple
                                         in NativeNotes (nativeNoteFor producer emitter physical needsMono mirBytes)
                                    Nothing -> NativeNotes $ \name block step -> case raw of
                                        Error _ -> pure Nothing
                                        Ok program -> do
                                            rebuilt <- buildSide physical program
                                            case rebuilt of
                                                Ok ((needsMono, mirBytes), actualTexts) | actualTexts == expectedTexts ->
                                                    nativeNoteFor producer emitter physical needsMono mirBytes name block step
                                                _ -> pure Nothing
                             in (key, unchecked, directory, exe,
                                 (notesFor True libraryRaw libraryTexts (\(p, _, _) -> p), libraryTexts),
                                 (notesFor False (Ok own) ownTexts (\(_, p, _) -> p), ownTexts),
                                 (notesFor False supportRaw supportTexts (\(_, _, p) -> p), supportTexts))
                    modifyMVar certificateCache $ \made -> case Map.lookup (directory, unchecked) made of
                        Just ready@(_, previousExe, _, _, _) | previousExe == exe -> pure (made, Ok (describe Nothing ready))
                        _ -> do
                            views <- newIORef Nothing
                            stored <- cachedPreparedInput "validator-selfcheck" (selfCheckVersion : selfCheckFlags producer) validChecks $ do
                                let sides = [("the native storage library", True, libraryRaw),
                                             ("its own source", False, Ok own),
                                             ("the freestanding runtime support", False, supportRaw)]
                                built <- parallelBuilds
                                    [ named label <$> case raw of
                                        Error e -> pure (Error e)
                                        Ok program -> buildSide physical program
                                    | (label, physical, raw) <- sides
                                    ]
                                case built of
                                    [Ok (libraryView, a), Ok (ownView, b), Ok (supportView, c)] -> do
                                        atomicModifyIORef' views (const (Just (libraryView, ownView, supportView), ()))
                                        pure (Ok (encodeSelfCheck a b c))
                                    _ -> pure $ case [e | Error e <- built] of
                                        e : _ -> Error e
                                        [] -> Error "incomplete prepared self-check"
                            case stored of
                                Error e -> pure (made, Error e)
                                Ok text -> case readSelfCheck text of
                                    Nothing -> pure (made, Error "invalid prepared self-check transport")
                                    Just (libraryTexts, ownTexts, supportTexts) -> do
                                        fresh <- readIORef views
                                        let key = certificateKey unchecked (map snd libraryTexts) (map snd ownTexts) (map snd supportTexts)
                                            ready = (key, exe, libraryTexts, ownTexts, supportTexts)
                                        _ <- evaluate (length key)
                                        pure (Map.insert (directory, unchecked) ready made, Ok (describe fresh ready))
  where
    named label result = case result of
        Error e -> Error (label ++ ": " ++ e)
        Ok proof -> Ok proof
    validChecks text = case readSelfCheck text of
        Just (_, _, _ : _) -> True
        _ -> False

-- Warm seeds, cold tool inputs, emitter, checked validator, and parser in parallel across cores.
warmNativeTools :: IO (Result () String)
warmNativeTools = do
    prepped <- prepareColdToolInputs
    case prepped of
        Error e -> pure (Error e)
        Ok () -> do
            built <- parallelBuilds
                [ mapResult (const ()) <$> cachedEmitter
                , mapResult (const ()) <$> validatorExecutable
                , mapResult (const ()) <$> cachedParser
                ]
            pure $ case [e | Error e <- built] of
                e : _ -> Error e
                [] -> Ok ()

validatorKey :: IO (Result String String)
validatorKey = do
    selected <- emitterIdentity
    case selected of
        Error e -> pure (Error e)
        Ok producer -> validatorKeyFor producer

validatorKeyFor :: (Bool, String, FilePath) -> IO (Result String String)
validatorKeyFor = validatorKeyForUsing bootstrapInputs

validatorKeyForUsing :: BootstrapInputs -> (Bool, String, FilePath) -> IO (Result String String)
validatorKeyForUsing inputs producer = cachedEmitterContentKeyFor producer "validator-checked" ["-O2"]
    [("validator", []), ("validator-selfcheck", selfCheckFlags producer)] $
        fmap (mapResult (\(key, _, _, _, _, _, _) -> key)) (prepareCertificateFor inputs producer)

validatorExecutable :: IO (Result FilePath String)
validatorExecutable = validatorExecutableUsing bootstrapInputs

validatorExecutableUsing :: BootstrapInputs -> IO (Result FilePath String)
validatorExecutableUsing inputs = do
    selected <- emitterIdentityUsing inputs
    case selected of
        Error e -> pure (Error e)
        Ok producer -> validatorExecutableForUsing inputs producer

validatorExecutableFor :: (Bool, String, FilePath) -> IO (Result FilePath String)
validatorExecutableFor = validatorExecutableForUsing bootstrapInputs

validatorExecutableForUsing :: BootstrapInputs -> (Bool, String, FilePath) -> IO (Result FilePath String)
validatorExecutableForUsing inputs producer = guardEmitterDirectory producer $ do
    key <- validatorKeyForUsing inputs producer
    case key of
        Error e -> pure (Error e)
        Ok identity -> do
            existing <- cachedProgramIfPresent "validator" identity
            case existing of
                Error e -> pure (Error e)
                Ok (Just exe) -> pure (Ok exe)
                Ok Nothing -> buildCheckedValidatorFor inputs producer

buildCheckedValidatorFor :: BootstrapInputs -> (Bool, String, FilePath) -> IO (Result FilePath String)
buildCheckedValidatorFor inputs producer = guardEmitterDirectory producer $ do
    prepared <- prepareCertificateFor inputs producer
    case prepared of
        Error e -> pure (Error e)
        Ok (key, unchecked, directory, exe, library@(_, libraryTexts), own@(_, ownTexts), support@(_, supportTexts)) ->
            cachedProgram "validator" key "the validator written in Tersus, checked" $ \output -> do
                current <- cacheDirectory
                if current /= Ok directory || certificateKey unchecked (map snd libraryTexts) (map snd ownTexts) (map snd supportTexts) /= key
                    then pure (Error "validator certificate producer changed before validation")
                    else do
                        checked <- checkSides exe [("the native storage library", library),
                                                   ("its own source", own),
                                                   ("the freestanding runtime support", support)]
                        case checked of
                            Error e -> pure (Error ("the validator written in Tersus does not validate " ++ e))
                            Ok () -> do
                                still <- cacheDirectory
                                if still /= Ok directory then pure (Error "validator cache directory changed before publication")
                                    else copyFileCloexec exe output >> pure (Ok ())
  where
    checkSides _ [] = pure (Ok ())
    checkSides exe ((label, (notes, texts)) : sides) = do
        result <- validateTexts (uncachedVerdicts (pure (Ok exe))) notes texts
        case result of
            Error e -> pure (Error (label ++ ": " ++ e))
            Ok () -> checkSides exe sides

-- The verdicts are kept on disk too, so that each function is validated once
-- for a build of the validator however many processes ask: a file per
-- function under the validator's hash, named by a fingerprint of the
-- function's data and holding that data in full, so a verdict is used only
-- for the very data it was given (a fingerprint that collides is a miss).
verdictFile :: String -> String -> IO (Maybe FilePath)
verdictFile namespace text = do
    cache <- cacheDirectory
    pure $ case cache of
        Ok dir -> Just (dir </> ("verdicts-" ++ namespace) </> fingerprint [text])
        Error _ -> Nothing

verdictFileBytes :: String -> BS.ByteString -> IO (Maybe FilePath)
verdictFileBytes namespace bytes = do
    cache <- cacheDirectory
    pure $ case cache of
        Ok dir -> Just (dir </> ("verdicts-" ++ namespace) </> fingerprintBytes [bytes])
        Error _ -> Nothing

diskVerdictBytes :: String -> BS.ByteString -> IO (Maybe (Int, Int, Int))
diskVerdictBytes namespace bytes = verdictFileBytes namespace bytes >>= (`diskVerdictAt` bytes)

diskVerdictAt :: Maybe FilePath -> BS.ByteString -> IO (Maybe (Int, Int, Int))
diskVerdictAt Nothing _ = pure Nothing
diskVerdictAt (Just path) expected = do
    present <- doesFileExist path
    if not present
        then pure Nothing
        else do
            contents <- try (BS.readFile path) :: IO (Either IOException BS.ByteString)
            pure $ case contents of
                Right body -> case BS.break (== '\n') body of
                    (header, rest)
                        | Just ('\n', stored) <- BS.uncons rest
                        , stored == expected -> case map reads (words (BS.unpack header)) of
                            [[(status, "")], [(block, "")], [(step, "")]] -> Just (status, block, step)
                            _ -> Nothing
                    _ -> Nothing
                Left _ -> Nothing

storeVerdictBytes :: String -> BS.ByteString -> (Int, Int, Int) -> IO ()
storeVerdictBytes namespace bytes verdict = verdictFileBytes namespace bytes >>= (\f -> storeVerdictAt f bytes verdict)

storeVerdictAt :: Maybe FilePath -> BS.ByteString -> (Int, Int, Int) -> IO ()
storeVerdictAt Nothing _ _ = pure ()
storeVerdictAt (Just path) textBytes (status, block, step) = do
    let dir = takeDirectory path
    outcome <- try (do
        createDirectoryIfMissing True dir
        (temporary, handle) <- openTempFileCloexec dir "verdict.tmp"
        BS.hPutStr handle (BS.pack (unwords (map show [status, block, step]) ++ "\n"))
        BS.hPutStr handle textBytes
        hClose handle
        renameFile temporary path) :: IO (Either IOException ())
    pure (either (const ()) id outcome)
