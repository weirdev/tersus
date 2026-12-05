{-# OPTIONS_GHC -fno-cse -fno-full-laziness #-}
module MirPass
    ( programData
    , programDataBytes
    , runPassWith
    , runPassWithWorker
    , movesRequest
    , checkSpawnsRequest
    , lowerListsRequest
    , runMovesPassWith
    , runLowerListsPassWith
    , validationMonoRequest
    , validationEncodeRequest
    , validationEncodeRequestBytes
    , validationMonoEncodeRequest
    , validationMonoEncodeRequestBytes
    , validationNoteRequest
    , validationNoteRequestBytes
    , validationMonoNoteRequest
    , validationMonoNoteRequestBytes
    , runValidationEncodePassWith
    , runValidationEncodePassBytesWith
    , runValidationEncodePassBytesBSWith
    , runValidationNotePassWith
    , runValidationNotePassBSWith
    , parseValidationEncodeResponse
    , parseValidationEncodeResponseBytes
    , parseValidationNoteResponse
    , runMonoOwnershipPassWith
    , runPruneExpandPassWith
    , runFusedEmitPassWith
    , runPrunedFusedEmitPassWith
    , runToolBytes
    , runToolBytesBS
    , runToolString
    , runToolWithWorker
    , closeAllWorkers
    ) where

import Control.Concurrent.MVar (MVar, modifyMVar, modifyMVar_, newMVar, readMVar)
import Control.Exception (IOException, SomeAsyncException, SomeException, bracketOnError, fromException, mask, mask_, onException, throwIO, try)
import Data.Char (isSpace)
import Data.IORef (IORef, newIORef, readIORef, writeIORef)
import Data.List (isPrefixOf)
import qualified Data.ByteString as B
import qualified Data.ByteString.Char8 as Bytes
import qualified Data.ByteString.Lazy.Char8 as BL
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import System.Exit (ExitCode (..))
import System.IO (Handle, IOMode (ReadMode), hClose, hFlush, hSetBinaryMode, withBinaryFile)
import System.IO.Unsafe (unsafePerformIO)
import System.Mem (performMajorGC)
import System.Posix.Files (FileStatus, deviceID, fileID, fileSize, getFileStatus, modificationTime, statusChangeTime)
import System.Posix.IO (FdOption (CloseOnExec), closeFd, createPipe, fdToHandle, setFdOption)
import System.Posix.Types (DeviceID, EpochTime, FileID, FileOffset)
import System.Process (CreateProcess (..), ProcessHandle, StdStream (..), proc)
import System.Timeout (timeout)

import qualified DataCodec
import Mir (Lowered (..), Program (..))
import MirCopiesNameProfile (nameProfilePrefix, nameProfilePrefixBytes)
import MirData (readCheckedLoweredBytes, readProgramBytes, writeCheckedLowered)
import Types (OwnershipFacts (..), tupleGeneric)
import MirOwnershipData (restoreOwnership)
import Native
    ( runCommandWithInputFull
    , runWithInputFull
    , runWithInputFullBytes
    , runWithInputBytesFullBytes
    , spawnShared
    , stopOwnedProcess
    , withPipeReader
    )
import Utils

data Worker = Worker
    { wIn :: !Handle
    , wOut :: !Handle
    , wErr :: !Handle
    , wOutBuf :: !(IORef B.ByteString)
    , wErrBuf :: !(IORef B.ByteString)
    , wProc :: !ProcessHandle
    , wCached :: !(IORef (Set.Set String))
    }

type ExeKey = (FilePath, DeviceID, FileID, EpochTime, EpochTime, FileOffset)

isNativeBinary :: FilePath -> IO Bool
isNativeBinary exe = do
    hdr <- try (withBinaryFile exe ReadMode (`B.hGet` 4)) :: IO (Either IOException B.ByteString)
    pure $ case hdr of
        Right bs -> bs == Bytes.pack "\x7f\&ELF"
        Left _ -> False

executableKey :: FilePath -> IO (Maybe ExeKey)
executableKey exe = do
    status <- try (getFileStatus exe) :: IO (Either IOException FileStatus)
    case status of
        Right st | fileSize st >= 4096 -> do
            native <- isNativeBinary exe
            pure $ if native
                then Just (exe, deviceID st, fileID st, modificationTime st, statusChangeTime st, fileSize st)
                else Nothing
        _ -> pure Nothing

{-# NOINLINE workerSupportCache #-}
workerSupportCache :: MVar (Map.Map ExeKey Bool)
workerSupportCache = unsafePerformIO (newMVar Map.empty)

{-# NOINLINE workerPool #-}
workerPool :: MVar (Map.Map ExeKey [Worker])
workerPool = unsafePerformIO (newMVar Map.empty)

supportsWorker :: FilePath -> ExeKey -> IO Bool
supportsWorker exe key = do
    known <- Map.lookup key <$> readMVar workerSupportCache
    case known of
        Just ok -> pure ok
        Nothing -> do
            (code, out, _) <- runCommandWithInputFull exe ["worker"] ""
            let ok = code == ExitSuccess && out == "tersus-worker 1\n"
            modifyMVar_ workerSupportCache (pure . Map.insert key ok)
            pure ok

newCloexecPipe :: IO (Handle, Handle)
newCloexecPipe = mask_ $ do
    (rFd, wFd) <- createPipe
    setFdOption rFd CloseOnExec True `onException` (closeFd rFd >> closeFd wFd)
    setFdOption wFd CloseOnExec True `onException` (closeFd rFd >> closeFd wFd)
    rH <- fdToHandle rFd `onException` (closeFd rFd >> closeFd wFd)
    wH <- fdToHandle wFd `onException` (hClose rH >> closeFd wFd)
    hSetBinaryMode rH True
    hSetBinaryMode wH True
    pure (rH, wH)

closeQuietly :: Handle -> IO ()
closeQuietly h = do
    _ <- try (hClose h) :: IO (Either IOException ())
    pure ()

closeWorker :: Worker -> IO ()
closeWorker worker = mask_ $ do
    closeQuietly (wIn worker)
    closeQuietly (wOut worker)
    closeQuietly (wErr worker)
    _ <- try (stopOwnedProcess False (wProc worker)) :: IO (Either SomeException ())
    pure ()

closeAllWorkers :: IO ()
closeAllWorkers = mask_ $ do
    idle <- modifyMVar workerPool $ \pool -> pure (Map.empty, concat (Map.elems pool))
    mapM_ closeWorker idle

readLineIntoBuf :: Handle -> IORef B.ByteString -> IO (Maybe B.ByteString)
readLineIntoBuf handle bufRef = do
    initial <- readIORef bufRef
    go [] initial
  where
    go acc chunk = case B.elemIndex 10 chunk of
        Just idx -> do
            writeIORef bufRef (B.drop (idx + 1) chunk)
            pure (Just (B.concat (reverse (B.take idx chunk : acc))))
        Nothing -> do
            let acc' = if B.null chunk then acc else chunk : acc
            next <- B.hGetSome handle 4096
            if B.null next
                then pure Nothing
                else go acc' next

readUntilMarker :: Handle -> IORef B.ByteString -> IO (Maybe (B.ByteString, B.ByteString))
readUntilMarker handle bufRef = do
    initial <- readIORef bufRef
    readPayload [] initial
  where
    readPayload acc chunk = case B.elemIndex 30 chunk of
        Just idx ->
            let payload = B.concat (reverse (B.take idx chunk : acc))
                after = B.drop (idx + 1) chunk
             in readCode payload [] after
        Nothing -> do
            let acc' = if B.null chunk then acc else chunk : acc
            next <- B.hGetSome handle 65536
            if B.null next
                then pure Nothing
                else readPayload acc' next
    readCode payload acc chunk = case B.elemIndex 10 chunk of
        Just idx -> do
            writeIORef bufRef (B.drop (idx + 1) chunk)
            let codeBytes = B.concat (reverse (B.take idx chunk : acc))
            pure (Just (payload, codeBytes))
        Nothing -> do
            let acc' = if B.null chunk then acc else chunk : acc
            next <- B.hGetSome handle 4096
            if B.null next
                then pure Nothing
                else readCode payload acc' next

startWorker :: FilePath -> IO (Maybe Worker)
startWorker exe = do
    outcome <- try $
        bracketOnError newCloexecPipe (\(r, w) -> closeQuietly r >> closeQuietly w) $ \(hInR, hInW) ->
            bracketOnError newCloexecPipe (\(r, w) -> closeQuietly r >> closeQuietly w) $ \(hOutR, hOutW) ->
                bracketOnError newCloexecPipe (\(r, w) -> closeQuietly r >> closeQuietly w) $ \(hErrR, hErrW) -> do
                    (_, _, _, procHandle) <-
                        spawnShared
                            (proc exe ["worker"])
                                { std_in = UseHandle hInR
                                , std_out = UseHandle hOutW
                                , std_err = UseHandle hErrW
                                }
                    closeQuietly hInR
                    closeQuietly hOutW
                    closeQuietly hErrW
                    outBuf <- newIORef B.empty
                    errBuf <- newIORef B.empty
                    cached <- newIORef Set.empty
                    let worker = Worker hInW hOutR hErrR outBuf errBuf procHandle cached
                    greeting <- timeout 5000000 (readLineIntoBuf hOutR outBuf) `onException` closeWorker worker
                    if greeting == Just (Just (Bytes.pack "tersus-worker 1"))
                        then pure (Just worker)
                        else closeWorker worker >> pure Nothing
    case outcome :: Either SomeException (Maybe Worker) of
        Right res -> pure res
        Left e -> case fromException e :: Maybe SomeAsyncException of
            Just _ -> throwIO e
            Nothing -> pure Nothing

checkoutWorker :: FilePath -> ExeKey -> IO (Maybe Worker)
checkoutWorker exe key = do
    idle <- modifyMVar workerPool $ \pool -> case Map.lookup key pool of
        Just (w : ws) -> pure (Map.insert key ws pool, Just w)
        _ -> pure (pool, Nothing)
    case idle of
        Just w -> pure (Just w)
        Nothing -> startWorker exe

returnWorker :: ExeKey -> Worker -> IO ()
returnWorker key worker =
    modifyMVar_ workerPool $ \pool ->
        pure (Map.insertWith (++) key [worker] pool)

isFrameSafe :: B.ByteString -> Bool
isFrameSafe bs =
    (B.null bs || B.last bs == 10)
        && B.all (\b -> b == 10 || (b >= 32 && b <= 126)) bs

exchangeWorker :: Worker -> B.ByteString -> IO (Maybe (B.ByteString, B.ByteString, Int))
exchangeWorker worker body = do
    let header = Bytes.pack ("mir-records " ++ show (B.count 10 body) ++ "\n")
    outcome <- try $
        withPipeReader "reading worker stdout" (wOut worker) (readUntilMarker (wOut worker) (wOutBuf worker)) $ \waitOut ->
            withPipeReader "reading worker stderr" (wErr worker) (readUntilMarker (wErr worker) (wErrBuf worker)) $ \waitErr -> do
                B.hPut (wIn worker) header
                B.hPut (wIn worker) body
                hFlush (wIn worker)
                outRes <- waitOut
                errRes <- waitErr
                pure (outRes, errRes)
    case outcome :: Either SomeException (Maybe (B.ByteString, B.ByteString), Maybe (B.ByteString, B.ByteString)) of
        Right (Just (outBytes, codeBytes), Just (errBytes, _)) -> case Bytes.readInt codeBytes of
            Just (code, rest) | B.null rest -> pure (Just (outBytes, errBytes, code))
            _ -> pure Nothing
        _ -> pure Nothing

formatWorkerReply :: B.ByteString -> B.ByteString -> Int -> (ExitCode, B.ByteString, String)
formatWorkerReply outBytes errBytes code =
    let fullOut = if code == 0 then outBytes else outBytes <> Bytes.pack (show code ++ "\n")
     in (ExitSuccess, fullOut, Bytes.unpack errBytes)

-- Recycle persistent workers after large requests/replies so the freestanding pool allocator
-- never retains multi-gigabyte peaks from full-compiler links across subsequent small tests.
workerRetainLimitBytes :: Int
workerRetainLimitBytes = 4194304

runToolBytes :: FilePath -> String -> IO (ExitCode, Bytes.ByteString, String)
runToolBytes exe input = runToolBytesBS exe (BL.toStrict (BL.pack input))

runToolBytesBS :: FilePath -> B.ByteString -> IO (ExitCode, Bytes.ByteString, String)
runToolBytesBS exe body = do
    if not (isFrameSafe body) || B.length body > workerRetainLimitBytes
        then do
            if B.length body > workerRetainLimitBytes then performMajorGC else pure ()
            runWithInputBytesFullBytes exe body
        else do
            mKey <- executableKey exe
            case mKey of
                Nothing -> runWithInputBytesFullBytes exe body
                Just key -> do
                    supported <- supportsWorker exe key
                    if not supported
                        then runWithInputBytesFullBytes exe body
                        else do
                            res <- mask $ \restore -> do
                                mw <- restore (checkoutWorker exe key)
                                case mw of
                                    Nothing -> pure Nothing
                                    Just worker -> do
                                        reply <- restore (exchangeWorker worker body) `onException` closeWorker worker
                                        case reply of
                                            Just (outBytes, errBytes, code) -> do
                                                if B.length outBytes > workerRetainLimitBytes
                                                    then closeWorker worker
                                                    else returnWorker key worker
                                                pure (Just (formatWorkerReply outBytes errBytes code))
                                            Nothing -> do
                                                closeWorker worker
                                                pure Nothing
                            case res of
                                Just done -> pure done
                                Nothing -> runWithInputBytesFullBytes exe body

runToolString :: FilePath -> String -> IO (ExitCode, String, String)
runToolString exe input = do
    let body = Bytes.pack input
    if not (isFrameSafe body) || B.length body > workerRetainLimitBytes
        then runWithInputFull exe input
        else do
            mKey <- executableKey exe
            case mKey of
                Nothing -> runWithInputFull exe input
                Just key -> do
                    supported <- supportsWorker exe key
                    if not supported
                        then runWithInputFull exe input
                        else do
                            (code, outBytes, errs) <- runToolBytes exe input
                            pure (code, Bytes.unpack outBytes, errs)

runToolWithWorker :: FilePath -> (Set.Set String -> IO (B.ByteString, Set.Set String)) -> String -> IO (ExitCode, Bytes.ByteString, String)
runToolWithWorker exe buildBody fallbackInput = do
    mKey <- executableKey exe
    case mKey of
        Nothing -> runWithInputFullBytes exe fallbackInput
        Just key -> do
            supported <- supportsWorker exe key
            if not supported
                then runWithInputFullBytes exe fallbackInput
                else do
                    res <- mask $ \restore -> do
                        mw <- restore (checkoutWorker exe key)
                        case mw of
                            Nothing -> pure Nothing
                            Just worker -> do
                                cached <- readIORef (wCached worker)
                                (body, newPuts) <- restore (buildBody cached) `onException` returnWorker key worker
                                if not (isFrameSafe body)
                                    then do
                                        returnWorker key worker
                                        pure Nothing
                                    else do
                                        reply <- restore (exchangeWorker worker body) `onException` closeWorker worker
                                        case reply of
                                            Just (outBytes, errBytes, code) -> do
                                                if B.length body > workerRetainLimitBytes || B.length outBytes > workerRetainLimitBytes
                                                    then closeWorker worker
                                                    else do
                                                        if code == 0 && B.null errBytes && not (Set.null newPuts)
                                                            then writeIORef (wCached worker) (Set.union cached newPuts)
                                                            else pure ()
                                                        returnWorker key worker
                                                pure (Just (formatWorkerReply outBytes errBytes code))
                                            Nothing -> do
                                                closeWorker worker
                                                pure Nothing
                    case res of
                        Just done -> pure done
                        Nothing -> runWithInputFullBytes exe fallbackInput

-- The program as the native passes are given it, with its checked providers and facts (MirData.writeCheckedLowered)
programData :: Program -> Result String String
programData program = writeCheckedLowered (Lowered program Set.empty Set.empty Set.empty Set.empty Set.empty Set.empty [])

programDataBytes :: Program -> Result B.ByteString String
programDataBytes program = case programData program of
    Error e -> Error e
    Ok text -> let bs = BL.toStrict (BL.pack text) in bs `seq` Ok bs

lineCountBytes :: B.ByteString -> Int
lineCountBytes bs
    | B.null bs = 0
    | otherwise = Bytes.count '\n' bs + if Bytes.last bs == '\n' then 0 else 1

movesRequest :: String -> String
movesRequest input =
    "pass moves\nprogram " ++ show (length (lines input)) ++ "\n" ++ input ++ nameProfilePrefix [input]

checkSpawnsRequest :: Set.Set String -> String -> String
checkSpawnsRequest library input =
    "pass check-spawns\n"
        ++ unwords (["program", show (length (lines input))] ++ map DataCodec.quote (Set.toList library))
        ++ "\n" ++ input ++ nameProfilePrefix [input]

lowerListsRequest :: String -> String
lowerListsRequest input = "pass lower-lists\n" ++ input

runMovesPassWith :: IO (Result FilePath String) -> String -> IO (Result Program String)
runMovesPassWith tool = runPassWith tool "the move checker written in Tersus"

runLowerListsPassWith :: IO (Result FilePath String) -> String -> IO (Result Program String)
runLowerListsPassWith tool = runPassWith tool "the list lowering pass written in Tersus"

validationMonoRequest :: String -> String
validationMonoRequest input = "pass validation-mono\nprogram " ++ show (length (lines input)) ++ "\n" ++ input ++ nameProfilePrefix [input]

physicalSuffix :: Bool -> String
physicalSuffix True = " physical"
physicalSuffix False = ""

validationEncodeRequest :: Bool -> String -> String
validationEncodeRequest physical input =
    "pass validation-encode" ++ physicalSuffix physical ++ "\nprogram " ++ show (length (lines input)) ++ "\n" ++ input

validationEncodeRequestBytes :: Bool -> B.ByteString -> B.ByteString
validationEncodeRequestBytes physical input =
    B.concat [Bytes.pack ("pass validation-encode" ++ physicalSuffix physical ++ "\nprogram " ++ show (lineCountBytes input) ++ "\n"), input]

validationMonoEncodeRequest :: Bool -> String -> String
validationMonoEncodeRequest physical input =
    "pass validation-mono-encode" ++ physicalSuffix physical ++ "\nprogram " ++ show (length (lines input)) ++ "\n" ++ input ++ nameProfilePrefix [input]

validationMonoEncodeRequestBytes :: Bool -> B.ByteString -> B.ByteString
validationMonoEncodeRequestBytes physical input =
    B.concat [Bytes.pack ("pass validation-mono-encode" ++ physicalSuffix physical ++ "\nprogram " ++ show (lineCountBytes input) ++ "\n"), input, nameProfilePrefixBytes [input]]

validationNoteRequest :: Bool -> String -> Int -> Int -> String -> String
validationNoteRequest physical targetName blockId stepIndex input =
    "pass validation-note" ++ physicalSuffix physical ++ " " ++ DataCodec.quote targetName ++ " " ++ show blockId ++ " " ++ show stepIndex
        ++ "\nprogram " ++ show (length (lines input)) ++ "\n" ++ input

validationNoteRequestBytes :: Bool -> String -> Int -> Int -> B.ByteString -> B.ByteString
validationNoteRequestBytes physical targetName blockId stepIndex input =
    B.concat
        [ Bytes.pack ("pass validation-note" ++ physicalSuffix physical ++ " " ++ DataCodec.quote targetName ++ " " ++ show blockId ++ " " ++ show stepIndex ++ "\nprogram " ++ show (lineCountBytes input) ++ "\n")
        , input
        ]

validationMonoNoteRequest :: Bool -> String -> Int -> Int -> String -> String
validationMonoNoteRequest physical targetName blockId stepIndex input =
    let quotedName = DataCodec.quote targetName
     in "pass validation-mono-note" ++ physicalSuffix physical ++ " " ++ quotedName ++ " " ++ show blockId ++ " " ++ show stepIndex
            ++ "\nprogram " ++ show (length (lines input)) ++ "\n" ++ input ++ nameProfilePrefix [quotedName, input]

validationMonoNoteRequestBytes :: Bool -> String -> Int -> Int -> B.ByteString -> B.ByteString
validationMonoNoteRequestBytes physical targetName blockId stepIndex input =
    let quotedName = DataCodec.quote targetName
        quotedBytes = Bytes.pack quotedName
     in B.concat
            [ Bytes.pack ("pass validation-mono-note" ++ physicalSuffix physical ++ " " ++ quotedName ++ " " ++ show blockId ++ " " ++ show stepIndex ++ "\nprogram " ++ show (lineCountBytes input) ++ "\n")
            , input
            , nameProfilePrefixBytes [quotedBytes, input]
            ]

runValidationEncodePassBytesWith :: IO (Result FilePath String) -> String -> IO (Result (Either String [(String, B.ByteString)]) String)
runValidationEncodePassBytesWith tool input = runValidationEncodePassBytesBSWith tool (BL.toStrict (BL.pack input))

runValidationEncodePassBytesBSWith :: IO (Result FilePath String) -> B.ByteString -> IO (Result (Either String [(String, B.ByteString)]) String)
runValidationEncodePassBytesBSWith tool input = do
    made <- tool
    case made of
        Error e -> pure (Error e)
        Ok executable -> do
            (code, out, errors) <- runToolBytesBS executable input
            pure $ case code of
                ExitFailure n -> Error ("the validation encoder exited with " ++ show n ++ ": " ++ trimEnd (decodeUtf8 errors))
                ExitSuccess
                    | refusedLine out -> Error (trimEnd (decodeUtf8 errors))
                    | not (null (trim errors)) -> Error ("the validation encoder reported: " ++ trimEnd (decodeUtf8 errors))
                    | otherwise -> parseValidationEncodeResponseBytes out

runValidationEncodePassWith :: IO (Result FilePath String) -> String -> IO (Result (Either String [(String, String)]) String)
runValidationEncodePassWith tool input =
    mapResult (fmap (map (\(name, payload) -> (name, Bytes.unpack payload)))) <$> runValidationEncodePassBytesWith tool input

runValidationNotePassWith :: IO (Result FilePath String) -> String -> IO (Result (Maybe String) String)
runValidationNotePassWith tool input = runValidationNotePassBSWith tool (BL.toStrict (BL.pack input))

runValidationNotePassBSWith :: IO (Result FilePath String) -> B.ByteString -> IO (Result (Maybe String) String)
runValidationNotePassBSWith tool input = do
    made <- tool
    case made of
        Error e -> pure (Error e)
        Ok executable -> do
            (code, outBytes, errors) <- runToolBytesBS executable input
            let out = Bytes.unpack outBytes
            pure $ case code of
                ExitFailure n -> Error ("the validation note pass exited with " ++ show n ++ ": " ++ trimEnd (decodeUtf8 errors))
                ExitSuccess
                    | trim out == "1" -> Error (trimEnd (decodeUtf8 errors))
                    | not (null (trim errors)) -> Error ("the validation note pass reported: " ++ trimEnd (decodeUtf8 errors))
                    | otherwise -> parseValidationNoteResponse out

parseValidationEncodeResponse :: String -> Result (Either String [(String, String)]) String
parseValidationEncodeResponse out =
    mapResult (fmap (map (\(name, payload) -> (name, Bytes.unpack payload)))) (parseValidationEncodeResponseBytes (Bytes.pack out))

parseValidationEncodeResponseBytes :: B.ByteString -> Result (Either String [(String, B.ByteString)]) String
parseValidationEncodeResponseBytes out = case Bytes.break (== '\n') out of
    (line, rest)
        | rest == Bytes.singleton '\n' && Bytes.isPrefixOf (Bytes.pack "ERR ") line ->
            stage "the validation encoder wrote an unreadable error: "
                (DataCodec.tokenize (Bytes.unpack line) `bindResult` DataCodec.parseLine (DataCodec.expect "ERR" *> DataCodec.name))
                `bindResult` (Ok . Left)
        | Just ('\n', afterFirst) <- Bytes.uncons rest -> case parseOkHeader (Bytes.unpack line) of
            Error e -> Error ("the validation encoder wrote an unreadable response: " ++ e)
            Ok count -> mapResult Right (parseEncodedEntriesBytes count afterFirst)
    _ -> Error "the validation encoder wrote an unreadable response"

parseOkHeader :: String -> Result Int String
parseOkHeader line =
    DataCodec.tokenize line
        `bindResult` DataCodec.parseLine (DataCodec.expect "OK" *> DataCodec.int)
        `bindResult` \count -> if count >= 0 then Ok count else Error "negative entry count"

parseEncodedEntriesBytes :: Int -> B.ByteString -> Result [(String, B.ByteString)] String
parseEncodedEntriesBytes total = go total []
  where
    go 0 acc bs
        | B.null bs = Ok (reverse acc)
        | otherwise = Error "the validation encoder wrote trailing output"
    go remaining acc bs = case Bytes.break (== '\n') bs of
        (header, rest)
            | Just ('\n', afterHeader) <- Bytes.uncons rest ->
                stage "the validation encoder wrote an unreadable entry header: "
                    (DataCodec.tokenize (Bytes.unpack header) `bindResult` DataCodec.parseLine ((,) <$> (DataCodec.expect "ENTRY" *> DataCodec.name) <*> DataCodec.int))
                    `bindResult` \(entryName, byteLen) ->
                        if byteLen < 0
                            then Error "the validation encoder wrote a negative entry length"
                            else if B.length afterHeader <= byteLen
                                then Error "the validation encoder wrote a truncated entry"
                                else case B.splitAt byteLen afterHeader of
                                    (payload, afterPayload) -> case Bytes.uncons afterPayload of
                                        Just ('\n', more) ->
                                            let remaining' = remaining - 1
                                             in remaining' `seq` go remaining' ((entryName, payload) : acc) more
                                        _ -> Error "the validation encoder wrote a truncated entry"
        _ -> Error "the validation encoder wrote a truncated entry header"

parseValidationNoteResponse :: String -> Result (Maybe String) String
parseValidationNoteResponse "NONE\n" = Ok Nothing
parseValidationNoteResponse out = case break (== '\n') out of
    (line, "\n") | "NOTE " `isPrefixOf` line ->
        stage "the validation note pass wrote an unreadable note: "
            (DataCodec.tokenize line `bindResult` DataCodec.parseLine (DataCodec.expect "NOTE" *> DataCodec.name))
            `bindResult` (Ok . Just)
    _ -> Error "the validation note pass wrote an unreadable response"

runPassWith :: IO (Result FilePath String) -> String -> String -> IO (Result Program String)
runPassWith tool label input = do
    made <- tool
    case made of
        Error e -> pure (Error e)
        Ok executable -> do
            (code, out, errors) <- runToolBytes executable input
            pure (decodePassResult label code out errors)

runPassWithWorker :: IO (Result FilePath String) -> String -> (Set.Set String -> IO (B.ByteString, Set.Set String)) -> String -> IO (Result Program String)
runPassWithWorker tool label buildBody fallbackInput = do
    made <- tool
    case made of
        Error e -> pure (Error e)
        Ok executable -> do
            (code, out, errors) <- runToolWithWorker executable buildBody fallbackInput
            pure (decodePassResult label code out errors)

decodePassResult :: String -> ExitCode -> Bytes.ByteString -> String -> Result Program String
decodePassResult label code out errors = case code of
    ExitFailure n -> Error (label ++ " exited with " ++ show n ++ ": " ++ trimEnd (decodeUtf8 errors))
    ExitSuccess
        | refusedLine out -> Error (trimEnd (decodeUtf8 errors))
        | not (null (trim errors)) -> Error (label ++ " reported: " ++ trimEnd (decodeUtf8 errors))
        | otherwise -> stage (label ++ " wrote unreadable MIR3: ") (mapResult lowProgram (readCheckedLoweredBytes (Bytes.lines out)))

refusedLine :: Bytes.ByteString -> Bool
refusedLine bytes = case Bytes.uncons (Bytes.dropWhile isSpace bytes) of
    Just ('1', rest) -> Bytes.all isSpace rest
    _ -> False

refusedReceipt :: [Bytes.ByteString] -> Bool
refusedReceipt bytes = case dropWhile (Bytes.all isSpace) bytes of
    code : rest -> refusedLine code && all (Bytes.all isSpace) rest
    [] -> False

runMonoOwnershipPassWith :: IO (Result FilePath String) -> String -> IO (Result Program String)
runMonoOwnershipPassWith tool input = do
    made <- tool
    case made of
        Error e -> pure (Error e)
        Ok executable -> do
            (code, out, errors) <- runToolBytes executable input
            let rows = Bytes.lines out
            pure $ case monoReceipt rows of
                Nothing -> case code of
                    ExitFailure n -> Error ("the monomorphization tool exited with " ++ show n ++ ": " ++ trimEnd (decodeUtf8 errors))
                    ExitSuccess
                        | refusedLine out -> Error (trimEnd (decodeUtf8 errors))
                        | not (null (trim errors)) -> Error ("the monomorphization tool reported: " ++ trimEnd (decodeUtf8 errors))
                        | otherwise -> stage "the monomorphization tool wrote unreadable MIR3: " (mapResult lowProgram (readCheckedLoweredBytes rows)) `bindResult` \_ -> Error "the ownership tool did not write MIR version 2"
                Just (mono, owned) -> case mapResult lowProgram (readCheckedLoweredBytes mono) of
                    Error e -> case code of
                        ExitFailure n -> Error ("the monomorphization tool exited with " ++ show n ++ ": " ++ trimEnd (decodeUtf8 errors))
                        ExitSuccess
                            | not (null (trim errors)) -> Error ("the monomorphization tool reported: " ++ trimEnd (decodeUtf8 errors))
                            | otherwise -> Error ("the monomorphization tool wrote unreadable MIR3: " ++ e)
                    Ok original -> case code of
                        ExitFailure n -> Error ("the ownership tool exited with " ++ show n ++ ": " ++ trimEnd errors)
                        ExitSuccess
                            | refusedReceipt owned -> Error ("the ownership tool refused ownership: " ++ trimEnd errors)
                            | not (null (trim errors)) -> Error ("the ownership tool reported: " ++ trimEnd errors)
                            | take 1 owned /= [Bytes.pack "tersus-mir 2"] -> Error "the ownership tool did not write MIR version 2"
                            | otherwise -> stage "the ownership tool wrote unreadable MIR: " (readProgramBytes owned) `bindResult` \output ->
                                agreeing original output `bindResult` \_ -> restoreOwnership original output

runPruneExpandPassWith :: IO (Result FilePath String) -> String -> IO (Result Program String)
runPruneExpandPassWith tool input = do
    made <- tool
    case made of
        Error e -> pure (Error e)
        Ok executable -> do
            (code, out, errors) <- runToolBytes executable input
            let rows = Bytes.lines out
            pure $ case monoReceipt rows of
                Nothing -> case code of
                    ExitFailure n -> Error ("the linker written in Tersus exited with " ++ show n ++ ": " ++ trimEnd (decodeUtf8 errors))
                    ExitSuccess
                        | refusedLine out -> Error (trimEnd (decodeUtf8 errors))
                        | not (null (trim errors)) -> Error ("the linker written in Tersus reported: " ++ trimEnd (decodeUtf8 errors))
                        | otherwise -> stage "the linker written in Tersus wrote unreadable MIR3: " (mapResult lowProgram (readCheckedLoweredBytes rows)) `bindResult` \_ -> Error "the ownership tool did not write MIR version 2"
                Just (pruned, expanded) -> case mapResult lowProgram (readCheckedLoweredBytes pruned) of
                    Error e -> case code of
                        ExitFailure n -> Error ("the linker written in Tersus exited with " ++ show n ++ ": " ++ trimEnd (decodeUtf8 errors))
                        ExitSuccess
                            | not (null (trim errors)) -> Error ("the linker written in Tersus reported: " ++ trimEnd (decodeUtf8 errors))
                            | otherwise -> Error ("the linker written in Tersus wrote unreadable MIR3: " ++ e)
                    Ok original -> case code of
                        ExitFailure n -> Error ("the ownership tool exited with " ++ show n ++ ": " ++ trimEnd errors)
                        ExitSuccess
                            | refusedReceipt expanded -> Error ("the ownership tool refused expand: " ++ trimEnd errors)
                            | not (null (trim errors)) -> Error ("the ownership tool reported: " ++ trimEnd errors)
                            | take 1 expanded /= [Bytes.pack "tersus-mir 2"] -> Error "the ownership tool did not write MIR version 2"
                            | otherwise -> stage "the ownership tool wrote unreadable MIR: " (readProgramBytes expanded) `bindResult` restoreOwnership original

runFusedEmitPassWith :: IO (Result FilePath String) -> String -> IO (Result String String)
runFusedEmitPassWith = runFusedEmitWith False

runPrunedFusedEmitPassWith :: IO (Result FilePath String) -> String -> IO (Result String String)
runPrunedFusedEmitPassWith = runFusedEmitWith True

runFusedEmitWith :: Bool -> IO (Result FilePath String) -> String -> IO (Result String String)
runFusedEmitWith legacyDiagnostics tool input = do
    made <- tool
    case made of
        Error e -> pure (Error e)
        Ok executable -> do
            (code, out, errors) <- runToolString executable input
            pure $ case code of
                ExitFailure n -> Error ("Native code failed: the emitter exited with " ++ show n ++ ": " ++ trimEnd (decodeUtf8 errors))
                ExitSuccess
                    | trim out == "1" -> Error (trimEnd (ownershipDiagnostic errors))
                    | trim out == "2" -> Error ("Ownership failed: " ++ trimEnd (if legacyDiagnostics then errors else decodeUtf8 errors))
                    | trim out == "3" -> Error ("Native code failed: " ++ trimEnd (decodeUtf8 errors))
                    | not (null (trim errors)) -> Error ("Native code failed: " ++ trimEnd (decodeUtf8 errors))
                    | otherwise -> Ok out
  where
    ownershipDiagnostic errors
        | legacyDiagnostics && "the ownership tool refused ownership: " `isPrefixOf` errors = errors
        | otherwise = decodeUtf8 errors

monoReceipt :: [Bytes.ByteString] -> Maybe ([Bytes.ByteString], [Bytes.ByteString])
monoReceipt rows = case break (Bytes.isPrefixOf (Bytes.pack "data ")) rows of
    (records, header : remaining)
        | take 1 records == [Bytes.pack "tersus-mir 3"] -> case words (Bytes.unpack header) of
            ["data", digits] -> case reads digits :: [(Integer, String)] of
                [(count, "")] | count >= 0 && count <= toInteger (maxBound :: Int) && show count == digits && header == Bytes.pack ("data " ++ digits) ->
                    let size = fromInteger count
                        (payload, owned) = splitAt size remaining
                     in if length payload == size then Just (records ++ (header : payload), owned) else Nothing
                _ -> Nothing
            _ -> Nothing
    _ -> Nothing

trim :: String -> String
trim = reverse . dropWhile isSpace . reverse . dropWhile isSpace

trimEnd :: String -> String
trimEnd = reverse . dropWhile (== '\n') . reverse

stage :: String -> Result a String -> Result a String
stage prefix (Error e) = Error (prefix ++ e)
stage _ ok = ok

-- The owned program's checked facts are the receipt's for the types the receipt declares (its facts of other types are carried for
-- what follows, and the owned program declares none of them): each declared type has the receipt's row, as it is, or, for a
-- tuple the receipt has no row of, none; and its storage is the receipt's
agreeing :: Program -> Program -> Result () String
agreeing receipt owned = case (progOwnership receipt, progOwnership owned) of
    (Nothing, Nothing) -> Ok ()
    (Just facts, Just rows)
        | Map.lookup "List" (progProtocols owned) /= Map.lookup "List" (progProtocols receipt) || Map.lookup "Box" (progProtocols owned) /= Map.lookup "Box" (progProtocols receipt) ->
            Error "the ownership tool wrote another storage than its receipt has"
        | Map.keysSet rows /= declared -> Error "the ownership tool wrote checked facts of other types than its receipt declares"
        | not (all (agrees facts rows) (Set.toList declared)) -> Error "the ownership tool wrote other checked facts than its receipt has"
        | otherwise -> Ok ()
    _ -> Error "the ownership tool and its receipt disagree on whether the program has checked facts"
  where
    declared = Map.keysSet (progTypes receipt)
    agrees facts rows owner = case (Map.lookup owner facts, Map.lookup owner rows) of
        (Just expected, Just row) -> row == expected
        (Nothing, Just row) -> tupleGeneric (takeWhile (/= '<') owner) /= Nothing && row == OwnershipFacts Nothing Nothing Nothing Nothing
        _ -> False
