module Main (main) where

import Control.Exception (bracket)
import Control.Monad (unless)
import qualified Data.ByteString.Char8 as Bytes
import Data.List (isInfixOf, isPrefixOf, isSuffixOf)
import qualified GHC.Foreign as GHC
import GHC.IO.Encoding (getFileSystemEncoding, setLocaleEncoding, utf8)
import System.Directory (createDirectory, findExecutable, getTemporaryDirectory, removeDirectoryRecursive)
import System.Environment (getArgs)
import System.Exit (ExitCode (..))
import System.FilePath ((</>))
import qualified System.Posix.Files.ByteString as Posix
import System.Posix.Temp (mkdtemp)
import System.Timeout (timeout)

import Bootstrap (cachedEmitter)
import Freestanding (NativeTarget (..), auditFreestandingBinary, buildFreestanding, hostTarget)
import MirHousekeeping (emitFusedWith)
import qualified Modules as Host
import Native (runCommandWithInputFull)
import Overlay (runOverlay)
import Pipeline (prepareForNative, validatedSourceNoPrelude)
import Utils (Result (..), bindResult, encodeUtf8)

main :: IO ()
main = case hostTarget of
    LinuxX86_64 -> do
        setLocaleEncoding utf8
        tmp <- getTemporaryDirectory
        args <- getArgs
        case args of
            [] -> readerProbe tmp
            ["--overlay"] -> runOverlay Nothing tmp
            ["--overlay-build", cli] -> runOverlay (Just cli) tmp
            _ -> fail "usage: native-snapshot-test [--overlay | --overlay-build <tersus-exe>]"
    OtherTarget _ _ -> putStrLn "SKIP: native snapshot probe requires Linux x86-64"

readerProbe :: FilePath -> IO ()
readerProbe tmp =
    bracket (mkdtemp (tmp </> "tersus-native-snapshot-\955-")) removeDirectoryRecursive $ \work -> do
        adapter <- readFile "dev/native_snapshot/capture.tersus"
        probe <- readFile "dev/native_snapshot/probe.tersus"
        let binary = work </> "probe"
        prepared <- require (validatedSourceNoPrelude True (adapter ++ "\n" ++ probe) `bindResult` prepareForNative)
        ir <- emitFusedWith cachedEmitter prepared >>= require
        buildFreestanding True binary ir >>= require
        auditFreestandingBinary binary >>= require
        cases work binary

require :: Result a String -> IO a
require (Ok value) = pure value
require (Error err) = fail err

fsBytes :: FilePath -> IO Bytes.ByteString
fsBytes path = do
    encoding <- getFileSystemEncoding
    GHC.withCString encoding path Bytes.packCString

expect :: String -> FilePath -> [String] -> (ExitCode, String, String) -> IO ()
expect label binary args expected = do
    result <- timeout 15000000 (runCommandWithInputFull binary args "")
    let summarize (code, out, err) = (code, length out, take 48 out, err)
    unless (result == Just expected) (fail (label ++ ": expected " ++ show (summarize expected) ++ ", got " ++ show (summarize <$> result)))

passed :: String -> IO ()
passed label = putStrLn ("PASS: " ++ label)

cases :: FilePath -> FilePath -> IO ()
cases work binary = do
    let root = work </> "fixture"
        selected = root </> "selected"
        unrelated = root </> "unrelated"
        name = "caf\233\nsource.tersus"
        entry = selected </> name
        poison = unrelated </> "broken.tersus"
        capture = flip (Host.captureFilesystemInput Host.defaultLoadOptions) Nothing
        check label dir filename result = expect label binary [dir, filename] result >> passed label
        success label dir filename bytes = check label dir filename (ExitSuccess, bytes, "")
        refusal label dir filename status = check label dir filename (ExitSuccess, "", show (status :: Int) ++ "\n")
        hostBytes selectedEntry file = do
            (resolver, _, _) <- capture selectedEntry >>= either fail pure
            text <- maybe (fail ("host did not capture " ++ file)) pure (Host.resolverReadFile resolver file)
            pure (encodeUtf8 text)
    mapM_ createDirectory [root, selected, unrelated]
    writeFile (root </> "package.tersus") "noPrelude = true;\n"
    let ordinary = selected </> "entry.tersus"
    writeFile ordinary "return 7;\n"
    writeFile entry ("// \955\r\n// " ++ replicate 9000 'x' ++ "\n")
    writeFile (selected </> "empty.tersus") ""
    linkPath <- fsBytes (selected </> "link.tersus")
    Posix.createSymbolicLink (Bytes.pack "empty.tersus") linkPath
    Bytes.writeFile poison (Bytes.pack "\255")
    bytes <- hostBytes ordinary entry
    success "exact host bytes across read batches, with Unicode and newline in the filename" selected name bytes
    empty <- hostBytes ordinary (selected </> "link.tersus")
    success "regular file symlink and empty source agree with the host" selected "link.tersus" empty
    Bytes.writeFile poison (Bytes.pack "\254\253")
    after <- hostBytes ordinary entry
    unless (after == bytes) (fail "unrelated source changed the selected host bytes")
    success "unrelated invalid .tersus sibling module is not read" selected name after
    (resolver, _, _) <- capture ordinary >>= either fail pure
    unless (Host.resolverReadFile resolver (selected </> "absent.tersus") == Nothing) (fail "host captured missing file")
    refusal "missing selected source refuses" selected "absent.tersus" (-2)
    refusal "missing selected directory refuses" (root </> "absent") name (-2)
    refusal "path instead of a basename refuses" selected "../package.tersus" (-22)
    createDirectory (selected </> "directory.tersus")
    refusal "a directory cannot be returned as source" selected "directory.tersus" (-22)
    pipePath <- fsBytes (selected </> "pipe.tersus")
    Posix.createNamedPipe pipePath 0o600
    refusal "a FIFO refuses without blocking" selected "pipe.tersus" (-22)
    let repeatLabel = "success, missing file, and nonregular file do not leak either descriptor in one process"
    expect repeatLabel binary [selected, "entry.tersus", "repeat"] (ExitSuccess, "cleanup ok\n", "")
    passed repeatLabel
    partialReadCase work binary selected name
    let raw = work </> "raw"
        backslash = "raw\\name.tersus"
    createDirectory raw
    writeFile (raw </> backslash) "literal backslash\n"
    success "backslash remains a literal Linux basename byte" raw backslash "literal backslash\n"
    let opaque = "line\n\xdcff.tersus"
    rawParent <- fsBytes (raw ++ "/")
    holder <- fsBytes (raw </> "holder")
    writeFile (raw </> "holder") "raw name\n"
    Posix.createLink holder (rawParent <> Bytes.pack "line\n\255.tersus")
    success "non-UTF-8 Linux filename below a Unicode temp directory is opened by exact bytes" raw opaque "raw name\n"
    let maxName = replicate 248 'x' ++ ".tersus"
    writeFile (raw </> maxName) "basename boundary\n"
    success "255-byte basename is accepted" raw maxName "basename boundary\n"
    refusal "256-byte basename refuses instead of opening its existing prefix" raw (maxName ++ "x") (-22)
    selectedBytes <- fsBytes selected
    let maxPath = selected ++ replicate (4095 - Bytes.length selectedBytes) '/'
    success "4095-byte directory pathname is accepted" maxPath "entry.tersus" "return 7;\n"
    refusal "4096-byte directory pathname refuses instead of opening its existing prefix" (maxPath ++ "/") "entry.tersus" (-22)
    let invalid = work </> "invalid.tersus"
    Bytes.writeFile invalid (Bytes.pack "\255")
    invalidHost <- capture invalid
    case invalidHost of
        Left err | "byte sequence" `isInfixOf` err -> pure ()
        _ -> fail ("expected host UTF-8 decoding failure, got " ++ show invalidHost)
    success "host rejects invalid UTF-8; the raw reader preserves the bytes for decoding" work "invalid.tersus" "\255"

partialReadCase :: FilePath -> FilePath -> FilePath -> String -> IO ()
partialReadCase work binary dir name = do
    strace <- findExecutable "strace"
    case strace of
        Nothing -> putStrLn "SKIP: partial-read EIO injection requires strace"
        Just trace -> do
            let label = "EIO after a successful read refuses without returning the prefix"
                traceFile = work </> "read.trace"
            expect label trace
                ["-qq", "-s", "0", "-e", "trace=read", "-e", "inject=read:error=EIO:when=2",
                 "-o", traceFile, "--", binary, dir, name]
                (ExitSuccess, "", "-5\n")
            readCalls <- filter (isPrefixOf "read(") . lines <$> readFile traceFile
            case readCalls of
                [first, second] | " = 4096" `isSuffixOf` first && " = -1 EIO " `isInfixOf` second && "(INJECTED)" `isSuffixOf` second -> passed label
                _ -> fail (label ++ ": expected a successful chunk and an injected failure, got " ++ show readCalls)
