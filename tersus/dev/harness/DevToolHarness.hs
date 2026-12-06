-- Helpers shared by the dev tool harnesses (ownership-handoff, link-receipt, proof-gate,
-- split-backend): running a native tool over a pipe, and the framing of checked units.
-- Build/proof/audit policy, refusal expectations and the per-tool source snapshots stay in
-- each harness, because they differ per tool.
module DevToolHarness
    ( require
    , runTool
    , frameUnit
    , buildReceiptRequest
    , parseFramedUnits
    , parseUnitHeader
    ) where

import System.Exit (ExitCode (..))
import System.Timeout (timeout)

import DataCodec (quote)
import qualified Modules as Host
import Native (runCommandWithInputFull)
import Utils (Result (..))

require :: Result a String -> IO a
require (Ok x) = pure x
require (Error e) = fail e

runTool :: String -> FilePath -> [String] -> String -> IO String
runTool label exe args input = do
    res <- timeout 300000000 (runCommandWithInputFull exe args input)
    case res of
        Just (ExitSuccess, out, "") -> pure out
        Just (code, out, err) -> fail (label ++ ": " ++ show (code, take 240 out, err))
        Nothing -> fail (label ++ ": timed out")

frameUnit :: (Host.ModuleId, String) -> String
frameUnit (Host.ModuleId pkg msub, body) =
    "unit " ++ quote pkg ++ " " ++ maybe "none" (\s -> "some " ++ quote s) msub ++ " " ++ show (length (lines body)) ++ "\n" ++ body

buildReceiptRequest :: Int -> [(Host.ModuleId, String)] -> String -> String
buildReceiptRequest libCount units linkedText =
    "pass link-receipt " ++ show (length units) ++ " " ++ show libCount ++ "\n"
        ++ concatMap frameUnit units
        ++ "linked " ++ show (length (lines linkedText)) ++ "\n"
        ++ linkedText

parseFramedUnits :: String -> IO [(Host.ModuleId, String)]
parseFramedUnits text = case lines text of
    hdr : rest | ["checked-units", nStr] <- words hdr, [(n, "")] <- (reads nStr :: [(Int, String)]) -> go n rest []
    _ -> fail ("malformed checked-units header: " ++ take 160 text)
  where
    go 0 [] acc = pure (reverse acc)
    go 0 extra _ = fail ("unexpected trailing lines after checked-units: " ++ show (take 3 extra))
    go remN (uhdr : rest) acc = case parseUnitHeader uhdr of
        Left err -> fail ("malformed unit header " ++ show uhdr ++ ": " ++ err)
        Right (modId, lineCount) ->
            let (body, after) = splitAt lineCount rest
             in if length body /= lineCount
                    then fail ("truncated unit " ++ show modId ++ ": expected " ++ show lineCount ++ " lines, got " ++ show (length body))
                    else go (remN - 1) after ((modId, unlines body) : acc)
    go remN [] _ = fail ("expected " ++ show remN ++ " more framed units")

parseUnitHeader :: String -> Either String (Host.ModuleId, Int)
parseUnitHeader line = case words line of
    ["unit", pkgQ, "none", nStr] -> do
        pkg <- unquote pkgQ
        n <- parsePos nStr
        Right (Host.ModuleId pkg Nothing, n)
    ["unit", pkgQ, "some", subQ, nStr] -> do
        pkg <- unquote pkgQ
        sub <- unquote subQ
        n <- parsePos nStr
        Right (Host.ModuleId pkg (Just sub), n)
    _ -> Left "unexpected token shape"
  where
    unquote s = case reads s of
        [(v, "")] -> Right v
        _ -> Left ("bad quoted string: " ++ s)
    parsePos s = case reads s of
        [(n, "")] | n > 0 -> Right n
        _ -> Left ("bad line count: " ++ s)
