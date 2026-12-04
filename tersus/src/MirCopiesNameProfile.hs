module MirCopiesNameProfile (nameProfilePrefix, nameProfilePrefixBytes) where

import qualified Data.ByteString as B
import qualified Data.ByteString.Char8 as BS
import Data.Char (chr, digitToInt, isAlphaNum, isHexDigit, isLower, isUpper, ord)
import qualified Data.IntSet as IntSet
import Data.List (foldl')

import Utils (decodeUtf8)

nameProfilePrefix :: [String] -> String
nameProfilePrefix payloads = formatPoints (foldl' collectPoints IntSet.empty payloads)

nameProfilePrefixBytes :: [B.ByteString] -> B.ByteString
nameProfilePrefixBytes payloads = BS.pack (formatPoints (foldl' collectPointsBytes IntSet.empty payloads))

formatPoints :: IntSet.IntSet -> String
formatPoints seenPoints = case classRows (IntSet.toAscList seenPoints) of
    [] -> ""
    rows -> unlines (("name-classes " ++ show (length rows)) : rows)
  where
    classRows [] = []
    classRows (lo : rest) = unwords [show lo, show hi, show mask] : classRows after
      where
        mask = classMask lo
        (hi, after) = extend lo rest
        extend prev (n : ns) | n == prev + 1 && classMask n == mask = extend n ns
        extend prev ns = (prev, ns)

classMask :: Int -> Int
classMask point = fromEnum (isUpper c) + 2 * fromEnum (isLower c) + 4 * fromEnum (isAlphaNum c)
  where
    c = chr point

-- MIR3 and its AST arena share quote: even a literal backslash is escaped, and
-- each non-ASCII UTF-8 sequence is contiguous, so no record parsing is needed.
collectPoints :: IntSet.IntSet -> String -> IntSet.IntSet
collectPoints points = go points
  where
    go acc text = case dropWhile (/= '\\') text of
        [] -> acc
        escaped@(_ : rest) -> case highBytes escaped of
            ([], _) -> go acc rest
            (bytes, after) ->
                let next = foldl' (\seen c -> IntSet.insert (ord c) seen) acc (decodeUtf8 bytes)
                 in next `seq` go next after

collectPointsBytes :: IntSet.IntSet -> B.ByteString -> IntSet.IntSet
collectPointsBytes points = go points
  where
    go acc bs = case BS.elemIndex '\\' bs of
        Nothing -> acc
        Just idx ->
            let escaped = B.drop idx bs
             in case highBytesBS escaped of
                    ([], _) -> go acc (B.drop 1 escaped)
                    (bytes, after) ->
                        let next = foldl' (\seen c -> IntSet.insert (ord c) seen) acc (decodeUtf8 bytes)
                         in next `seq` go next after

highBytes :: String -> (String, String)
highBytes ('\\' : 'x' : h : l : after)
    | isHexDigit h && isHexDigit l && high >= 8 =
        let (bytes, rest) = highBytes after
         in (chr (16 * high + digitToInt l) : bytes, rest)
  where
    high = digitToInt h
highBytes text = ([], text)

highBytesBS :: B.ByteString -> (String, B.ByteString)
highBytesBS bs
    | B.length bs >= 4
    , BS.index bs 0 == '\\'
    , BS.index bs 1 == 'x'
    , let h = BS.index bs 2
    , let l = BS.index bs 3
    , isHexDigit h && isHexDigit l
    , let high = digitToInt h
    , high >= 8 =
        let (bytes, rest) = highBytesBS (B.drop 4 bs)
         in (chr (16 * high + digitToInt l) : bytes, rest)
highBytesBS bs = ([], bs)
