module Hash (fingerprint, fingerprintBytes) where

import Data.Bits (xor)
import qualified Data.ByteString as B
import Data.Char (ord)
import Data.List (foldl')
import Data.Word (Word64, Word8)
import Numeric (showHex)

-- A hash (FNV-1a, 64 bits, as 16 hexadecimal digits) of texts: the parts are told apart, so moving text from one to the next changes it. It names things in a cache,
-- and is not made to resist anyone.
fingerprint :: [String] -> String
fingerprint parts = formatHash (foldl' stepPart fnvOffset parts)
  where
    stepPart h part = step (foldl' step h part) '\0'
    step :: Word64 -> Char -> Word64
    step h c = (h `xor` fromIntegral (ord c)) * fnvPrime

fingerprintBytes :: [B.ByteString] -> String
fingerprintBytes parts = formatHash (foldl' stepPart fnvOffset parts)
  where
    stepPart h part = step (B.foldl' step h part) 0
    step :: Word64 -> Word8 -> Word64
    step h b = (h `xor` fromIntegral b) * fnvPrime

fnvOffset :: Word64
fnvOffset = 14695981039346656037

fnvPrime :: Word64
fnvPrime = 1099511628211

formatHash :: Word64 -> String
formatHash h = replicate (16 - length digits) '0' ++ digits
  where
    digits = showHex h ""
