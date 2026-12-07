{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE UnboxedTuples #-}
{-# LANGUAGE ViewPatterns #-}

module MirEval
    ( MirValue (MInt, MBool, MList, MData, MFn, MEmpty, MRef)
    , runProgram
    , runProgramOutput
    , runProgramWith
    , runProgramStreams
    , runProgramIn
    , RunEnv (..)
    , Outcome (..)
    , runProgramEnv
    , runNamedFunction
    , renderMirValue
    , toMirValue
    , fromMirValue
    ) where

import Control.Monad.ST (runST)
import Data.Bits ((.&.), (.|.), shiftL, shiftR, xor)
import Data.ByteString (ByteString)
import qualified Data.ByteString as BS
import Data.Char (chr)
import Data.Foldable (toList)
import Data.Int (Int64)
import Data.IntMap.Strict (IntMap)
import qualified Data.IntMap.Strict as IntMap
import Data.IntSet (IntSet)
import qualified Data.IntSet as IntSet
import Data.IORef (IORef, atomicModifyIORef', newIORef, readIORef)
import Data.List (elemIndex, intercalate)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import qualified Data.Map.Lazy as LazyMap
import Data.Sequence (Seq, ViewL (..), ViewR (..), (|>))
import qualified Data.Sequence as Seq
import qualified Data.Set as Set
import Data.STRef (STRef, modifySTRef', newSTRef, readSTRef, writeSTRef)
import Data.Word (Word64)
import GHC.Exts
    ( Int (..)
    , SmallArray#
    , SmallMutableArray#
    , addIntC#
    , indexSmallArray#
    , isTrue#
    , newSmallArray#
    , readSmallArray#
    , reallyUnsafePtrEquality#
    , sizeofSmallArray#
    , subIntC#
    , thawSmallArray#
    , timesInt2#
    , unsafeFreezeSmallArray#
    , writeSmallArray#
    )
import GHC.ST (ST (..))
import System.IO.Unsafe (unsafePerformIO)
import System.Mem.StableName (StableName, makeStableName)

import Mir
import Types (Name, Rel (..), Variable)
import Syntax (Value (..))
import Utils

-- Small immutable array wrapper backed directly by GHC's SmallArray# primop
data SmallArr a = SmallArr (SmallArray# a)

smallArrLen :: SmallArr a -> Int
smallArrLen (SmallArr arr#) = I# (sizeofSmallArray# arr#)
{-# INLINE smallArrLen #-}

smallArrIndex :: SmallArr a -> Int -> a
smallArrIndex (SmallArr arr#) (I# i#) = case indexSmallArray# arr# i# of
    (# x #) -> x
{-# INLINE smallArrIndex #-}

smallArrFromList :: Int -> [a] -> SmallArr a
smallArrFromList !n xs = runST $ do
    marr <- newSmallMutArr n (error "smallArrFromList: uninitialized")
    fill 0 xs marr
    unsafeFreezeSmallMutArr marr
  where
    fill !_ [] _ = pure ()
    fill !i (y : ys) marr = writeSmallMutArr marr i y >> fill (i + 1) ys marr

smallArrToList :: SmallArr a -> [a]
smallArrToList arr = go 0 (smallArrLen arr)
  where
    go !i !n
        | i >= n = []
        | otherwise = smallArrIndex arr i : go (i + 1) n

smallArrEq :: Eq a => SmallArr a -> SmallArr a -> Bool
smallArrEq a b =
    let !n = smallArrLen a
     in n == smallArrLen b && go 0 n
  where
    go !i !n
        | i >= n = True
        | smallArrIndex a i == smallArrIndex b i = go (i + 1) n
        | otherwise = False

smallArrUpdate :: SmallArr a -> Int -> a -> SmallArr a
smallArrUpdate (SmallArr arr#) !idx !val = runST $ ST $ \s0 ->
    let !n# = sizeofSmallArray# arr#
     in case thawSmallArray# arr# 0# n# s0 of
            (# s1, marr# #) -> case idx of
                I# i# -> case writeSmallArray# marr# i# val s1 of
                    s2 -> case unsafeFreezeSmallArray# marr# s2 of
                        (# s3, arr'# #) -> (# s3, SmallArr arr'# #)

smallArrMapST :: (a -> ST s b) -> SmallArr a -> ST s (SmallArr b)
smallArrMapST f arr = do
    let !n = smallArrLen arr
    marr <- newSmallMutArr n (error "smallArrMapST: uninitialized")
    let go !i
            | i >= n = unsafeFreezeSmallMutArr marr
            | otherwise = do
                !y <- f (smallArrIndex arr i)
                writeSmallMutArr marr i y
                go (i + 1)
    go 0

smallArrAny :: (a -> Bool) -> SmallArr a -> Bool
smallArrAny p arr = go 0 (smallArrLen arr)
  where
    go !i !n
        | i >= n = False
        | p (smallArrIndex arr i) = True
        | otherwise = go (i + 1) n

data SmallMutArr s a = SmallMutArr (SmallMutableArray# s a)

newSmallMutArr :: Int -> a -> ST s (SmallMutArr s a)
newSmallMutArr (I# n#) x = ST $ \s0 -> case newSmallArray# n# x s0 of
    (# s1, marr# #) -> (# s1, SmallMutArr marr# #)
{-# INLINE newSmallMutArr #-}

readSmallMutArr :: SmallMutArr s a -> Int -> ST s a
readSmallMutArr (SmallMutArr marr#) (I# i#) = ST $ \s0 -> readSmallArray# marr# i# s0
{-# INLINE readSmallMutArr #-}

writeSmallMutArr :: SmallMutArr s a -> Int -> a -> ST s ()
writeSmallMutArr (SmallMutArr marr#) (I# i#) x = ST $ \s0 -> case writeSmallArray# marr# i# x s0 of
    s1 -> (# s1, () #)
{-# INLINE writeSmallMutArr #-}

unsafeFreezeSmallMutArr :: SmallMutArr s a -> ST s (SmallArr a)
unsafeFreezeSmallMutArr (SmallMutArr marr#) = ST $ \s0 -> case unsafeFreezeSmallArray# marr# s0 of
    (# s1, arr# #) -> (# s1, SmallArr arr# #)
{-# INLINE unsafeFreezeSmallMutArr #-}

fastStrEq :: String -> String -> Bool
fastStrEq a b = isTrue# (reallyUnsafePtrEquality# a b) || a == b
{-# INLINE fastStrEq #-}

lookupFast :: Variable -> [(Variable, MirValue)] -> Maybe MirValue
lookupFast _ [] = Nothing
lookupFast k ((f, v) : rest)
    | fastStrEq k f = Just v
    | otherwise = lookupFast k rest
{-# INLINE lookupFast #-}

data RecordSchema = RecordSchema
    { rsName       :: !Name
    , rsFieldNames :: ![Variable]
    , rsFields     :: !(SmallArr Variable)
    , rsSize       :: {-# UNPACK #-} !Int
    }

sameSchema :: RecordSchema -> RecordSchema -> Bool
sameSchema a b = isTrue# (reallyUnsafePtrEquality# a b)
{-# INLINE sameSchema #-}

schemaFieldIndex :: RecordSchema -> Variable -> Maybe Int
schemaFieldIndex sc field = go 0 (rsSize sc)
  where
    arr = rsFields sc
    go !i !n
        | i >= n = Nothing
        | fastStrEq field (smallArrIndex arr i) = Just i
        | otherwise = go (i + 1) n
{-# INLINE schemaFieldIndex #-}

-- Runs the MIR: a function is its locals and the block it is in. The statements of the block run, then the
-- terminator says where to go next. The operations that need a contract the validator proved (a divisor that is not 0,
-- an index in range) still check it and report an error, so that a mistake of the validator is a failure here instead
-- of a wrong answer, as it is in the evaluator of the AST.
data MirValue
    = MInt64 {-# UNPACK #-} !Int64
    | MBigInt !Integer
    | MBool !Bool
    | MSequence !Bool !(Seq MirValue)
    | MRecord !Bool !RecordSchema !(SmallArr MirValue)
    | MRecordList !Bool !Name ![(Variable, MirValue)]
    | MFn !Name
    | MClosure !Name !MirValue
    | -- What an empty Uninit<T> holds: nothing, which no operation can read
      MEmpty
    | -- A reference to a place in the frame that runs it: the local it starts from, and the fields and indexes from
      -- there (REFERENCES.md). Reading it gives the place's current value; a call through an update reference
      -- writes the callee's final value back into the place.
      MRef !Local ![EvalStep]
    | -- Internal sentinel for uninitialized frame slots; never exposed outside MirEval
      MUndef

minInt64Integer, maxInt64Integer :: Integer
minInt64Integer = toInteger (minBound :: Int64)
maxInt64Integer = toInteger (maxBound :: Int64)

-- The numbers a program meets constantly (indexes, lengths, bytes, small arithmetic) are
-- boxed once and shared. A number is compared and shown by its value, so which box holds it
-- cannot be observed; sharing only keeps the boxes that survive a call out of the collector.
smallIntLow, smallIntHigh :: Int64
smallIntLow = -1024
smallIntHigh = 4096

{-# NOINLINE smallIntTable #-}
smallIntTable :: SmallArr MirValue
smallIntTable = smallArrFromList n [MInt64 (smallIntLow + fromIntegral i) | i <- [0 .. n - 1]]
  where
    n = fromIntegral (smallIntHigh - smallIntLow) + 1

mkInt64 :: Int64 -> MirValue
mkInt64 n
    | n >= smallIntLow && n <= smallIntHigh = smallArrIndex smallIntTable (fromIntegral (n - smallIntLow))
    | otherwise = MInt64 n
{-# INLINE mkInt64 #-}

pattern MInt :: Integer -> MirValue
pattern MInt n <- (mirToInt -> Just n)
  where
    MInt n
        | n >= minInt64Integer && n <= maxInt64Integer = mkInt64 (fromInteger n)
        | otherwise = MBigInt n

mirToInt :: MirValue -> Maybe Integer
mirToInt (MInt64 n) = Just (toInteger n)
mirToInt (MBigInt n) = Just n
mirToInt _ = Nothing
{-# INLINE mirToInt #-}

pattern MList :: [MirValue] -> MirValue
pattern MList values <- MSequence _ (toList -> values)
  where
    MList values = MSequence (any hasRef values) (Seq.fromList values)

pattern MData :: Name -> [(Variable, MirValue)] -> MirValue
pattern MData name fields <- (mirToData -> Just (name, fields))
  where
    MData name fields = MRecordList (any (hasRef . snd) fields) name fields

mirToData :: MirValue -> Maybe (Name, [(Variable, MirValue)])
mirToData (MRecord _ sc vals) = Just (rsName sc, zip (rsFieldNames sc) (smallArrToList vals))
mirToData (MRecordList _ name fields) = Just (name, fields)
mirToData _ = Nothing
{-# INLINE mirToData #-}

{-# COMPLETE MInt, MBool, MList, MData, MFn, MClosure, MEmpty, MRef #-}

hasRef :: MirValue -> Bool
hasRef (MRef _ _) = True
hasRef (MSequence r _) = r
hasRef (MRecord r _ _) = r
hasRef (MRecordList r _ _) = r
hasRef _ = False
{-# INLINE hasRef #-}

instance Eq MirValue where
    MInt64 a == MInt64 b = a == b
    MBigInt a == MBigInt b = a == b
    MInt64 a == MBigInt b = toInteger a == b
    MBigInt a == MInt64 b = a == toInteger b
    MBool a == MBool b = a == b
    MSequence _ a == MSequence _ b = a == b
    MRecord _ sc1 v1 == MRecord _ sc2 v2
        | sameSchema sc1 sc2 = smallArrEq v1 v2
        | otherwise = rsName sc1 == rsName sc2 && zip (rsFieldNames sc1) (smallArrToList v1) == zip (rsFieldNames sc2) (smallArrToList v2)
    MRecord _ sc1 v1 == MRecordList _ n2 f2 = rsName sc1 == n2 && zip (rsFieldNames sc1) (smallArrToList v1) == f2
    MRecordList _ n1 f1 == MRecord _ sc2 v2 = n1 == rsName sc2 && f1 == zip (rsFieldNames sc2) (smallArrToList v2)
    MRecordList _ n1 f1 == MRecordList _ n2 f2 = n1 == n2 && f1 == f2
    MFn a == MFn b = a == b
    MClosure n1 c1 == MClosure n2 c2 = n1 == n2 && c1 == c2
    MEmpty == MEmpty = True
    MRef l1 s1 == MRef l2 s2 = l1 == l2 && s1 == s2
    MUndef == MUndef = True
    _ == _ = False

instance Show MirValue where
    showsPrec p value = case value of
        MInt64 n -> constructor "MInt" [showsPrec 11 (toInteger n)]
        MBigInt n -> constructor "MInt" [showsPrec 11 n]
        MBool b -> constructor "MBool" [showsPrec 11 b]
        MSequence _ values -> constructor "MList" [showsPrec 11 (toList values)]
        MRecord _ sc vals -> constructor "MData" [showsPrec 11 (rsName sc), showsPrec 11 (zip (rsFieldNames sc) (smallArrToList vals))]
        MRecordList _ name fields -> constructor "MData" [showsPrec 11 name, showsPrec 11 fields]
        MFn name -> constructor "MFn" [showsPrec 11 name]
        MClosure name _ -> constructor "MClosure" [showsPrec 11 name]
        MEmpty -> showString "MEmpty"
        MRef local steps -> constructor "MRef" [showsPrec 11 local, showsPrec 11 steps]
        MUndef -> showString "MUndef"
      where
        constructor name args = showParen (p > 10) (showString name . foldr (.) id [showChar ' ' . arg | arg <- args])

-- A step from the root of a borrowed place to the place itself, with its index a value
data EvalStep = EvalField !Variable | EvalIndex !Integer
    deriving (Eq, Show)

-- The value of _0 when the program returns, and Nothing when it ends without
runProgram :: Program -> Result (Maybe MirValue) String
runProgram = mapResult snd . runProgramOutput

-- The bytes that the program wrote with writeByte (as characters from 0 to 255), and the value it returns, when there is no input
runProgramOutput :: Program -> Result (String, Maybe MirValue) String
runProgramOutput = runProgramWith ""

-- The same for a program given input, the bytes (as characters from 0 to 255) that readByte reads in turn. The input is read as the program
-- asks for it, so it can be a stream that is not at its end.
runProgramWith :: String -> Program -> Result (String, Maybe MirValue) String
runProgramWith input program = mapResult (\(out, _, value) -> (out, value)) (runProgramStreams input program)

-- The same, with the bytes written to the standard error too (as characters from 0 to 255)
runProgramStreams :: String -> Program -> Result (String, String, Maybe MirValue) String
runProgramStreams input = runProgramIn [] input

-- The same for a program that was given arguments: each is its bytes (as characters from 0 to 255), which argCount and argByte give
runProgramIn :: [String] -> String -> Program -> Result (String, String, Maybe MirValue) String
runProgramIn args input program =
    mapResult (\o -> (outStdout o, outStderr o, outValue o)) (runProgramEnv RunEnv{envArgs = args, envInput = input, envFile = const Nothing} program)

-- What a program is run in: its arguments, the bytes of the standard input, and the files it can read (a file by its path, as the bytes of the path, with
-- the bytes of its contents, or Nothing when there is no such file). A program that writes a file does not change what this gives: it reads its own
-- writes, and the files it wrote are in the outcome.
data RunEnv = RunEnv
    { envArgs :: [String]
    , envInput :: String
    , envFile :: FilePath -> Maybe String
    }

-- What a program did: the bytes it wrote to the standard output and to the standard error, the files it wrote (each path once, in the order of its first
-- write, with what the file holds at the end), and the value it returns
data Outcome = Outcome
    { outStdout :: String
    , outStderr :: String
    , outFiles :: [(FilePath, String)]
    , outValue :: Maybe MirValue
    }

-- =========================================================================
-- Program pre-compilation & StableName caching
-- =========================================================================

data COp
    = CLocal {-# UNPACK #-} !Int
    | CConst !MirValue

data CRefStep
    = CRefField !Variable
    | CRefIndex !COp

data CRvalue
    = CUse !COp
    | CBorrow {-# UNPACK #-} !Int ![CRefStep]
    | CDeref !COp
    | CBinaryOp !BinOp !COp !COp
    | CListLen !COp
    | CListFirst !COp
    | CListLast !COp
    | CListGet !COp !COp
    | CListPush !COp !COp
    | CListPop !COp
    | CListSet !COp !COp !COp
    | CListOp !ListOp ![COp]
    | CMakeList ![COp]
    | CPackClosure !COp !Name
    | CMakeData !RecordSchema ![COp]
    | CReadField !COp !Name !Name !Variable !(Maybe (RecordSchema, Int)) !Bool
    | CIsVariant !COp !Name

data CStmt
    = CAssign {-# UNPACK #-} !Int !CRvalue
    | CAssignRef {-# UNPACK #-} !Int ![CRefStep] !CRvalue
    | CListMutation {-# UNPACK #-} !Int ![CRefStep] !ListOp ![COp]
    | CPathByte {-# UNPACK #-} !Int !COp
    | CFileLoad {-# UNPACK #-} !Int
    | CFileByte {-# UNPACK #-} !Int !COp
    | CStoreByte {-# UNPACK #-} !Int !COp
    | CFileStore {-# UNPACK #-} !Int
    | CArgCount {-# UNPACK #-} !Int
    | CArgByte {-# UNPACK #-} !Int !COp !COp
    | CReadByte {-# UNPACK #-} !Int
    | CWriteByte {-# UNPACK #-} !Int !COp
    | CWriteError {-# UNPACK #-} !Int !COp
    | CMemOp {-# UNPACK #-} !Int !ListOp ![COp]

data CTerm
    = CGoto {-# UNPACK #-} !Int
    | CSwitchBool !COp {-# UNPACK #-} !Int {-# UNPACK #-} !Int
    | CDirectCall !CompiledFn ![COp] ![Bool] !Bool ![(Int, Int)] {-# UNPACK #-} !Int {-# UNPACK #-} !Int
    | CIndirectCall !COp ![COp] {-# UNPACK #-} !Int {-# UNPACK #-} !Int
    | CExternCall !Name ![COp]
    | CUnknownCall !Name ![COp]
    | CReturn
    | CUnreachable

data CompiledBlock = CompiledBlock
    { cbStmts :: ![CStmt]
    , cbTerm  :: !CTerm
    }

data CompiledFn = CompiledFn
    { cfParamCount  :: {-# UNPACK #-} !Int
    , cfParams      :: ![Int]
    , cfParamIndex  :: !(IntMap Int)
    , cfParamLent   :: ![Bool]
    , cfMutParams   :: ![(Int, Int)]
    , cfMutBorrowed :: !IntSet
    , cfFrameSize   :: {-# UNPACK #-} !Int
    , cfBlockArr    :: !(SmallArr (Maybe CompiledBlock))
    , cfBlockArrLen :: {-# UNPACK #-} !Int
    , cfBlockExtra  :: !(IntMap CompiledBlock)
    }

data CompiledProgram = CompiledProgram
    { cpMain      :: !CompiledFn
    , cpFunctions :: !(Map Name CompiledFn)
    , cpHasRefs   :: !Bool
    }

{-# NOINLINE compiledProgramCache #-}
compiledProgramCache :: IORef [(StableName Program, CompiledProgram)]
compiledProgramCache = unsafePerformIO (newIORef [])

getCompiledProgram :: Program -> CompiledProgram
getCompiledProgram !program = unsafePerformIO $ do
    sn <- makeStableName program
    entries <- readIORef compiledProgramCache
    case lookup sn entries of
        Just cp -> pure cp
        Nothing -> do
            let cp = compileProgram program
            atomicModifyIORef' compiledProgramCache $ \cur ->
                case lookup sn cur of
                    Just existing -> (cur, existing)
                    Nothing -> ((sn, cp) : take 3 cur, cp)

-- Build intern table and record schemas in one pass over the program, then compile functions
-- with knot-tying for direct calls.
compileProgram :: Program -> CompiledProgram
compileProgram program = CompiledProgram{cpMain = mainFn, cpFunctions = fnMap, cpHasRefs = hasRefs}
  where
    allFns = progMain program : Map.elems (progFunctions program)
    hasRefs = makesReferences program

    -- Collect canonical strings & MakeData schemas
    (internMap, schemaMap) = foldl collectFn (Map.empty, Map.empty) allFns

    intern :: String -> String
    intern s = Map.findWithDefault s s internMap

    internAdd :: Map String String -> String -> (Map String String, String)
    internAdd m s = case Map.lookup s m of
        Just canonical -> (m, canonical)
        Nothing -> (Map.insert s s m, s)

    collectFn acc fn = foldl collectBlock acc (Map.elems (fnBlocks fn))
    collectBlock acc (BasicBlock stmts _) = foldl collectStmt acc stmts
    collectStmt acc stmt = case stmt of
        Assign _ rv -> collectRv acc rv
        Peek _ rv -> collectRv acc rv
        AssignRef _ steps rv -> foldl collectStep (collectRv acc rv) steps
        _ -> acc
    collectStep (im, sm) (RefField _ f) = let (im', _) = internAdd im f in (im', sm)
    collectStep acc _ = acc
    collectRv (im, sm) rv = case rv of
        MakeData name fields ->
            let pName = plain name
                (im1, pName') = internAdd im pName
                (im2, fNames) = foldr (\f (m, fs) -> let (m', f') = internAdd m f in (m', f' : fs)) (im1, []) (map fst fields)
                key = (pName', fNames)
             in case Map.lookup key sm of
                    Just _ -> (im2, sm)
                    Nothing ->
                        let n = length fNames
                            sc = RecordSchema pName' fNames (smallArrFromList n fNames) n
                         in (im2, Map.insert key sc sm)
        ReadField _ name field ->
            let (im1, _) = internAdd im (plain name)
                (im2, _) = internAdd im1 field
             in (im2, sm)
        TakeField _ name field ->
            let (im1, _) = internAdd im (plain name)
                (im2, _) = internAdd im1 field
             in (im2, sm)
        IsVariant _ name ->
            let (im1, _) = internAdd im (plain name)
             in (im1, sm)
        Borrow _ steps _ -> foldl collectStep (im, sm) steps
        _ -> (im, sm)

    schemasByName :: Map Name [RecordSchema]
    schemasByName = Map.foldl' (\acc sc -> Map.insertWith (++) (rsName sc) [sc] acc) Map.empty schemaMap

    -- Tie the knot lazily so direct calls hold CompiledFn directly
    lazyFnMap :: LazyMap.Map Name CompiledFn
    lazyFnMap = LazyMap.map compileFn (progFunctions program)

    fnMap :: Map Name CompiledFn
    fnMap = lazyFnMap

    mainFn :: CompiledFn
    mainFn = compileFn (progMain program)

    compileFn :: Function -> CompiledFn
    compileFn fn =
        let params = [l | Local l <- fnParams fn]
            paramCount = length params
            paramIndex = IntMap.fromList (zip params [0 ..])
            lentSet = IntSet.fromList [l | Local l <- fnBorrowed fn ++ fnMutBorrowed fn]
            paramLent = [IntSet.member p lentSet | p <- params]
            mutSpec = specMutParams (fnSpec fn)
            mutParams =
                [ (i, p)
                | (i, param@(Local p)) <- zip [0 ..] (fnParams fn)
                , Just (LocalDecl _ (Just n)) <- [Map.lookup param (fnLocals fn)]
                , n `elem` mutSpec
                ]
            mutBorrowedSet = IntSet.fromList [l | Local l <- fnMutBorrowed fn]
            maxLoc = maxLocalOf fn
            frameSize = min 4096 (max 1 (maxLoc + 1))
            blocks = [(b, compileBlock blk) | (BlockId b, blk) <- Map.toList (fnBlocks fn)]
            maxBlk = foldl (\m (b, _) -> if b >= 0 && b < 4096 then max m b else m) (-1) blocks
            arrLen = maxBlk + 1
            blockArr = runST $ do
                marr <- newSmallMutArr arrLen Nothing
                mapM_ (\(b, cb) -> if b >= 0 && b < arrLen then writeSmallMutArr marr b (Just cb) else pure ()) blocks
                unsafeFreezeSmallMutArr marr
            blockExtra = IntMap.fromList [(b, cb) | (b, cb) <- blocks, b < 0 || b >= arrLen]
         in CompiledFn
                { cfParamCount = paramCount
                , cfParams = params
                , cfParamIndex = paramIndex
                , cfParamLent = paramLent
                , cfMutParams = mutParams
                , cfMutBorrowed = mutBorrowedSet
                , cfFrameSize = frameSize
                , cfBlockArr = blockArr
                , cfBlockArrLen = arrLen
                , cfBlockExtra = blockExtra
                }

    maxLocalOf :: Function -> Int
    maxLocalOf fn =
        let m0 = foldl (\m (Local l) -> if l < 4096 then max m l else m) 0 (fnParams fn ++ Map.keys (fnLocals fn))
         in foldl maxBlock m0 (Map.elems (fnBlocks fn))
      where
        addL m (Local l) = if l >= 0 && l < 4096 then max m l else m
        addOp m (Copy l) = addL m l
        addOp m (Move l) = addL m l
        addOp m (Const _) = m
        maxBlock m (BasicBlock stmts term) = maxTerm (foldl maxStmt m stmts) term
        maxStmt m (Assign d rv) = maxRv (addL m d) rv
        maxStmt m (Peek d rv) = maxRv (addL m d) rv
        maxStmt m (AssignRef r steps rv) = maxRv (foldl maxStep (addL m r) steps) rv
        maxStmt m _ = m
        maxStep m (RefIndex o) = addOp m o
        maxStep m _ = m
        maxRv m rv = case rv of
            Use o -> addOp m o
            Borrow r steps _ -> foldl maxStep (addL m r) steps
            Deref o -> addOp m o
            BinaryOp _ a b -> addOp (addOp m a) b
            ListOp _ os -> foldl addOp m os
            MakeList os -> foldl addOp m os
            MakeBox o -> addOp m o
            PackClosure o _ -> addOp m o
            Unbox o -> addOp m o
            Unsize o -> addOp m o
            MakeData _ fs -> foldl (\acc (_, o) -> addOp acc o) m fs
            ReadField o _ _ -> addOp m o
            AsVariant o _ -> addOp m o
            CopyOf o -> addOp m o
            TakeField l _ _ -> addL m l
            IsVariant o _ -> addOp m o
        maxTerm m term = case term of
            SwitchBool o _ _ -> addOp m o
            Call c os d _ -> addL (foldl addOp (addOp m c) os) d
            _ -> m

    compileOp :: Operand -> COp
    compileOp (Copy (Local l)) = CLocal l
    compileOp (Move (Local l)) = CLocal l
    compileOp (Const c) = CConst (constantValue c)

    compileStep :: RefStep -> CRefStep
    compileStep (RefField _ f) = CRefField (intern f)
    compileStep (RefIndex o) = CRefIndex (compileOp o)

    compileBlock :: BasicBlock -> CompiledBlock
    compileBlock (BasicBlock stmts term) = CompiledBlock (compileStmts stmts) (compileTerm term)

    compileStmts :: [Statement] -> [CStmt]
    compileStmts [] = []
    compileStmts (Ghost{} : rest) = compileStmts rest
    compileStmts (Drop{} : rest) = compileStmts rest
    compileStmts (Peek dest rv : rest) = compileAssign dest rv : compileStmts rest
    compileStmts (Assign dest rv : rest) = compileAssign dest rv : compileStmts rest
    compileStmts (AssignRef (Local r) steps (ListOp op args) : rest) | Just transform <- listMutation op =
        CListMutation r (map compileStep steps) transform (map compileOp args) : compileStmts rest
    compileStmts (AssignRef (Local r) steps rv : rest) =
        CAssignRef r (map compileStep steps) (compileRvalue rv) : compileStmts rest

    compileAssign :: Local -> Rvalue -> CStmt
    compileAssign (Local d) rv = case rv of
        ListOp PathByte [b] -> CPathByte d (compileOp b)
        ListOp FileLoad [] -> CFileLoad d
        ListOp FileByte [i] -> CFileByte d (compileOp i)
        ListOp StoreByte [b] -> CStoreByte d (compileOp b)
        ListOp FileStore [] -> CFileStore d
        ListOp ArgCount [] -> CArgCount d
        ListOp ArgByte [i, j] -> CArgByte d (compileOp i) (compileOp j)
        ListOp ReadByte [] -> CReadByte d
        ListOp WriteByte [o] -> CWriteByte d (compileOp o)
        ListOp WriteError [o] -> CWriteError d (compileOp o)
        ListOp op os | isMemoryOp op -> CMemOp d op (map compileOp os)
        _ -> CAssign d (compileRvalue rv)

    compileRvalue :: Rvalue -> CRvalue
    compileRvalue rv = case rv of
        Use o -> CUse (compileOp o)
        Borrow (Local r) steps _ -> CBorrow r (map compileStep steps)
        Deref o -> CDeref (compileOp o)
        BinaryOp op a b -> CBinaryOp op (compileOp a) (compileOp b)
        ListOp Length [o] -> CListLen (compileOp o)
        ListOp First [o] -> CListFirst (compileOp o)
        ListOp Last [o] -> CListLast (compileOp o)
        ListOp Get [l, i] -> CListGet (compileOp l) (compileOp i)
        ListOp Push [l, x] -> CListPush (compileOp l) (compileOp x)
        ListOp Pop [l] -> CListPop (compileOp l)
        ListOp Set [l, i, x] -> CListSet (compileOp l) (compileOp i) (compileOp x)
        ListOp op os -> CListOp op (map compileOp os)
        MakeList os -> CMakeList (map compileOp os)
        MakeBox o -> CUse (compileOp o)
        PackClosure o thunk -> CPackClosure (compileOp o) thunk
        Unbox o -> CUse (compileOp o)
        Unsize o -> CUse (compileOp o)
        MakeData name fields ->
            let pName = intern (plain name)
                fNames = map (intern . fst) fields
                sc = Map.findWithDefault (RecordSchema pName fNames (smallArrFromList (length fNames) fNames) (length fNames)) (pName, fNames) schemaMap
             in CMakeData sc (map (compileOp . snd) fields)
        ReadField o name field -> compileReadField (compileOp o) name field
        TakeField l name field -> compileReadField (CLocal (unLocal l)) name field
        AsVariant o _ -> CUse (compileOp o)
        CopyOf o -> CUse (compileOp o)
        IsVariant o name -> CIsVariant (compileOp o) (intern (plain name))

    compileReadField :: COp -> Name -> Variable -> CRvalue
    compileReadField op name field =
        let pName = intern (plain name)
            fName = intern field
            hint = case Map.lookup pName schemasByName of
                Just [sc] -> fmap (\idx -> (sc, idx)) (elemIndex fName (rsFieldNames sc))
                _ -> Nothing
            isLenOrCap = fName == "len" || fName == "cap"
         in CReadField op name pName fName hint isLenOrCap

    compileTerm :: Terminator -> CTerm
    compileTerm term = case term of
        Goto (BlockId next) -> CGoto next
        SwitchBool test (BlockId yes) (BlockId no) -> CSwitchBool (compileOp test) yes no
        Return -> CReturn
        Unreachable -> CUnreachable
        Call callee args (Local dest) (BlockId next) ->
            let cArgs = map compileOp args
             in case callee of
                    Const (CFn name)
                        | take 7 name == "extern " -> CExternCall (drop 7 name) cArgs
                        | Just cf <- LazyMap.lookup name lazyFnMap ->
                            let lentFlags = take (length cArgs) (cfParamLent cf ++ repeat True)
                                anyLent = or lentFlags
                                mutWB =
                                    if length cArgs == cfParamCount cf
                                        then
                                            [ (argL, paramL)
                                            | (i, paramL) <- cfMutParams cf
                                            , CLocal argL <- [cArgs !! i]
                                            ]
                                        else []
                             in CDirectCall cf cArgs lentFlags anyLent mutWB dest next
                        | otherwise -> CUnknownCall name cArgs
                    _ -> CIndirectCall (compileOp callee) cArgs dest next

unLocal :: Local -> Int
unLocal (Local n) = n
{-# INLINE unLocal #-}

isMemoryOp :: ListOp -> Bool
isMemoryOp op = case op of
    AddrAlloc -> True
    AddrGet -> True
    AddrTake -> True
    AddrWrite -> True
    AddrDropValue -> True
    AddrDropRange -> True
    AddrResize -> True
    AddrFree -> True
    _ -> False

-- A reference value (MRef) comes only from a Borrow, and an update parameter is only given one, so a program with neither has no
-- reference to resolve, rebase or write back at a call
makesReferences :: Program -> Bool
makesReferences program = any function (progMain program : Map.elems (progFunctions program))
  where
    function fn = not (null (specMutParams (fnSpec fn))) || any borrows (Map.elems (fnBlocks fn))
    borrows (BasicBlock stmts _) = or [True | Assign _ Borrow{} <- stmts]

-- =========================================================================
-- Mutable state and frame inside ST
-- =========================================================================

-- What changes while a program runs: the input that is left, the path being built and the file that was loaded last and the file being built
-- (the bytes of each), the files written so far, heap allocations, and accumulated stdout/stderr in reverse.
data S = S
    { sInput          :: !String
    , sPathRev        :: ![Char]
    , sPathLen        :: {-# UNPACK #-} !Int
    , sLoaded         :: !ByteString
    , sStoreRev       :: ![Char]
    , sStoreLen       :: {-# UNPACK #-} !Int
    , sFiles          :: !(Map FilePath String)
    , sOrderRev       :: ![(FilePath, FilePath)]
    , sOrderSet       :: !(Set.Set FilePath)
    , sHeap           :: !(IntMap Allocation)
    , sNextAllocation :: {-# UNPACK #-} !Int
    , sRefAllocations :: !IntSet
    , sStdoutRev      :: ![Char]
    , sStderrRev      :: ![Char]
    }

data Allocation = Allocation
    { allocSize  :: {-# UNPACK #-} !Int
    , allocSlots :: !(IntMap MirValue)
    }

data RunCtx s = RunCtx
    { rcProgram  :: !CompiledProgram
    , rcHasRefs  :: !Bool
    , rcArgs     :: !(SmallArr ByteString)
    , rcArgCount :: {-# UNPACK #-} !Int
    , rcEnvFile  :: FilePath -> Maybe String
    , rcState    :: !(STRef s S)
    }

data Frame s = Frame
    { frArray :: !(SmallMutArr s MirValue)
    , frSize  :: {-# UNPACK #-} !Int
    , frExtra :: !(IntMap MirValue)
    }

startState :: String -> S
startState input =
    S
        { sInput = input
        , sPathRev = []
        , sPathLen = 0
        , sLoaded = BS.empty
        , sStoreRev = []
        , sStoreLen = 0
        , sFiles = Map.empty
        , sOrderRev = []
        , sOrderSet = Set.empty
        , sHeap = IntMap.empty
        , sNextAllocation = 1
        , sRefAllocations = IntSet.empty
        , sStdoutRev = []
        , sStderrRev = []
        }

stringToBytes :: String -> ByteString
stringToBytes s = BS.pack [fromIntegral (fromEnum c .&. 0xFF) | c <- s]

makeRunCtx :: CompiledProgram -> RunEnv -> ST s (RunCtx s)
makeRunCtx cp env = do
    stRef <- newSTRef (startState (envInput env))
    let argsList = map stringToBytes (envArgs env)
        argCount = length argsList
    pure
        RunCtx
            { rcProgram = cp
            , rcHasRefs = cpHasRefs cp
            , rcArgs = smallArrFromList argCount argsList
            , rcArgCount = argCount
            , rcEnvFile = envFile env
            , rcState = stRef
            }

runProgramEnv :: RunEnv -> Program -> Result Outcome String
runProgramEnv env program =
    let cp = getCompiledProgram program
     in runST $ do
            ctx <- makeRunCtx cp env
            res <- runCompiledFn ctx (cpMain cp) [] IntMap.empty
            case res of
                Error e -> pure (Error e)
                Ok (val, _) -> do
                    s <- readSTRef (rcState ctx)
                    let files = [(spelling, Map.findWithDefault "" key (sFiles s)) | (key, spelling) <- reverse (sOrderRev s)]
                    pure (Ok (Outcome (reverse (sStdoutRev s)) (reverse (sStderrRev s)) files val))

-- Execute a named MIR function in an empty host environment. The caller is
-- responsible for the types, invariants and contracts of the arguments.
runNamedFunction :: Program -> Name -> [MirValue] -> Result (Maybe MirValue) String
runNamedFunction program name args =
    let cp = getCompiledProgram program
     in case Map.lookup name (cpFunctions cp) of
            Nothing -> Error ("Function does not exist: " ++ name)
            Just fn -> runST $ do
                ctx <- makeRunCtx cp RunEnv{envArgs = [], envInput = "", envFile = const Nothing}
                res <- runCompiledFn ctx fn args IntMap.empty
                pure (mapResult fst res)

-- =========================================================================
-- Frame operations
-- =========================================================================

newFrame :: Int -> IntMap MirValue -> ST s (Frame s)
newFrame !sz !extra = do
    arr <- newSmallMutArr sz MUndef
    pure (Frame arr sz extra)
{-# INLINE newFrame #-}

lookupFrame :: Frame s -> Int -> ST s (Maybe MirValue)
lookupFrame fr !l
    | l >= 0 && l < frSize fr = do
        v <- readSmallMutArr (frArray fr) l
        case v of
            MUndef -> pure Nothing
            _ -> pure (Just v)
    | otherwise = pure (IntMap.lookup l (frExtra fr))
{-# INLINE lookupFrame #-}

readLocal :: Frame s -> Int -> ST s (Result MirValue String)
readLocal fr !l = do
    v <- readLocalRaw fr l
    case v of
        MUndef -> pure (Error (undefinedLocal l))
        _ -> pure (Ok v)
{-# INLINE readLocal #-}

-- MUndef is the sentinel for a slot that holds no value, and no program can make one, so an
-- operand read can give it back in place of a Result and leave the message to the one caller
-- that finds it. That keeps the hottest path in the interpreter free of a box per read.
readLocalRaw :: Frame s -> Int -> ST s MirValue
readLocalRaw fr !l
    | l >= 0 && l < frSize fr = readSmallMutArr (frArray fr) l
    | otherwise = case IntMap.lookup l (frExtra fr) of
        Nothing -> pure MUndef
        Just v -> pure v
{-# INLINE readLocalRaw #-}

undefinedLocal :: Int -> String
undefinedLocal l = "Undefined variable: " ++ show (Local l)

-- A constant operand is never MUndef, so only the local spelling is ever reported.
missingOperand :: COp -> String
missingOperand (CLocal l) = undefinedLocal l
missingOperand (CConst _) = "Undefined variable"

writeLocal :: Frame s -> Int -> MirValue -> ST s (Frame s)
writeLocal fr !l !v
    | l >= 0 && l < frSize fr = do
        writeSmallMutArr (frArray fr) l v
        pure fr
    | otherwise = pure fr{frExtra = IntMap.insert l v (frExtra fr)}
{-# INLINE writeLocal #-}

evalOp :: Frame s -> COp -> ST s (Result MirValue String)
evalOp fr o = do
    v <- evalOpRaw fr o
    case v of
        MUndef -> pure (Error (missingOperand o))
        _ -> pure (Ok v)
{-# INLINE evalOp #-}

evalOpRaw :: Frame s -> COp -> ST s MirValue
evalOpRaw fr (CLocal l) = readLocalRaw fr l
evalOpRaw _ (CConst v) = pure v
{-# INLINE evalOpRaw #-}

evalOps :: Frame s -> [COp] -> ST s (Result [MirValue] String)
evalOps _ [] = pure (Ok [])
evalOps fr (o : os) = do
    v <- evalOpRaw fr o
    case v of
        MUndef -> pure (Error (missingOperand o))
        _ -> do
            rvs <- evalOps fr os
            case rvs of
                Error e -> pure (Error e)
                Ok vs -> pure (Ok (v : vs))

-- =========================================================================
-- Heap operations
-- =========================================================================

allocationSpan :: Integer
allocationSpan = 4294967296

allocationSpanInt :: Int
allocationSpanInt = 4294967296

splitAddress :: MirValue -> Maybe (Int, Int)
splitAddress (MInt64 addr) =
    let !k = fromIntegral (addr `shiftR` 32) :: Int
        !slot = fromIntegral (addr .&. 0xFFFFFFFF) :: Int
     in Just (k, slot)
splitAddress (MBigInt addr) =
    let (k, slot) = addr `divMod` allocationSpan
     in if k >= toInteger (minBound :: Int) && k <= toInteger (maxBound :: Int)
            then Just (fromInteger k, fromInteger slot)
            else Nothing
splitAddress _ = Nothing
{-# INLINE splitAddress #-}

slotAt :: S -> MirValue -> Result (Int, Allocation, Int) String
slotAt s addr = case splitAddress addr of
    Just (k, slot) -> case IntMap.lookup k (sHeap s) of
        Just a | slot < allocSize a -> Ok (k, a, slot)
        Just _ -> Error "An address past the end of its allocation was used"
        Nothing -> Error "An address of memory that is not allocated (it was freed, or never allocated) was used"
    Nothing -> Error "An address of memory that is not allocated (it was freed, or never allocated) was used"

wholeAt :: S -> MirValue -> Result (Int, Allocation) String
wholeAt s addr = case splitAddress addr of
    Just (k, slot) -> case IntMap.lookup k (sHeap s) of
        Just a | slot == 0 -> Ok (k, a)
        Just _ -> Error "Memory was freed or resized from an address that is not the start of its allocation"
        Nothing -> Error "Memory that is not allocated (it was freed already, or never allocated) was freed or resized"
    Nothing -> Error "Memory that is not allocated (it was freed already, or never allocated) was freed or resized"

allocate :: RunCtx s -> MirValue -> ST s (Result MirValue String)
allocate ctx (MInt64 n)
    | n < 0 = pure (Error "Addr::alloc needs a number of slots that is not negative")
    | n >= 4294967296 = pure (Error "Addr::alloc was asked for more memory than there is")
    | otherwise = do
        s <- readSTRef (rcState ctx)
        let !k = sNextAllocation s
            !nInt = fromIntegral n :: Int
            !heap' = IntMap.insert k (Allocation nInt IntMap.empty) (sHeap s)
        writeSTRef (rcState ctx) s{sHeap = heap', sNextAllocation = k + 1}
        if k < 2147483648
            then pure (Ok (MInt64 (fromIntegral (k * allocationSpanInt))))
            else pure (Ok (MInt (toInteger k * allocationSpan)))
allocate _ (MBigInt n)
    | n < 0 = pure (Error "Addr::alloc needs a number of slots that is not negative")
    | otherwise = pure (Error "Addr::alloc was asked for more memory than there is")
allocate _ _ = pure (Error "AddrAlloc is given an address, numbers and a value, without the permission (which is erased before the program runs)")

addAddr :: MirValue -> MirValue -> MirValue
addAddr (MInt64 p) (MInt64 i) =
    let !s = toInteger p + toInteger i
     in if s >= minInt64Integer && s <= maxInt64Integer then MInt64 (p + i) else MBigInt s
addAddr (MInt p) (MInt i) = MInt (p + i)
addAddr _ _ = MInt64 0
{-# INLINE addAddr #-}

readSlot :: RunCtx s -> Bool -> MirValue -> ST s (Result MirValue String)
readSlot ctx taking addr = do
    s <- readSTRef (rcState ctx)
    case slotAt s addr of
        Error e -> pure (Error e)
        Ok (k, a, slot) -> case IntMap.lookup slot (allocSlots a) of
            Nothing -> pure (Error "A slot that holds no value was read")
            Just v -> do
                if taking
                    then
                        let !a' = a{allocSlots = IntMap.delete slot (allocSlots a)}
                         in writeSTRef (rcState ctx) s{sHeap = IntMap.insert k a' (sHeap s)}
                    else pure ()
                pure (Ok v)

writeSlot :: RunCtx s -> MirValue -> MirValue -> ST s (Result () String)
writeSlot ctx addr !v = do
    s <- readSTRef (rcState ctx)
    case slotAt s addr of
        Error e -> pure (Error e)
        Ok (k, a, slot) ->
            if IntMap.member slot (allocSlots a)
                then pure (Error "A value was written over a slot that holds one")
                else do
                    let !a' = a{allocSlots = IntMap.insert slot v (allocSlots a)}
                        !refs' = if hasRef v then IntSet.insert k (sRefAllocations s) else sRefAllocations s
                    writeSTRef (rcState ctx) s{sHeap = IntMap.insert k a' (sHeap s), sRefAllocations = refs'}
                    pure (Ok ())

release :: RunCtx s -> MirValue -> ST s (Result () String)
release ctx addr = do
    s <- readSTRef (rcState ctx)
    case wholeAt s addr of
        Error e -> pure (Error e)
        Ok (k, a) ->
            if IntMap.null (allocSlots a)
                then do
                    writeSTRef (rcState ctx) s{sHeap = IntMap.delete k (sHeap s), sRefAllocations = IntSet.delete k (sRefAllocations s)}
                    pure (Ok ())
                else pure (Error "Memory that still holds a value was freed, which would lose it")

reallocate :: RunCtx s -> MirValue -> MirValue -> ST s (Result MirValue String)
reallocate ctx addr nVal = case nVal of
    MInt n
        | n < 0 -> pure (Error "Addr::resize needs a number of slots that is not negative")
        | otherwise -> do
            s0 <- readSTRef (rcState ctx)
            case wholeAt s0 addr of
                Error e -> pure (Error e)
                Ok (oldK, a) ->
                    if any (\slot -> toInteger slot >= n) (IntMap.keys (allocSlots a))
                        then pure (Error "Memory was resized to fewer slots than hold values")
                        else do
                            let moved = allocSlots a
                            writeSTRef (rcState ctx) s0{sHeap = IntMap.delete oldK (sHeap s0)}
                            resQ <- allocate ctx nVal
                            case resQ of
                                Error e -> pure (Error e)
                                Ok q -> do
                                    s1 <- readSTRef (rcState ctx)
                                    let newK = case splitAddress q of
                                            Just (k', _) -> k'
                                            Nothing -> 0
                                        refs =
                                            if IntSet.member oldK (sRefAllocations s1)
                                                then IntSet.insert newK (IntSet.delete oldK (sRefAllocations s1))
                                                else sRefAllocations s1
                                    writeSTRef (rcState ctx) s1{sHeap = IntMap.adjust (\al -> al{allocSlots = moved}) newK (sHeap s1), sRefAllocations = refs}
                                    pure (Ok q)
    _ -> pure (Error "AddrResize is given an address, numbers and a value, without the permission (which is erased before the program runs)")

runMemoryOp :: RunCtx s -> ListOp -> [MirValue] -> ST s (Result MirValue String)
runMemoryOp ctx op args = case (op, args) of
    (AddrAlloc, [n]) -> allocate ctx n
    (AddrGet, [p@MInt{}, i@MInt{}]) -> readSlot ctx False (addAddr p i)
    (AddrTake, [p@MInt{}, i@MInt{}]) -> readSlot ctx True (addAddr p i)
    (AddrWrite, [p@MInt{}, i@MInt{}, x]) -> do
        r <- writeSlot ctx (addAddr p i) x
        pure (mapResult (const (MInt64 0)) r)
    (AddrDropValue, [p@MInt{}, i@MInt{}]) -> do
        r <- readSlot ctx True (addAddr p i)
        pure (mapResult (const (MInt64 0)) r)
    (AddrDropRange, [p@MInt{}, MInt i, MInt n]) -> dropLoop i (i + n)
      where
        dropLoop !j !end
            | j >= end = pure (Ok (MInt64 0))
            | otherwise = do
                r <- readSlot ctx True (addAddr p (MInt j))
                case r of
                    Error e -> pure (Error e)
                    Ok _ -> dropLoop (j + 1) end
    (AddrResize, [p@MInt{}, n@MInt{}]) -> reallocate ctx p n
    (AddrFree, [p@MInt{}]) -> do
        r <- release ctx p
        pure (mapResult (const (MInt64 0)) r)
    _ -> pure (Error (show op ++ " is given an address, numbers and a value, without the permission (which is erased before the program runs)"))

-- =========================================================================
-- I/O & File operations
-- =========================================================================

samePath :: FilePath -> FilePath
samePath path = (if absolute then "/" else "") ++ intercalate "/" (reverse kept)
  where
    absolute = take 1 path == "/"
    kept = foldl step [] (segments path)
    step acc segment = case segment of
        "" -> acc
        "." -> acc
        ".." -> case acc of
            previous : more | previous /= ".." -> more
            [] | absolute -> []
            _ -> ".." : acc
        _ -> segment : acc
    segments text = case break (== '/') text of
        (segment, []) -> [segment]
        (segment, _ : rest) -> segment : segments rest

builtPath :: S -> FilePath
builtPath s = takeWhile (/= '\0') (reverse (sPathRev s))

ioPathByte :: RunCtx s -> MirValue -> ST s (Result MirValue String)
ioPathByte ctx v = case v of
    MInt64 b -> do
        s <- readSTRef (rcState ctx)
        if sPathLen s < 4095
            then do
                let !c = chr (fromIntegral (b .&. 0xFF))
                    !len' = sPathLen s + 1
                writeSTRef (rcState ctx) s{sPathRev = c : sPathRev s, sPathLen = len'}
                pure (Ok (MInt64 (fromIntegral len')))
            else pure (Ok (MInt64 (fromIntegral (sPathLen s))))
    MBigInt b -> do
        s <- readSTRef (rcState ctx)
        if sPathLen s < 4095
            then do
                let !c = chr (fromInteger (b `mod` 256))
                    !len' = sPathLen s + 1
                writeSTRef (rcState ctx) s{sPathRev = c : sPathRev s, sPathLen = len'}
                pure (Ok (MInt64 (fromIntegral len')))
            else pure (Ok (MInt64 (fromIntegral (sPathLen s))))
    _ -> pure (Error "An Int was expected")

ioFileLoad :: RunCtx s -> ST s MirValue
ioFileLoad ctx = do
    s <- readSTRef (rcState ctx)
    let path = builtPath s
        contents = if null path then Nothing else maybe (rcEnvFile ctx path) Just (Map.lookup (samePath path) (sFiles s))
    case contents of
        Just c -> do
            let !bs = stringToBytes c
            writeSTRef (rcState ctx) s{sPathRev = [], sPathLen = 0, sLoaded = bs}
            pure (MInt64 (fromIntegral (BS.length bs)))
        Nothing -> do
            writeSTRef (rcState ctx) s{sPathRev = [], sPathLen = 0, sLoaded = BS.empty}
            pure (MInt64 (-1))

ioFileByte :: RunCtx s -> MirValue -> ST s (Result MirValue String)
ioFileByte ctx v = case v of
    MInt64 i -> do
        s <- readSTRef (rcState ctx)
        let bs = sLoaded s
        if i >= 0 && i < fromIntegral (BS.length bs)
            then pure (Ok (MInt64 (fromIntegral (BS.index bs (fromIntegral i)))))
            else pure (Ok (MInt64 (-1)))
    MBigInt _ -> pure (Ok (MInt64 (-1)))
    _ -> pure (Error "An Int was expected")

ioStoreByte :: RunCtx s -> MirValue -> ST s (Result MirValue String)
ioStoreByte ctx v = case v of
    MInt64 b -> do
        s <- readSTRef (rcState ctx)
        let !c = chr (fromIntegral (b .&. 0xFF))
            !len' = sStoreLen s + 1
        writeSTRef (rcState ctx) s{sStoreRev = c : sStoreRev s, sStoreLen = len'}
        pure (Ok (MInt64 (fromIntegral len')))
    MBigInt b -> do
        s <- readSTRef (rcState ctx)
        let !c = chr (fromInteger (b `mod` 256))
            !len' = sStoreLen s + 1
        writeSTRef (rcState ctx) s{sStoreRev = c : sStoreRev s, sStoreLen = len'}
        pure (Ok (MInt64 (fromIntegral len')))
    _ -> pure (Error "An Int was expected")

ioFileStore :: RunCtx s -> ST s MirValue
ioFileStore ctx = do
    s <- readSTRef (rcState ctx)
    let path = builtPath s
    if null path
        then do
            writeSTRef (rcState ctx) s{sPathRev = [], sPathLen = 0, sStoreRev = [], sStoreLen = 0}
            pure (MInt64 (-1))
        else do
            let !key = samePath path
                !content = reverse (sStoreRev s)
                !orderRev' = if Set.member key (sOrderSet s) then sOrderRev s else (key, path) : sOrderRev s
                !orderSet' = Set.insert key (sOrderSet s)
            writeSTRef
                (rcState ctx)
                s
                    { sPathRev = []
                    , sPathLen = 0
                    , sStoreRev = []
                    , sStoreLen = 0
                    , sFiles = Map.insert key content (sFiles s)
                    , sOrderRev = orderRev'
                    , sOrderSet = orderSet'
                    }
            pure (MInt64 0)

ioReadByte :: RunCtx s -> ST s MirValue
ioReadByte ctx = do
    s <- readSTRef (rcState ctx)
    case sInput s of
        [] -> pure (MInt64 (-1))
        c : rest -> do
            writeSTRef (rcState ctx) s{sInput = rest}
            pure (MInt64 (fromIntegral (fromEnum c .&. 0xFF)))

ioWriteByte :: RunCtx s -> MirValue -> ST s (Result () String)
ioWriteByte ctx v = case v of
    MInt64 b -> do
        let !c = chr (fromIntegral (b .&. 0xFF))
        modifySTRef' (rcState ctx) (\s -> s{sStdoutRev = c : sStdoutRev s})
        pure (Ok ())
    MBigInt b -> do
        let !c = chr (fromInteger (b `mod` 256))
        modifySTRef' (rcState ctx) (\s -> s{sStdoutRev = c : sStdoutRev s})
        pure (Ok ())
    _ -> pure (Error "writeByte takes an Int")

ioWriteError :: RunCtx s -> MirValue -> ST s (Result () String)
ioWriteError ctx v = case v of
    MInt64 b -> do
        let !c = chr (fromIntegral (b .&. 0xFF))
        modifySTRef' (rcState ctx) (\s -> s{sStderrRev = c : sStderrRev s})
        pure (Ok ())
    MBigInt b -> do
        let !c = chr (fromInteger (b `mod` 256))
        modifySTRef' (rcState ctx) (\s -> s{sStderrRev = c : sStderrRev s})
        pure (Ok ())
    _ -> pure (Error "writeError takes an Int")

-- =========================================================================
-- Execution engine
-- =========================================================================

runCompiledFn :: RunCtx s -> CompiledFn -> [MirValue] -> IntMap MirValue -> ST s (Result (Maybe MirValue, Frame s) String)
runCompiledFn ctx fn args extra
    | length args /= cfParamCount fn =
        pure (Error ("Function expected " ++ show (cfParamCount fn) ++ " arguments, got " ++ show (length args)))
    | otherwise = do
        fr0 <- newFrame (cfFrameSize fn) extra
        fr1 <- writeParams fr0 (cfParams fn) args
        runBlock ctx fn 0 fr1
  where
    writeParams !fr [] _ = pure fr
    writeParams !fr _ [] = pure fr
    writeParams !fr (p : ps) (v : vs) = do
        fr' <- writeLocal fr p v
        writeParams fr' ps vs

lookupBlock :: CompiledFn -> Int -> Maybe CompiledBlock
lookupBlock fn !b
    | b >= 0 && b < cfBlockArrLen fn = smallArrIndex (cfBlockArr fn) b
    | otherwise = IntMap.lookup b (cfBlockExtra fn)
{-# INLINE lookupBlock #-}

runBlock :: RunCtx s -> CompiledFn -> Int -> Frame s -> ST s (Result (Maybe MirValue, Frame s) String)
runBlock ctx fn !blkId !frame =
    case lookupBlock fn blkId of
        Nothing -> pure (Error ("Jump to a block that does not exist: " ++ show (BlockId blkId)))
        Just (CompiledBlock stmts term) -> runStmts frame stmts term
  where
    runStmts !fr [] !term = runTerm fr term
    runStmts !fr (stmt : rest) !term = case stmt of
        CAssign d rv -> do
            r <- evalRvalue fr rv
            case r of
                Error e -> pure (Error e)
                Ok !v -> do
                    fr' <- writeLocal fr d v
                    runStmts fr' rest term
        CAssignRef root steps rv -> do
            r <- evalRvalue fr rv
            case r of
                Error e -> pure (Error e)
                Ok !v -> do
                    rSteps <- evalRefSteps fr steps
                    case rSteps of
                        Error e -> pure (Error e)
                        Ok evalSteps -> do
                            rFr <- writePlace fr root evalSteps v
                            case rFr of
                                Error e -> pure (Error e)
                                Ok fr' -> runStmts fr' rest term
        CListMutation root steps op operands -> do
            rSteps <- evalRefSteps fr steps
            case rSteps of
                Error e -> pure (Error e)
                Ok path -> do
                    old <- readPlace fr root path
                    args <- evalListOperands fr op 1 operands
                    case old `bindResult` (\v -> args `bindResult` \os -> listOp op (v : os)) of
                        Error e -> pure (Error e)
                        Ok !v -> do
                            updated <- writePlace fr root path v
                            case updated of
                                Error e -> pure (Error e)
                                Ok fr' -> runStmts fr' rest term
        CPathByte d o -> do
            r <- evalOp fr o
            case r of
                Error e -> pure (Error e)
                Ok v -> do
                    rn <- ioPathByte ctx v
                    case rn of
                        Error e -> pure (Error e)
                        Ok n -> writeLocal fr d n >>= \fr' -> runStmts fr' rest term
        CFileLoad d -> do
            n <- ioFileLoad ctx
            fr' <- writeLocal fr d n
            runStmts fr' rest term
        CFileByte d o -> do
            r <- evalOp fr o
            case r of
                Error e -> pure (Error e)
                Ok v -> do
                    rn <- ioFileByte ctx v
                    case rn of
                        Error e -> pure (Error e)
                        Ok n -> writeLocal fr d n >>= \fr' -> runStmts fr' rest term
        CStoreByte d o -> do
            r <- evalOp fr o
            case r of
                Error e -> pure (Error e)
                Ok v -> do
                    rn <- ioStoreByte ctx v
                    case rn of
                        Error e -> pure (Error e)
                        Ok n -> writeLocal fr d n >>= \fr' -> runStmts fr' rest term
        CFileStore d -> do
            n <- ioFileStore ctx
            fr' <- writeLocal fr d n
            runStmts fr' rest term
        CArgCount d -> do
            fr' <- writeLocal fr d (MInt64 (fromIntegral (rcArgCount ctx)))
            runStmts fr' rest term
        CArgByte d io jo -> do
            ri <- evalOp fr io
            case ri of
                Error e -> pure (Error e)
                Ok iv -> do
                    rj <- evalOp fr jo
                    case rj of
                        Error e -> pure (Error e)
                        Ok jv -> do
                            let !byte = case (iv, jv) of
                                    (MInt64 a, MInt64 b)
                                        | a >= 0 && a < fromIntegral (rcArgCount ctx) ->
                                            let bs = smallArrIndex (rcArgs ctx) (fromIntegral a)
                                             in if b >= 0 && b < fromIntegral (BS.length bs)
                                                    then MInt64 (fromIntegral (BS.index bs (fromIntegral b)))
                                                    else MInt64 (-1)
                                    _ -> MInt64 (-1)
                            fr' <- writeLocal fr d byte
                            runStmts fr' rest term
        CReadByte d -> do
            b <- ioReadByte ctx
            fr' <- writeLocal fr d b
            runStmts fr' rest term
        CWriteByte d o -> do
            rv <- evalOp fr o
            case rv of
                Error e -> pure (Error e)
                Ok v -> do
                    rw <- ioWriteByte ctx v
                    case rw of
                        Error e -> pure (Error e)
                        Ok () -> writeLocal fr d v >>= \fr' -> runStmts fr' rest term
        CWriteError d o -> do
            rv <- evalOp fr o
            case rv of
                Error e -> pure (Error e)
                Ok v -> do
                    rw <- ioWriteError ctx v
                    case rw of
                        Error e -> pure (Error e)
                        Ok () -> writeLocal fr d v >>= \fr' -> runStmts fr' rest term
        CMemOp d op os -> do
            rArgs <- evalOps fr os
            case rArgs of
                Error e -> pure (Error e)
                Ok vs -> do
                    rVal <- runMemoryOp ctx op vs
                    case rVal of
                        Error e -> pure (Error e)
                        Ok v -> writeLocal fr d v >>= \fr' -> runStmts fr' rest term

    runTerm !fr term = case term of
        CGoto next -> runBlock ctx fn next fr
        CSwitchBool test yes no -> do
            rv <- evalOp fr test
            case rv of
                Error e -> pure (Error e)
                Ok (MBool True) -> runBlock ctx fn yes fr
                Ok (MBool False) -> runBlock ctx fn no fr
                Ok _ -> pure (Error "Condition must be a boolean")
        CReturn -> do
            mret <- lookupFrame fr 0
            pure (Ok (mret, fr))
        CUnreachable -> pure (Error "Function did not return a value")
        CExternCall extName args -> do
            rArgs <- evalOps fr args
            case rArgs of
                Error e -> pure (Error e)
                Ok _ -> pure (Error ("The extern function " ++ extName ++ " is a function of C, which only native code can call"))
        CUnknownCall fnName args -> do
            rArgs <- evalOps fr args
            case rArgs of
                Error e -> pure (Error e)
                Ok _ -> pure (Error ("Call of a function that does not exist: " ++ fnName))
        CDirectCall callee args lentFlags anyLent mutWB dest next -> do
            rArgs <- evalOps fr args
            case rArgs of
                Error e -> pure (Error e)
                Ok argValues ->
                    if not (rcHasRefs ctx)
                        then do
                            rc <- callCompiled ctx callee argValues IntMap.empty
                            case rc of
                                Error e -> pure (Error e)
                                Ok (result, _) -> do
                                    fr' <- writeLocal fr dest result
                                    runBlock ctx fn next fr'
                        else do
                            rRes <- if anyLent then resolveLentArgs fr lentFlags argValues else pure (Ok argValues)
                            case rRes of
                                Error e -> pure (Error e)
                                Ok resolved -> do
                                    s0 <- readSTRef (rcState ctx)
                                    let !hasArgRefs = any hasRef resolved
                                        !hasHeapRefs0 = not (IntSet.null (sRefAllocations s0))
                                    if not hasArgRefs && not hasHeapRefs0
                                        then do
                                            rc <- callCompiled ctx callee resolved IntMap.empty
                                            case rc of
                                                Error e -> pure (Error e)
                                                Ok (result, calleeFrame) -> do
                                                    s1 <- readSTRef (rcState ctx)
                                                    let !hasHeapRefs1 = not (IntSet.null (sRefAllocations s1))
                                                    if not (hasRef result) && null mutWB && not hasHeapRefs1
                                                        then do
                                                            fr' <- writeLocal fr dest result
                                                            runBlock ctx fn next fr'
                                                        else finishDirectCall fr callee args mutWB dest next result calleeFrame IntMap.empty
                                        else slowDirectCall fr callee args mutWB dest next resolved
        CIndirectCall calleeOp args dest next -> do
            rCallee <- evalOp fr calleeOp
            case rCallee of
                Error e -> pure (Error e)
                Ok calleeVal -> case calleeVal of
                    MRef (Local root) steps -> do
                        rResolved <- resolveRef fr calleeVal
                        case rResolved of
                            Error e -> pure (Error e)
                            Ok (MClosure name capture) -> do
                                case Map.lookup name (cpFunctions (rcProgram ctx)) of
                                    Nothing -> pure (Error "Unknown boxed closure thunk")
                                    Just fn' -> case cfParams fn' of
                                        [] -> pure (Error "A boxed closure thunk has no receiver")
                                        receiver : _ -> do
                                            rArgs <- evalAndResolveAll fr args
                                            case rArgs of
                                                Error e -> pure (Error e)
                                                Ok argVals -> do
                                                    rc <- callCompiled ctx fn' (capture : argVals) IntMap.empty
                                                    case rc of
                                                        Error e -> pure (Error e)
                                                        Ok (result, returned) -> do
                                                            rFr <-
                                                                if IntSet.member receiver (cfMutBorrowed fn')
                                                                    then do
                                                                        mFinal <- lookupFrame returned receiver
                                                                        case mFinal of
                                                                            Nothing -> pure (Error "A boxed closure thunk lost its receiver")
                                                                            Just final -> writePlace fr root steps (MClosure name final)
                                                                    else pure (Ok fr)
                                                            case rFr of
                                                                Error e -> pure (Error e)
                                                                Ok fr' -> do
                                                                    fr'' <- writeLocal fr' dest result
                                                                    runBlock ctx fn next fr''
                            Ok _ -> indirectOrdinaryCall fr calleeVal args dest next
                    MClosure{} -> pure (Error "A boxed closure call must borrow its receiver")
                    _ -> indirectOrdinaryCall fr calleeVal args dest next

    finishDirectCall !fr callee args mutWB !dest !next !result calleeFrame invSynth = do
        !result2 <- outgoingVal callee calleeFrame args fr invSynth result
        !mutVals <- mapM (\(argL, paramL) -> do
            mv <- lookupFrame calleeFrame paramL
            v' <- outgoingVal callee calleeFrame args fr invSynth (maybe MEmpty id mv)
            pure (argL, v')) mutWB
        rewriteHeapRefs ctx (outgoingVal callee calleeFrame args fr invSynth)
        rFr <- writeBackPairs fr mutVals
        case rFr of
            Error e -> pure (Error e)
            Ok fr' -> do
                fr'' <- writeLocal fr' dest result2
                runBlock ctx fn next fr''

    slowDirectCall !fr callee args mutWB !dest !next resolved = do
        heapVals <- heapRefValues ctx
        normArgs <- mapM (normaliseRefs fr) resolved
        normHeap <- mapM (normaliseRefs fr) heapVals
        synthRoots <- refRootClosure fr (normArgs ++ normHeap)
        let synthPairs = zip synthRoots [1000000 ..]
            synthMap = IntMap.fromList synthPairs
            invSynth = IntMap.fromList [(s, r) | (r, s) <- synthPairs]
            calleeArgs = map (rewriteRefRoots synthMap) normArgs
        synthFrame <- buildSynthFrame fr synthMap synthPairs
        rewriteHeapRefs ctx (\v -> rewriteRefRoots synthMap <$> normaliseRefs fr v)
        rc <- callCompiled ctx callee calleeArgs synthFrame
        case rc of
            Error e -> pure (Error e)
            Ok (result, calleeFrame) -> do
                let out = outgoingVal callee calleeFrame args fr invSynth
                !result2 <- out result
                !mutVals <- mapM (\(argL, paramL) -> do
                    mv <- lookupFrame calleeFrame paramL
                    v' <- out (maybe MEmpty id mv)
                    pure (argL, v')) mutWB
                !synthVals <- mapM (\(root, synth) -> do
                    mv <- lookupFrame calleeFrame synth
                    case mv of
                        Nothing -> pure (root, Nothing)
                        Just v -> do
                            v' <- out v
                            pure (root, Just v')) synthPairs
                rewriteHeapRefs ctx out
                rFr1 <- writeSynthPairs fr synthVals
                case rFr1 of
                    Error e -> pure (Error e)
                    Ok fr1 -> do
                        rFr2 <- writeBackPairs fr1 mutVals
                        case rFr2 of
                            Error e -> pure (Error e)
                            Ok fr2 -> do
                                fr3 <- writeLocal fr2 dest result2
                                runBlock ctx fn next fr3

    indirectOrdinaryCall !fr calleeVal args !dest !next = do
        rArgs <- evalOps fr args
        case rArgs of
            Error e -> pure (Error e)
            Ok argValues -> case calleeVal of
                MFn name
                    | take 7 name == "extern " ->
                        pure (Error ("The extern function " ++ drop 7 name ++ " is a function of C, which only native code can call"))
                    | Just callee <- Map.lookup name (cpFunctions (rcProgram ctx)) ->
                        let lentFlags = take (length argValues) (cfParamLent callee ++ repeat True)
                            mutWB =
                                if length args == cfParamCount callee
                                    then [(argL, paramL) | (i, paramL) <- cfMutParams callee, CLocal argL <- [args !! i]]
                                    else []
                         in if not (rcHasRefs ctx)
                                then do
                                    rc <- callCompiled ctx callee argValues IntMap.empty
                                    case rc of
                                        Error e -> pure (Error e)
                                        Ok (result, _) -> writeLocal fr dest result >>= \fr' -> runBlock ctx fn next fr'
                                else do
                                    rRes <- resolveLentArgs fr lentFlags argValues
                                    case rRes of
                                        Error e -> pure (Error e)
                                        Ok resolved -> do
                                            s0 <- readSTRef (rcState ctx)
                                            if not (any hasRef resolved) && IntSet.null (sRefAllocations s0)
                                                then do
                                                    rc <- callCompiled ctx callee resolved IntMap.empty
                                                    case rc of
                                                        Error e -> pure (Error e)
                                                        Ok (result, calleeFrame) -> do
                                                            s1 <- readSTRef (rcState ctx)
                                                            if not (hasRef result) && null mutWB && IntSet.null (sRefAllocations s1)
                                                                then writeLocal fr dest result >>= \fr' -> runBlock ctx fn next fr'
                                                                else finishDirectCall fr callee args mutWB dest next result calleeFrame IntMap.empty
                                                else slowDirectCall fr callee args mutWB dest next resolved
                    | otherwise -> pure (Error ("Call of a function that does not exist: " ++ name))
                _ -> pure (Error "Object being called must be a function")

callCompiled :: RunCtx s -> CompiledFn -> [MirValue] -> IntMap MirValue -> ST s (Result (MirValue, Frame s) String)
callCompiled ctx callee args extra = do
    r <- runCompiledFn ctx callee args extra
    case r of
        Error e -> pure (Error e)
        Ok (Nothing, _) -> pure (Error "Function did not return a value")
        Ok (Just v, fr) -> pure (Ok (v, fr))
{-# INLINE callCompiled #-}

resolveLentArgs :: Frame s -> [Bool] -> [MirValue] -> ST s (Result [MirValue] String)
resolveLentArgs _ _ [] = pure (Ok [])
resolveLentArgs _ [] vs = pure (Ok vs)
resolveLentArgs fr (isLent : ls) (v : vs) = do
    rv <- if isLent then resolveRef fr v else pure (Ok v)
    case rv of
        Error e -> pure (Error e)
        Ok v' -> do
            rvs <- resolveLentArgs fr ls vs
            case rvs of
                Error e -> pure (Error e)
                Ok vs' -> pure (Ok (v' : vs'))

evalAndResolveAll :: Frame s -> [COp] -> ST s (Result [MirValue] String)
evalAndResolveAll _ [] = pure (Ok [])
evalAndResolveAll fr (o : os) = do
    rv <- evalOp fr o
    case rv of
        Error e -> pure (Error e)
        Ok v -> do
            rv' <- resolveRef fr v
            case rv' of
                Error e -> pure (Error e)
                Ok v' -> do
                    rvs <- evalAndResolveAll fr os
                    case rvs of
                        Error e -> pure (Error e)
                        Ok vs -> pure (Ok (v' : vs))

-- =========================================================================
-- Reference helpers
-- =========================================================================

resolveRef :: Frame s -> MirValue -> ST s (Result MirValue String)
resolveRef fr (MRef (Local l) steps) = readPlace fr l steps
resolveRef _ v = pure (Ok v)
{-# INLINE resolveRef #-}

readPlace :: Frame s -> Int -> [EvalStep] -> ST s (Result MirValue String)
readPlace fr !l steps = do
    rb <- readLocal fr l
    case rb of
        Error e -> pure (Error e)
        Ok base -> readSteps base steps
  where
    readSteps (MRef (Local l') steps') rest = readPlace fr l' (steps' ++ rest)
    readSteps v [] = pure (Ok v)
    readSteps (MRecord _ sc vals) (EvalField field : rest) = case schemaFieldIndex sc field of
        Nothing -> pure (Error ("A reference is to a field that is not there: " ++ field))
        Just idx -> readSteps (smallArrIndex vals idx) rest
    readSteps (MRecordList _ _ fields) (EvalField field : rest) = case lookupFast field fields of
        Nothing -> pure (Error ("A reference is to a field that is not there: " ++ field))
        Just v -> readSteps v rest
    readSteps (MSequence _ xs) (EvalIndex i : rest)
        | i >= 0 && i < toInteger (Seq.length xs) = readSteps (Seq.index xs (fromInteger i)) rest
        | otherwise = pure (Error "A reference is to an index that is not there")
    readSteps _ _ = pure (Error "A reference is to a place that is not there")

writePlace :: Frame s -> Int -> [EvalStep] -> MirValue -> ST s (Result (Frame s) String)
writePlace fr !l steps !value = do
    rb <- readLocal fr l
    case rb of
        Error e -> pure (Error e)
        Ok (MRef (Local l') steps') -> writePlace fr l' (steps' ++ steps) value
        Ok base -> case setSteps base steps value of
            Error e -> pure (Error e)
            Ok !newVal -> Ok <$> writeLocal fr l newVal
  where
    setSteps _ [] new = Ok new
    setSteps (MRecord oldHasRef sc vals) (EvalField field : rest) new = case schemaFieldIndex sc field of
        Nothing -> Error ("A reference is to a field that is not there: " ++ field)
        Just idx -> case setSteps (smallArrIndex vals idx) rest new of
            Error e -> Error e
            Ok !changed ->
                let !vals' = smallArrUpdate vals idx changed
                    !r' = if oldHasRef then smallArrAny hasRef vals' else hasRef changed
                 in Ok (MRecord r' sc vals')
    setSteps (MRecordList oldHasRef name fields) (EvalField field : rest) new = case lookupFast field fields of
        Nothing -> Error ("A reference is to a field that is not there: " ++ field)
        Just old -> case setSteps old rest new of
            Error e -> Error e
            Ok !changed ->
                let fields' = [(f, if fastStrEq f field then changed else v) | (f, v) <- fields]
                    !r' = if oldHasRef then any (hasRef . snd) fields' else hasRef changed
                 in Ok (MRecordList r' name fields')
    setSteps (MSequence oldHasRef xs) (EvalIndex i : rest) new
        | i >= 0 && i < toInteger (Seq.length xs) =
            let !idx = fromInteger i
             in case setSteps (Seq.index xs idx) rest new of
                    Error e -> Error e
                    Ok !changed ->
                        let !xs' = Seq.update idx changed xs
                            !r' = oldHasRef || hasRef changed
                         in Ok (MSequence r' xs')
        | otherwise = Error "A reference is to an index that is not there"
    setSteps _ _ _ = Error "A reference is to a place that is not there"

normaliseRefs :: Frame s -> MirValue -> ST s MirValue
normaliseRefs fr value
    | not (hasRef value) = pure value
    | otherwise = case value of
        MRef (Local l) steps -> do
            mv <- lookupFrame fr l
            case mv of
                Just (MRef l2 steps2) -> normaliseRefs fr (MRef l2 (steps2 ++ steps))
                _ -> pure value
        MRecord _ sc vals -> do
            vals' <- smallArrMapST (normaliseRefs fr) vals
            pure (MRecord (smallArrAny hasRef vals') sc vals')
        MRecordList _ name fields -> do
            fields' <- mapM (\(f, v) -> (\v' -> (f, v')) <$> normaliseRefs fr v) fields
            pure (MRecordList (any (hasRef . snd) fields') name fields')
        MSequence _ values -> do
            values' <- traverse (normaliseRefs fr) values
            pure (MSequence (any hasRef values') values')
        _ -> pure value

refRoots :: MirValue -> [Int]
refRoots value
    | not (hasRef value) = []
    | otherwise = case value of
        MRef (Local l) _ -> [l]
        MRecord _ _ vals -> concatMap refRoots (smallArrToList vals)
        MRecordList _ _ fields -> concatMap (refRoots . snd) fields
        MSequence _ values -> foldMap refRoots values
        _ -> []

refRootClosure :: Frame s -> [MirValue] -> ST s [Int]
refRootClosure fr args = go IntSet.empty [] (concatMap refRoots args)
  where
    go !_ seenRev [] = pure (reverse seenRev)
    go !seenSet seenRev (r : rest)
        | IntSet.member r seenSet = go seenSet seenRev rest
        | otherwise = do
            mv <- lookupFrame fr r
            more <- case mv of
                Nothing -> pure []
                Just v -> refRoots <$> normaliseRefs fr v
            go (IntSet.insert r seenSet) (r : seenRev) (rest ++ more)

rewriteRefRoots :: IntMap Int -> MirValue -> MirValue
rewriteRefRoots m value
    | IntMap.null m || not (hasRef value) = value
    | otherwise = case value of
        MRef (Local l) steps -> MRef (Local (IntMap.findWithDefault l l m)) steps
        MRecord r sc vals -> MRecord r sc (runST (smallArrMapST (pure . rewriteRefRoots m) vals))
        MRecordList r name fields -> MRecordList r name [(f, rewriteRefRoots m v) | (f, v) <- fields]
        MSequence r values -> MSequence r (fmap (rewriteRefRoots m) values)
        _ -> value

rebaseRefs :: CompiledFn -> Frame s -> [COp] -> Frame s -> MirValue -> ST s MirValue
rebaseRefs callee calleeFrame args callerFrame value
    | not (hasRef value) = pure value
    | otherwise = case value of
        MRef (Local l) steps -> placeOf l steps
        MRecord _ sc vals -> do
            vals' <- smallArrMapST (rebaseRefs callee calleeFrame args callerFrame) vals
            pure (MRecord (smallArrAny hasRef vals') sc vals')
        MRecordList _ name fields -> do
            fields' <- mapM (\(f, v) -> (\v' -> (f, v')) <$> rebaseRefs callee calleeFrame args callerFrame v) fields
            pure (MRecordList (any (hasRef . snd) fields') name fields')
        MSequence _ values -> do
            values' <- traverse (rebaseRefs callee calleeFrame args callerFrame) values
            pure (MSequence (any hasRef values') values')
        _ -> pure value
  where
    placeOf !l steps = do
        mv <- lookupFrame calleeFrame l
        case mv of
            Just (MRef (Local l2) steps2) -> placeOf l2 (steps2 ++ steps)
            _ -> case IntMap.lookup l (cfParamIndex callee) of
                Just i | i < length args -> case args !! i of
                    CLocal cl -> do
                        cmv <- lookupFrame callerFrame cl
                        case cmv of
                            Just (MRef rl rs) -> pure (MRef rl (rs ++ steps))
                            _ -> pure (MRef (Local cl) steps)
                    CConst _ -> pure value
                _ -> pure value

outgoingVal :: CompiledFn -> Frame s -> [COp] -> Frame s -> IntMap Int -> MirValue -> ST s MirValue
outgoingVal callee calleeFrame args callerFrame invSynth v
    | not (hasRef v) = pure v
    | otherwise = rewriteRefRoots invSynth <$> rebaseRefs callee calleeFrame args callerFrame v
{-# INLINE outgoingVal #-}

buildSynthFrame :: Frame s -> IntMap Int -> [(Int, Int)] -> ST s (IntMap MirValue)
buildSynthFrame fr synthMap = foldM_ IntMap.empty
  where
    foldM_ !acc [] = pure acc
    foldM_ !acc ((root, synth) : rest) = do
        mv <- lookupFrame fr root
        case mv of
            Nothing -> foldM_ acc rest
            Just v -> do
                v' <- normaliseRefs fr v
                foldM_ (IntMap.insert synth (rewriteRefRoots synthMap v') acc) rest

heapRefValues :: RunCtx s -> ST s [MirValue]
heapRefValues ctx = do
    s <- readSTRef (rcState ctx)
    if IntSet.null (sRefAllocations s)
        then pure []
        else pure [v | k <- IntSet.toList (sRefAllocations s), Just a <- [IntMap.lookup k (sHeap s)], v <- IntMap.elems (allocSlots a)]

rewriteHeapRefs :: RunCtx s -> (MirValue -> ST s MirValue) -> ST s ()
rewriteHeapRefs ctx f = do
    s <- readSTRef (rcState ctx)
    if IntSet.null (sRefAllocations s)
        then pure ()
        else do
            heap' <- foldlStep (sHeap s) (IntSet.toList (sRefAllocations s))
            writeSTRef (rcState ctx) s{sHeap = heap'}
  where
    foldlStep !heap [] = pure heap
    foldlStep !heap (k : ks) = case IntMap.lookup k heap of
        Nothing -> foldlStep heap ks
        Just a -> do
            slots' <- mapAsc (IntMap.toAscList (allocSlots a))
            foldlStep (IntMap.insert k a{allocSlots = IntMap.fromDistinctAscList slots'} heap) ks
    mapAsc [] = pure []
    mapAsc ((i, v) : rest) = do
        !v' <- f v
        rest' <- mapAsc rest
        pure ((i, v') : rest')

writeSynthPairs :: Frame s -> [(Int, Maybe MirValue)] -> ST s (Result (Frame s) String)
writeSynthPairs !fr [] = pure (Ok fr)
writeSynthPairs !fr ((_, Nothing) : rest) = writeSynthPairs fr rest
writeSynthPairs !fr ((root, Just v) : rest) = do
    r <- writePlace fr root [] v
    case r of
        Error e -> pure (Error e)
        Ok fr' -> writeSynthPairs fr' rest

writeBackPairs :: Frame s -> [(Int, MirValue)] -> ST s (Result (Frame s) String)
writeBackPairs !fr [] = pure (Ok fr)
writeBackPairs !fr ((argL, v) : rest) = do
    mv <- lookupFrame fr argL
    r <- case mv of
        Just (MRef (Local root) steps) -> writePlace fr root steps v
        _ -> writePlace fr argL [] v
    case r of
        Error e -> pure (Error e)
        Ok fr' -> writeBackPairs fr' rest

-- =========================================================================
-- Rvalue, Binary, ListOp evaluation
-- =========================================================================

evalRefSteps :: Frame s -> [CRefStep] -> ST s (Result [EvalStep] String)
evalRefSteps _ [] = pure (Ok [])
evalRefSteps fr (s : ss) = do
    rs <- case s of
        CRefField f -> pure (Ok (EvalField f))
        CRefIndex o -> do
            rv <- evalOp fr o
            case rv of
                Error e -> pure (Error e)
                Ok (MInt i) -> pure (Ok (EvalIndex i))
                Ok _ -> pure (Error "The index of a borrowed place is not an Int")
    case rs of
        Error e -> pure (Error e)
        Ok step -> do
            rss <- evalRefSteps fr ss
            case rss of
                Error e -> pure (Error e)
                Ok steps -> pure (Ok (step : steps))

evalRvalue :: Frame s -> CRvalue -> ST s (Result MirValue String)
evalRvalue fr rv = case rv of
    CUse o -> evalOp fr o
    CBorrow root steps -> do
        rs <- evalRefSteps fr steps
        pure (mapResult (MRef (Local root)) rs)
    CDeref o -> do
        v <- evalOpRaw fr o
        case v of
            MUndef -> pure (Error (missingOperand o))
            _ -> resolveRef fr v
    CBinaryOp op a b -> do
        x <- evalOpRaw fr a
        case x of
            MUndef -> pure (Error (missingOperand a))
            _ -> do
                y <- evalOpRaw fr b
                case y of
                    MUndef -> pure (Error (missingOperand b))
                    _ -> pure (binary op x y)
    CListLen o -> do
        v0 <- evalOpRaw fr o
        case v0 of
            MUndef -> pure (Error (missingOperand o))
            _ -> do
                rv1 <- resolveRef fr v0
                pure $ case rv1 of
                    Error e -> Error e
                    Ok (MSequence _ l) -> Ok (mkInt64 (fromIntegral (Seq.length l)))
                    Ok _ -> Error (show Length ++ " is not defined for these values")
    CListFirst o -> do
        v0 <- evalOpRaw fr o
        case v0 of
            MUndef -> pure (Error (missingOperand o))
            _ -> do
                rv1 <- resolveRef fr v0
                pure $ case rv1 of
                    Error e -> Error e
                    Ok (MSequence _ l) -> case Seq.viewl l of
                        EmptyL -> Error "First requires a non-empty list"
                        x :< _ -> Ok x
                    Ok _ -> Error (show First ++ " is not defined for these values")
    CListLast o -> do
        v0 <- evalOpRaw fr o
        case v0 of
            MUndef -> pure (Error (missingOperand o))
            _ -> do
                rv1 <- resolveRef fr v0
                pure $ case rv1 of
                    Error e -> Error e
                    Ok (MSequence _ l) -> case Seq.viewr l of
                        EmptyR -> Error "Last requires a non-empty list"
                        _ :> x -> Ok x
                    Ok _ -> Error (show Last ++ " is not defined for these values")
    CListGet lo io -> do
        l0 <- evalOpRaw fr lo
        case l0 of
            MUndef -> pure (Error (missingOperand lo))
            _ -> do
                rl1 <- resolveRef fr l0
                case rl1 of
                    Error e -> pure (Error e)
                    Ok l1 -> do
                        i0 <- evalOpRaw fr io
                        case i0 of
                            MUndef -> pure (Error (missingOperand io))
                            _ -> do
                                ri1 <- resolveRef fr i0
                                pure $ case (l1, ri1) of
                                    (_, Error e) -> Error e
                                    (MSequence _ l, Ok (MInt64 i))
                                        | i < 0 || i >= fromIntegral (Seq.length l) -> Error "Get index out of range"
                                        | otherwise -> Ok (Seq.index l (fromIntegral i))
                                    (MSequence _ _, Ok (MBigInt _)) -> Error "Get index out of range"
                                    _ -> Error (show Get ++ " is not defined for these values")
    CListPush lo xo -> do
        l0 <- evalOpRaw fr lo
        case l0 of
            MUndef -> pure (Error (missingOperand lo))
            _ -> do
                rl1 <- resolveRef fr l0
                case rl1 of
                    Error e -> pure (Error e)
                    Ok l1 -> do
                        x <- evalOpRaw fr xo
                        pure $ case (l1, x) of
                            (_, MUndef) -> Error (missingOperand xo)
                            (MSequence hr l, _) ->
                                let !hr' = hr || hasRef x
                                 in Ok (MSequence hr' (l |> x))
                            _ -> Error (show Push ++ " is not defined for these values")
    CListPop lo -> do
        l0 <- evalOpRaw fr lo
        case l0 of
            MUndef -> pure (Error (missingOperand lo))
            _ -> do
                rl1 <- resolveRef fr l0
                pure $ case rl1 of
                    Error e -> Error e
                    Ok (MSequence hr l) -> case Seq.viewr l of
                        EmptyR -> Error "Pop requires a non-empty list"
                        rest :> _ ->
                            let !hr' = hr && any hasRef rest
                             in Ok (MSequence hr' rest)
                    Ok _ -> Error (show Pop ++ " is not defined for these values")
    CListSet lo io xo -> do
        l0 <- evalOpRaw fr lo
        case l0 of
            MUndef -> pure (Error (missingOperand lo))
            _ -> do
                rl1 <- resolveRef fr l0
                case rl1 of
                    Error e -> pure (Error e)
                    Ok l1 -> do
                        i0 <- evalOpRaw fr io
                        case i0 of
                            MUndef -> pure (Error (missingOperand io))
                            _ -> do
                                ri1 <- resolveRef fr i0
                                case ri1 of
                                    Error e -> pure (Error e)
                                    Ok i1 -> do
                                        x <- evalOpRaw fr xo
                                        pure $ case (l1, i1, x) of
                                            (_, _, MUndef) -> Error (missingOperand xo)
                                            (MSequence hr l, MInt64 i, _)
                                                | i < 0 || i >= fromIntegral (Seq.length l) -> Error "Set index out of range"
                                                | otherwise ->
                                                    let !hr' = hr || hasRef x
                                                     in Ok (MSequence hr' (Seq.update (fromIntegral i) x l))
                                            (MSequence _ _, MBigInt _, _) -> Error "Set index out of range"
                                            _ -> Error (show Set ++ " is not defined for these values")
    CListOp op os -> do
        rArgs <- evalListOperands fr op 0 os
        pure (rArgs `bindResult` listOp op)
    CMakeList os -> do
        rVals <- evalOps fr os
        pure $ case rVals of
            Error e -> Error e
            Ok vs -> Ok (MSequence (any hasRef vs) (Seq.fromList vs))
    CPackClosure o thunk -> do
        v <- evalOpRaw fr o
        pure $ case v of
            MUndef -> Error (missingOperand o)
            _ -> Ok (MClosure thunk v)
    CMakeData sc os -> do
        let !n = rsSize sc
        marr <- newSmallMutArr n MUndef
        fillRecord marr 0 False os
      where
        fillRecord marr !i !hr [] = do
            arr <- unsafeFreezeSmallMutArr marr
            pure (Ok (MRecord hr sc arr))
        fillRecord marr !i !hr (o : rest) = do
            !v <- evalOpRaw fr o
            case v of
                MUndef -> pure (Error (missingOperand o))
                _ -> do
                    writeSmallMutArr marr i v
                    fillRecord marr (i + 1) (hr || hasRef v) rest
    CReadField o origName plainName field hint isLenOrCap -> do
        v <- evalOpRaw fr o
        pure $ case v of
            MUndef -> Error (missingOperand o)
            MRecord _ sc vals ->
                case hint of
                    Just (expectedSc, idx)
                        | sameSchema sc expectedSc -> Ok (smallArrIndex vals idx)
                    _
                        | not (fastStrEq (rsName sc) plainName) ->
                            Error ("Expected a " ++ origName ++ " but got a " ++ rsName sc)
                        | otherwise -> case schemaFieldIndex sc field of
                            Just idx -> Ok (smallArrIndex vals idx)
                            Nothing -> Error ("Variant " ++ origName ++ " has no field " ++ field)
            MRecordList _ actual fields
                | not (fastStrEq actual plainName) ->
                    Error ("Expected a " ++ origName ++ " but got a " ++ actual)
                | otherwise ->
                    maybe (Error ("Variant " ++ origName ++ " has no field " ++ field)) Ok (lookupFast field fields)
            MSequence _ elems
                | isLenOrCap -> Ok (mkInt64 (fromIntegral (Seq.length elems)))
            _ -> Error "A field can only be read from a struct"
    CIsVariant o plainName -> do
        v <- evalOpRaw fr o
        pure $ case v of
            MUndef -> Error (missingOperand o)
            MRecord _ sc _ -> Ok (MBool (fastStrEq (rsName sc) plainName))
            MRecordList _ actual _ -> Ok (MBool (fastStrEq actual plainName))
            _ -> Error "Is only tests the variant of an enum value"

evalListOperands :: Frame s -> ListOp -> Int -> [COp] -> ST s (Result [MirValue] String)
evalListOperands _ _ _ [] = pure (Ok [])
evalListOperands fr op !i (o : os) = do
    v <- evalOpRaw fr o
    case v of
        MUndef -> pure (Error (missingOperand o))
        _ -> do
            rv' <- if keepsOperand op i then pure (Ok v) else resolveRef fr v
            case rv' of
                Error e -> pure (Error e)
                Ok v' -> do
                    rvs <- evalListOperands fr op (i + 1) os
                    case rvs of
                        Error e -> pure (Error e)
                        Ok vs -> pure (Ok (v' : vs))

-- The operands an operation keeps or gives back as they are, an element it stores and what an Uninit holds (which is the
-- Uninit here): a reference there is the value itself, as in MakeList and MakeBox, and not the place it is to
keepsOperand :: ListOp -> Int -> Bool
keepsOperand op i = case op of
    Push -> i == 1
    Set -> i == 2
    NewArray -> i == 1
    NewBoxed -> i == 1
    UninitNew -> True
    UninitGet -> True
    UninitTake -> True
    _ -> False

intIs64 :: Bool
intIs64 = (maxBound :: Int) == 9223372036854775807
{-# INLINE intIs64 #-}

addInt64Checked :: Int64 -> Int64 -> Result MirValue String
addInt64Checked !a !b
    | intIs64 =
        case fromIntegral a :: Int of
            I# a# -> case fromIntegral b :: Int of
                I# b# -> case addIntC# a# b# of
                    (# r#, c# #)
                        | I# c# == 0 -> Ok (mkInt64 (fromIntegral (I# r#)))
                        | otherwise -> Error "Integer overflow"
    | otherwise = checked (toInteger a + toInteger b)
{-# INLINE addInt64Checked #-}

subInt64Checked :: Int64 -> Int64 -> Result MirValue String
subInt64Checked !a !b
    | intIs64 =
        case fromIntegral a :: Int of
            I# a# -> case fromIntegral b :: Int of
                I# b# -> case subIntC# a# b# of
                    (# r#, c# #)
                        | I# c# == 0 -> Ok (mkInt64 (fromIntegral (I# r#)))
                        | otherwise -> Error "Integer overflow"
    | otherwise = checked (toInteger a - toInteger b)
{-# INLINE subInt64Checked #-}

mulInt64Checked :: Int64 -> Int64 -> Result MirValue String
mulInt64Checked !a !b
    | intIs64 =
        case fromIntegral a :: Int of
            I# a# -> case fromIntegral b :: Int of
                I# b# -> case timesInt2# a# b# of
                    (# ov#, _, lo# #)
                        | I# ov# == 0 -> Ok (mkInt64 (fromIntegral (I# lo#)))
                        | otherwise -> Error "Integer overflow"
    | otherwise = checked (toInteger a * toInteger b)
{-# INLINE mulInt64Checked #-}

binary :: BinOp -> MirValue -> MirValue -> Result MirValue String
binary Add (MInt64 a) (MInt64 b) = addInt64Checked a b
binary Sub (MInt64 a) (MInt64 b) = subInt64Checked a b
binary Mul (MInt64 a) (MInt64 b) = mulInt64Checked a b
binary Div (MInt64 _) (MInt64 0) = Error "Division by zero"
binary Div (MInt64 a) (MInt64 b)
    | a == minBound && b == (-1) = Error "Integer overflow"
    | otherwise = Ok (mkInt64 (a `div` b))
binary Mod (MInt64 _) (MInt64 0) = Error "Modulo by zero"
binary Mod (MInt64 a) (MInt64 b)
    | a == minBound && b == (-1) = Ok (MInt64 0)
    | otherwise = Ok (mkInt64 (a `mod` b))
binary (Compare Eq) (MInt64 a) (MInt64 b) = Ok (MBool (a == b))
binary (Compare Eq) (MBool a) (MBool b) = Ok (MBool (a == b))
binary (Compare NotEq) (MInt64 a) (MInt64 b) = Ok (MBool (a /= b))
binary (Compare NotEq) (MBool a) (MBool b) = Ok (MBool (a /= b))
binary (Compare Lt) (MInt64 a) (MInt64 b) = Ok (MBool (a < b))
binary (Compare Gt) (MInt64 a) (MInt64 b) = Ok (MBool (a > b))
binary (Compare LtEq) (MInt64 a) (MInt64 b) = Ok (MBool (a <= b))
binary (Compare GtEq) (MInt64 a) (MInt64 b) = Ok (MBool (a >= b))
-- MBigInt fallbacks
binary Add (MInt a) (MInt b) = checked (a + b)
binary Sub (MInt a) (MInt b) = checked (a - b)
binary Mul (MInt a) (MInt b) = checked (a * b)
binary Div (MInt _) (MInt 0) = Error "Division by zero"
binary Div (MInt a) (MInt b) = checked (a `div` b)
binary Mod (MInt _) (MInt 0) = Error "Modulo by zero"
binary Mod (MInt a) (MInt b) = Ok (MInt (a `mod` b))
binary (Compare Eq) (MInt a) (MInt b) = Ok (MBool (a == b))
binary (Compare NotEq) (MInt a) (MInt b) = Ok (MBool (a /= b))
binary (Compare Lt) (MInt a) (MInt b) = Ok (MBool (a < b))
binary (Compare Gt) (MInt a) (MInt b) = Ok (MBool (a > b))
binary (Compare LtEq) (MInt a) (MInt b) = Ok (MBool (a <= b))
binary (Compare GtEq) (MInt a) (MInt b) = Ok (MBool (a >= b))
binary op _ _ = Error (show op ++ " is not defined for these values")
{-# INLINE binary #-}

-- Int is 64 bits: addition, subtraction, multiplication and division that leave the range stop the program
checked :: Integer -> Result MirValue String
checked n
    | inIntRange n = Ok (MInt n)
    | otherwise = Error "Integer overflow"

listOp :: ListOp -> [MirValue] -> Result MirValue String
listOp Length [MSequence _ l] = Ok (mkInt64 (fromIntegral (Seq.length l)))
listOp First [MSequence _ l] = case Seq.viewl l of
    EmptyL -> Error "First requires a non-empty list"
    x :< _ -> Ok x
listOp Last [MSequence _ l] = case Seq.viewr l of
    EmptyR -> Error "Last requires a non-empty list"
    _ :> x -> Ok x
listOp Get [MSequence _ l, MInt64 i]
    | i < 0 || i >= fromIntegral (Seq.length l) = Error "Get index out of range"
    | otherwise = Ok (Seq.index l (fromIntegral i))
listOp Get [MSequence _ _, MBigInt _] = Error "Get index out of range"
listOp Push [MSequence hr l, x] = let !hr' = hr || hasRef x in Ok (MSequence hr' (l |> x))
listOp Pop [MSequence hr l] = case Seq.viewr l of
    EmptyR -> Error "Pop requires a non-empty list"
    rest :> _ -> let !hr' = hr && any hasRef rest in Ok (MSequence hr' rest)
listOp NewBoxed args = listOp NewArray args
listOp WriteByte _ = Error "writeByte is run by the statement that calls it"
listOp WriteError _ = Error "writeError is run by the statement that calls it"
listOp ToByte [v@(MInt64 x)]
    | x >= 0 && x < 256 = Ok v
    | otherwise = Error "toByte needs an Int from 0 to 255"
listOp ToByte [MBigInt _] = Error "toByte needs an Int from 0 to 255"
listOp FromByte [v@(MInt64 _)] = Ok v
listOp FromByte [v@(MBigInt _)] = Ok v
listOp (Narrow signed bits) [v@(MInt64 x)]
    | toInteger x >= low && toInteger x < high = Ok v
    | otherwise = Error "The Int is not in the range of the fixed-width integer it is made"
  where
    (low, high) = if signed then (negate (2 ^ (bits - 1)), 2 ^ (bits - 1)) else (0, 2 ^ bits)
listOp (Narrow signed bits) [v@(MBigInt x)]
    | x >= low && x < high = Ok v
    | otherwise = Error "The Int is not in the range of the fixed-width integer it is made"
  where
    (low, high) = if signed then (negate (2 ^ (bits - 1)), 2 ^ (bits - 1)) else (0, 2 ^ bits)
listOp BitAnd [MInt64 a, MInt64 b] = Ok (MInt64 (a .&. b))
listOp BitAnd [MInt a, MInt b] = Ok (MInt64 ((fromInteger a :: Int64) .&. (fromInteger b :: Int64)))
listOp BitOr [MInt64 a, MInt64 b] = Ok (MInt64 (a .|. b))
listOp BitOr [MInt a, MInt b] = Ok (MInt64 ((fromInteger a :: Int64) .|. (fromInteger b :: Int64)))
listOp BitXor [MInt64 a, MInt64 b] = Ok (MInt64 (a `xor` b))
listOp BitXor [MInt a, MInt b] = Ok (MInt64 ((fromInteger a :: Int64) `xor` (fromInteger b :: Int64)))
listOp Shl [MInt64 a, MInt64 n]
    | n >= 0 && n < 64 = Ok (MInt64 (a `shiftL` fromIntegral n))
    | otherwise = Error "intrinsic::shl shift count must be from 0 to 63"
listOp Shl [MInt a, MInt n]
    | n >= 0 && n < 64 = Ok (MInt64 ((fromInteger a :: Int64) `shiftL` fromInteger n))
    | otherwise = Error "intrinsic::shl shift count must be from 0 to 63"
listOp Lshr [MInt64 a, MInt64 n]
    | n >= 0 && n < 64 = Ok (MInt64 (fromIntegral ((fromIntegral a :: Word64) `shiftR` fromIntegral n) :: Int64))
    | otherwise = Error "intrinsic::lshr shift count must be from 0 to 63"
listOp Lshr [MInt a, MInt n]
    | n >= 0 && n < 64 = Ok (MInt64 (fromIntegral ((fromInteger a :: Word64) `shiftR` fromInteger n) :: Int64))
    | otherwise = Error "intrinsic::lshr shift count must be from 0 to 63"
listOp op _ | op `elem` [Syscall0, Syscall1, Syscall2, Syscall3, Syscall4, Syscall5, Syscall6] =
    Error "kernel syscall intrinsics require native Linux x86-64 execution"
listOp RuntimeState [] = Error "intrinsic::runtimeState requires native execution"
listOp op _ | op `elem` [RawLoadInt, RawStoreInt, RawLoadByte, RawStoreByte] =
    Error "raw memory intrinsics require native execution"
listOp AtomicFence _ = Ok (MInt64 0)
listOp SpinHint [] = Ok (MInt64 0)
listOp op _ | op `elem` [AtomicLoad32, AtomicStore32, AtomicRmw32, AtomicCmpXchg32, AtomicLoad64, AtomicStore64, AtomicRmw64, AtomicCmpXchg64] =
    Error "atomic memory intrinsics require native execution"
listOp ReadByte _ = Error "readByte is run by the statement that calls it"
listOp ArgCount _ = Error "argCount is run by the statement that calls it"
listOp ArgByte _ = Error "argByte is run by the statement that calls it"
listOp op _ | op `elem` [PathByte, FileLoad, FileByte, StoreByte, FileStore] = Error "a file operation is run by the statement that calls it"
listOp NewEmptyBoxed [] = Ok (MSequence False Seq.empty)
listOp FromList [v@(MSequence _ _)] = Ok v
listOp NewArray [MInt64 n, x]
    | n < 0 = Error "array needs a size that is not negative"
    | otherwise = Ok (MSequence (n > 0 && hasRef x) (Seq.replicate (fromIntegral n) x))
listOp NewArray [MBigInt n, x]
    | n < 0 = Error "array needs a size that is not negative"
    | otherwise = Ok (MSequence (n > 0 && hasRef x) (Seq.replicate (fromInteger n) x))
listOp Set [MSequence hr l, MInt64 i, x]
    | i < 0 || i >= fromIntegral (Seq.length l) = Error "Set index out of range"
    | otherwise = let !hr' = hr || hasRef x in Ok (MSequence hr' (Seq.update (fromIntegral i) x l))
listOp Set [MSequence _ _, MBigInt _, _] = Error "Set index out of range"
listOp UninitEmpty [] = Ok MEmpty
listOp UninitNew [x] = Ok x
listOp UninitGet [MEmpty] = Error "An Uninit that holds nothing was read"
listOp UninitGet [x] = Ok x
listOp UninitTake [MEmpty] = Error "An Uninit that holds nothing was taken"
listOp UninitTake [x] = Ok x
listOp UninitDiscard [MEmpty] = Ok (MInt64 0)
listOp UninitDiscard [_] = Error "An Uninit that holds a value was discarded, which would lose it"
-- (an address is a number: see Allocation)
listOp AddrNull [] = Ok (MInt64 0)
listOp AddrOffset [MInt64 p, MInt64 i] = addInt64Checked p i
listOp AddrOffset [MInt p, MInt i] = checked (p + i)
listOp AddrCast [p] = Ok p
listOp AddrToInt [p] = Ok p
listOp AddrFromInt [n] = Ok n
listOp op _ = Error (show op ++ " is not defined for these values")

constantValue :: Constant -> MirValue
constantValue (CInt i) = MInt i
constantValue (CBool b) = MBool b
constantValue (CList cs) = MSequence False (Seq.fromList (map constantValue cs))
constantValue (CArray cs) = MSequence False (Seq.fromList (map constantValue cs))
constantValue (CData name fields) = MRecordList False (plain name) [(f, constantValue c) | (f, c) <- fields]
constantValue (CFn name) = MFn name

-- A struct with sizes is one struct to a program that runs: the sizes are in the name of each copy that native code makes, and
-- not in a value (`Packet<n>` and `Packet<3>` are both a Packet)
plain :: Name -> Name
plain s = case lastColons s of
    Just i -> takeWhile (/= '<') (take i s) ++ drop i s
    Nothing -> takeWhile (/= '<') s
  where
    lastColons = walk (0 :: Int) (0 :: Int) Nothing
    walk _ _ acc [] = acc
    walk d i acc ('<' : rest) = walk (d + 1) (i + 1) acc rest
    walk d i acc ('>' : rest) = walk (max 0 (d - 1)) (i + 1) acc rest
    walk 0 i _ (':' : ':' : rest) = walk 0 (i + 2) (Just i) rest
    walk d i acc (_ : rest) = walk d (i + 1) acc rest

renderMirValue :: MirValue -> String
renderMirValue (MInt i) = show i
renderMirValue (MBool True) = "true"
renderMirValue (MBool False) = "false"
renderMirValue (MList l) = "[" ++ intercalate ", " (map renderMirValue l) ++ "]"
renderMirValue (MData name []) = name
renderMirValue (MData name fields) = name ++ " { " ++ intercalate ", " [f ++ ": " ++ renderMirValue v | (f, v) <- fields] ++ " }"
renderMirValue MFn{} = "<function>"
renderMirValue MClosure{} = "<boxed closure>"
renderMirValue MEmpty = "<empty>"
renderMirValue (MRef _ _) = "<reference>"

-- The value of the AST that a value of the MIR is, and the other way: a function of the program is VFnRef, and no function
-- written in the AST is a value of the MIR
fromMirValue :: MirValue -> Value
fromMirValue (MInt i) = VInt i
fromMirValue (MBool b) = VBool b
fromMirValue (MList vs) = VList (map fromMirValue vs)
fromMirValue (MData name fields) = VData name [(f, fromMirValue v) | (f, v) <- fields]
fromMirValue (MFn name) = VFnRef name
fromMirValue MClosure{} = VData "<boxed closure>" []
fromMirValue MEmpty = VData "<empty>" []
fromMirValue (MRef _ _) = VData "<reference>" []

toMirValue :: Value -> Maybe MirValue
toMirValue (VInt i) = Just (MInt i)
toMirValue (VBool b) = Just (MBool b)
toMirValue (VList vs) = MSequence False . Seq.fromList <$> mapM toMirValue vs
toMirValue (VData name fields) = MRecordList False name <$> mapM (\(f, v) -> (,) f <$> toMirValue v) fields
toMirValue (VFnRef name) = Just (MFn name)
toMirValue VFunct{} = Nothing
