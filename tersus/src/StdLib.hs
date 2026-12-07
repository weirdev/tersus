module StdLib
    ( builtinFunct
    , comparable
    , eqProof
    , eqVarProof
    , evalBuiltinFunct
    , relProof
    , stdLibRuleCtx
    ) where

import Data.Bits ((.&.), (.|.), shiftL, shiftR, xor)
import Data.Int (Int64)
import Data.Map (fromList)
import Data.Word (Word64)

import Types
import Syntax
import Utils

-- A builtin as a bare symbol value with its canonical parameter names (matching lib/elaborate/builtintable.tersus).
builtinFunct :: BuiltinFunct -> Value
builtinFunct b = VFunct (builtinParams b) [] [] (BuiltinFunct b) []

builtinParams :: BuiltinFunct -> [Variable]
builtinParams b = case b of
    PushMut -> ["list", "x"]
    SetMut -> ["list", "index", "x"]
    PopMut -> ["list"]
    Size -> ["list"]
    First -> ["list"]
    Last -> ["list"]
    Get -> ["list", "index"]
    Push -> ["list", "x"]
    Pop -> ["list"]
    Set -> ["list", "index", "x"]
    Plus -> ["a", "b"]
    Minus -> ["a", "b"]
    Times -> ["a", "b"]
    Div -> ["a", "b"]
    Mod -> ["a", "b"]
    NewArray -> ["n", "x"]
    ArrayFrom -> ["list"]
    ArrayFromList -> ["list"]
    NewBoxedArray -> ["n", "x"]
    NewEmptyArray -> []
    WriteByte -> ["b"]
    WriteError -> ["b"]
    ReadByte -> []
    ArgCount -> []
    ArgByte -> ["i", "j"]
    PathByte -> ["b"]
    FileLoad -> []
    FileByte -> ["i"]
    StoreByte -> ["b"]
    FileStore -> []
    BytesFrom -> ["list"]
    Unsize -> ["box"]
    NewBox -> ["value"]
    UnBox -> ["box"]
    CloneOf -> ["value"]
    BorrowOf -> ["place"]
    BorrowMutOf -> ["place"]
    DerefOf -> ["reference"]
    OldOf -> ["place"]
    AddrNull -> []
    AddrOffset -> ["p", "i"]
    AddrCast -> ["p"]
    AddrToInt -> ["p"]
    AddrFromInt -> ["n"]
    AddrAlloc -> ["n"]
    AddrGet -> ["p", "i", "b"]
    AddrWrite -> ["p", "i", "x", "b"]
    AddrTake -> ["p", "i", "b"]
    AddrDropValue -> ["p", "i", "b"]
    AddrDropRange -> ["p", "i", "n", "b"]
    AddrResize -> ["p", "n", "b"]
    AddrFree -> ["p", "b"]
    AllocPair -> ["a1"]
    TakePair -> ["a1", "a2", "a3"]
    ResizePair -> ["a1", "a2", "a3"]
    SplitPair -> ["a1", "a2"]
    BlockNew -> ["p", "n"]
    BlockTaken -> ["b", "i"]
    BlockResized -> ["b", "q", "n"]
    BlockSplitLo -> ["b", "i"]
    BlockSplitHi -> ["b", "i"]
    BlockJoin -> ["lo", "hi"]
    BlockAssume -> ["p", "n"]
    BlockAssumeShared -> ["p", "n"]
    BlockCast -> ["b"]
    BlockBase -> ["a1"]
    BlockCap -> ["a1"]
    BlockFilled -> ["a1"]
    BlockContents -> ["a1"]
    BlockOrigin -> ["a1"]
    BlockStart -> ["a1"]
    BlockExtent -> ["a1"]
    BlockCount -> ["a1"]
    UninitEmpty -> []
    UninitNew -> ["x"]
    UninitGet -> ["u"]
    UninitTake -> ["u"]
    UninitDiscard -> ["u"]
    UninitFilled -> ["u"]
    UninitAt -> ["u"]
    ToWord _ _ -> ["x"]
    FromWord _ _ -> ["x"]
    BitAnd -> ["a", "b"]
    BitOr -> ["a", "b"]
    BitXor -> ["a", "b"]
    Shl -> ["a", "n"]
    Lshr -> ["a", "n"]
    Syscall0 -> ["nr"]
    Syscall1 -> ["nr", "a1"]
    Syscall2 -> ["nr", "a1", "a2"]
    Syscall3 -> ["nr", "a1", "a2", "a3"]
    Syscall4 -> ["nr", "a1", "a2", "a3", "a4"]
    Syscall5 -> ["nr", "a1", "a2", "a3", "a4", "a5"]
    Syscall6 -> ["nr", "a1", "a2", "a3", "a4", "a5", "a6"]
    RuntimeState -> []
    RawLoadInt -> ["addr"]
    RawStoreInt -> ["addr", "value"]
    RawLoadByte -> ["addr"]
    RawStoreByte -> ["addr", "value"]
    AtomicLoad32 -> ["addr", "ord"]
    AtomicStore32 -> ["addr", "value", "ord"]
    AtomicRmw32 -> ["addr", "op", "value", "ord"]
    AtomicCmpXchg32 -> ["addr", "expected", "desired", "okOrd", "failOrd"]
    AtomicLoad64 -> ["addr", "ord"]
    AtomicStore64 -> ["addr", "value", "ord"]
    AtomicRmw64 -> ["addr", "op", "value", "ord"]
    AtomicCmpXchg64 -> ["addr", "expected", "desired", "okOrd", "failOrd"]
    AtomicFence -> ["ord"]
    SpinHint -> []
    Replace -> ["list", "index", "x"]
    Rel _ -> ["a", "b"]
    And -> ["a", "b"]
    Or -> ["a", "b"]
    Not -> ["a"]
    Within -> ["a", "b"]
    Ctor _ _ fs -> fs
    Field _ _ -> ["struct"]
    Is _ -> ["value"]
    Project _ _ -> ["value"]
    Cast _ -> ["value"]

-- Evaluates a builtin function on concrete arguments
evalBuiltinFunct :: BuiltinFunct -> [Value] -> Result Value String
evalBuiltinFunct Size [VList l] = Ok $ VInt (fromIntegral (length l))
evalBuiltinFunct Size _ = Error "Size only valid for a list"
evalBuiltinFunct First [VList []] = Error "First requires a non-empty list"
evalBuiltinFunct First [VList l] = Ok $ head l
evalBuiltinFunct First _ = Error "First only valid for a list"
evalBuiltinFunct Last [VList []] = Error "Last requires a non-empty list"
evalBuiltinFunct Last [VList l] = Ok $ last l
evalBuiltinFunct Last _ = Error "Last only valid for a list"
evalBuiltinFunct Get [VList l, VInt i]
    | i < 0 || i >= fromIntegral (length l) = Error "Get index out of range"
    | otherwise = Ok $ l !! fromIntegral i
evalBuiltinFunct Get _ = Error "Get only valid for a list and an int"
evalBuiltinFunct Push [VList l, x] = Ok $ VList (l ++ [x])
evalBuiltinFunct Push _ = Error "Push only valid for a list and an element"
evalBuiltinFunct Pop [VList []] = Error "Pop requires a non-empty list"
evalBuiltinFunct Pop [VList l] = Ok $ VList (init l)
evalBuiltinFunct Pop _ = Error "Pop only valid for a list"
evalBuiltinFunct Set [VList l, VInt i, x]
    | i < 0 || i >= fromIntegral (length l) = Error "Set index out of range"
    | otherwise = let (before, after) = splitAt (fromIntegral i) l in Ok $ VList (before ++ x : drop 1 after)
evalBuiltinFunct Set _ = Error "Set only valid for a list, an int and an element"
-- (an array too large to write out is not evaluated: the validator knows its size from the contract, and does not need it)
evalBuiltinFunct NewArray [VInt n, x]
    | n >= 0 && n <= maxUnfolded = Ok $ VList (replicate (fromIntegral n) x)
    | otherwise = Error "The array is not evaluated"
evalBuiltinFunct NewArray _ = Error "array takes a size and an element"
evalBuiltinFunct NewBoxedArray args = evalBuiltinFunct NewArray args
evalBuiltinFunct NewEmptyArray [] = Ok (VList [])
evalBuiltinFunct ArrayFromList [VList l] = Ok (VList l)
evalBuiltinFunct ArrayFromList _ = Error "Array::fromList takes a list"
evalBuiltinFunct WriteByte [VInt b] = Ok (VInt b)
evalBuiltinFunct WriteByte _ = Error "writeByte takes one byte"
evalBuiltinFunct WriteError [VInt b] = Ok (VInt b)
evalBuiltinFunct WriteError _ = Error "writeError takes one byte"
evalBuiltinFunct (ToWord signed bits) [VInt x]
    | x >= fst (wordRange signed bits) && x < snd (wordRange signed bits) = Ok (VInt x)
    | otherwise = Error ("intrinsic::narrow" ++ wordName signed bits ++ " needs an Int in the range of " ++ wordName signed bits)
evalBuiltinFunct (ToWord signed bits) _ = Error ("intrinsic::narrow" ++ wordName signed bits ++ " takes one Int")
evalBuiltinFunct (FromWord signed bits) [VInt x]
    | x >= fst (wordRange signed bits) && x < snd (wordRange signed bits) = Ok (VInt x)
    | otherwise = Error ("intrinsic::widen" ++ wordName signed bits ++ " needs a value in the range of " ++ wordName signed bits)
evalBuiltinFunct (FromWord signed bits) _ = Error ("intrinsic::widen" ++ wordName signed bits ++ " takes one " ++ wordName signed bits)
evalBuiltinFunct BytesFrom [VList l]
    | all isByte l = Ok (VList l)
  where
    isByte (VInt x) = x >= 0 && x < 256
    isByte _ = False
evalBuiltinFunct BytesFrom _ = Error "A list of bytes is written with numbers from 0 to 255"
-- (not a value that can be worked out: what it gives is the input, which a proof does not have, so the proof engine may not fold a call to a constant)
evalBuiltinFunct ReadByte _ = Error "readByte reads the input, so it has no value to evaluate"
evalBuiltinFunct ArgCount _ = Error "argCount is the arguments of the program, so it has no value to evaluate"
evalBuiltinFunct ArgByte _ = Error "argByte is the arguments of the program, so it has no value to evaluate"
evalBuiltinFunct b _ | b `elem` [PathByte, FileLoad, FileByte, StoreByte, FileStore] = Error "a file operation is the files of the program, so it has no value to evaluate"
evalBuiltinFunct Unsize [value] = Ok value
evalBuiltinFunct Unsize _ = Error "unsize takes one Box"
evalBuiltinFunct ArrayFrom [VList l] = Ok $ VList l
evalBuiltinFunct ArrayFrom _ = Error "An array literal is made from a list"
evalBuiltinFunct NewBox [value] = Ok value
evalBuiltinFunct NewBox _ = Error "Box::new takes one value"
evalBuiltinFunct UnBox [value] = Ok value
evalBuiltinFunct UnBox _ = Error "Box::unbox takes one Box"
evalBuiltinFunct CloneOf [value] = Ok value
evalBuiltinFunct CloneOf _ = Error "clone takes one value"
evalBuiltinFunct (Ctor name _ fields) args
    | length fields == length args = Ok $ VData name (zip fields args)
    | otherwise = Error ("Struct " ++ name ++ " takes " ++ show (length fields) ++ " fields, got " ++ show (length args))
evalBuiltinFunct (Field owner field) [VData name fields]
    | maybe False (/= name) owner = Error ("Expected a " ++ maybe "" id owner ++ " but got a " ++ name)
    | otherwise =
    case lookup field fields of
        Just value -> Ok value
        Nothing -> Error ("Struct " ++ name ++ " has no field " ++ field ++ " (reading it after a cast to the wrong variant is undefined behaviour)")
evalBuiltinFunct (Is variant) [VData name _] = Ok $ VBool (name == variant)
evalBuiltinFunct (Is _) _ = Error "Is only tests the variant of an enum value"
evalBuiltinFunct (Project variant field) [VData name fields]
    | name /= variant = Error ("Expected a " ++ variant ++ " but got a " ++ name)
    | otherwise = maybe (Error ("Variant " ++ variant ++ " has no field " ++ field)) Ok (lookup field fields)
evalBuiltinFunct Within [inner, outer] = Ok $ VBool (partOf inner outer)
  where
    partOf part (VData _ fields) = any (\(_, field) -> field == part || partOf part field) fields
    partOf _ _ = False
evalBuiltinFunct Within _ = Error "Within takes two values"
evalBuiltinFunct (Cast _) [value] = Ok value
evalBuiltinFunct (Cast _) _ = Error "A cast takes one value"
evalBuiltinFunct (Project _ _) _ = Error "A field can only be read from an enum value"
evalBuiltinFunct (Field _ _) _ = Error "A field can only be read from a struct"
evalBuiltinFunct Minus [VInt v1, VInt v2] = checkedInt (v1 - v2)
evalBuiltinFunct Minus _ = Error "Minus only valid for two ints"
evalBuiltinFunct Plus [VInt v1, VInt v2] = checkedInt (v1 + v2)
evalBuiltinFunct Plus _ = Error "Plus only valid for two ints"
evalBuiltinFunct Times [VInt v1, VInt v2] = checkedInt (v1 * v2)
evalBuiltinFunct Times _ = Error "Times only valid for two ints"
evalBuiltinFunct Div [VInt _, VInt 0] = Error "Division by zero"
evalBuiltinFunct Div [VInt v1, VInt v2] = checkedInt (v1 `div` v2)
evalBuiltinFunct Div _ = Error "Div only valid for two ints"
evalBuiltinFunct Mod [VInt _, VInt 0] = Error "Modulo by zero"
evalBuiltinFunct Mod [VInt v1, VInt v2] = Ok $ VInt (v1 `mod` v2)
evalBuiltinFunct Mod _ = Error "Mod only valid for two ints"
evalBuiltinFunct And [VBool a, VBool b] = Ok (VBool (a && b))
evalBuiltinFunct And _ = Error "&& only valid for two Bools"
evalBuiltinFunct Or [VBool a, VBool b] = Ok (VBool (a || b))
evalBuiltinFunct Or _ = Error "|| only valid for two Bools"
evalBuiltinFunct Not [VBool a] = Ok (VBool (not a))
evalBuiltinFunct Not _ = Error "! only valid for a Bool"
evalBuiltinFunct (Rel Eq) [v1, v2] | comparable v1 v2 = Ok $ VBool (v1 == v2)
evalBuiltinFunct (Rel Eq) _ = Error "Eq only valid for two values of the same kind that are not functions"
evalBuiltinFunct (Rel NotEq) [v1, v2] | comparable v1 v2 = Ok $ VBool (v1 /= v2)
evalBuiltinFunct (Rel NotEq) _ = Error "NotEq only valid for two values of the same kind that are not functions"
evalBuiltinFunct (Rel Lt) [VInt v1, VInt v2] = Ok $ VBool (v1 < v2)
evalBuiltinFunct (Rel Lt) _ = Error "Lt only valid for two ints"
evalBuiltinFunct (Rel Gt) [VInt v1, VInt v2] = Ok $ VBool (v1 > v2)
evalBuiltinFunct (Rel Gt) _ = Error "Rt only valid for two ints"
evalBuiltinFunct (Rel LtEq) [VInt v1, VInt v2] = Ok $ VBool (v1 <= v2)
evalBuiltinFunct (Rel LtEq) _ = Error "LtEq only valid for two ints"
evalBuiltinFunct (Rel GtEq) [VInt v1, VInt v2] = Ok $ VBool (v1 >= v2)
evalBuiltinFunct (Rel GtEq) _ = Error "GtEq only valid for two ints"
evalBuiltinFunct BitAnd [VInt a, VInt b] = Ok $ VInt (toInteger ((fromInteger a :: Int64) .&. (fromInteger b :: Int64)))
evalBuiltinFunct BitAnd _ = Error "intrinsic::bitAnd requires two Ints"
evalBuiltinFunct BitOr [VInt a, VInt b] = Ok $ VInt (toInteger ((fromInteger a :: Int64) .|. (fromInteger b :: Int64)))
evalBuiltinFunct BitOr _ = Error "intrinsic::bitOr requires two Ints"
evalBuiltinFunct BitXor [VInt a, VInt b] = Ok $ VInt (toInteger ((fromInteger a :: Int64) `xor` (fromInteger b :: Int64)))
evalBuiltinFunct BitXor _ = Error "intrinsic::bitXor requires two Ints"
evalBuiltinFunct Shl [VInt a, VInt n]
    | n >= 0 && n < 64 = Ok $ VInt (toInteger ((fromInteger a :: Int64) `shiftL` fromInteger n))
    | otherwise = Error "intrinsic::shl shift count must be from 0 to 63"
evalBuiltinFunct Shl _ = Error "intrinsic::shl requires two Ints"
evalBuiltinFunct Lshr [VInt a, VInt n]
    | n >= 0 && n < 64 = Ok $ VInt (toInteger (fromIntegral ((fromInteger a :: Word64) `shiftR` fromInteger n) :: Int64))
    | otherwise = Error "intrinsic::lshr shift count must be from 0 to 63"
evalBuiltinFunct Lshr _ = Error "intrinsic::lshr requires two Ints"
evalBuiltinFunct b _ | b `elem` [Syscall0, Syscall1, Syscall2, Syscall3, Syscall4, Syscall5, Syscall6] =
    Error "kernel syscall intrinsics require native Linux x86-64 execution"
evalBuiltinFunct RuntimeState _ = Error "intrinsic::runtimeState requires native execution"
evalBuiltinFunct b _ | b `elem` [RawLoadInt, RawStoreInt, RawLoadByte, RawStoreByte] =
    Error "raw memory intrinsics require native execution"
evalBuiltinFunct b _ | b `elem` [AtomicLoad32, AtomicStore32, AtomicRmw32, AtomicCmpXchg32, AtomicLoad64, AtomicStore64, AtomicRmw64, AtomicCmpXchg64, AtomicFence, SpinHint] =
    Error "atomic intrinsics require native execution"
-- (an address is not a value a proof works out: it is new at each allocation, and memory is what a permission says)
evalBuiltinFunct b _ = Error (show b ++ " is an operation on memory, so it has no value to evaluate")


eqProof :: IotaProof
eqProof = CTerm (builtinFunct (Rel Eq))

eqVarProof :: VariableProof
eqVarProof = CTerm (builtinFunct (Rel Eq))

stdLibRuleCtx :: RuleContext
stdLibRuleCtx =
    fromList
        [ ( "eqToLtPlus1"
          , AxiomRule
                ["x"]
                []
                [ AssignProofVar "xPlusOne" (F (Val (builtinFunct Plus)) [Var "x", Val (VInt 1)])
                , ProofAssert
                    ( FApp
                        (CTerm (builtinFunct (Rel Lt)))
                        [ATerm "x", ATerm "xPlusOne"]
                    )
                ]
          )
        , ( "eqToGtZero"
          , AxiomRule
                ["x"]
                [ Rewrite (CheckGtZero (ATerm "x"))
                , ProofAssert (FApp (CTerm (builtinFunct (Rel Gt))) [ATerm "x", CTerm (VInt 0)])
                ]
                [ProofAssert (FApp (CTerm (builtinFunct (Rel Gt))) [ATerm "x", CTerm (VInt 0)])]
          )
        ]

-- Function symbols for the terms push(list, x) and set(list, index, x) in contracts and frame
-- rules. They cannot be the full builtin values, which contain these very contracts.
-- The largest array that the validator writes out as a value when it knows the size
maxUnfolded :: Integer
maxUnfolded = 1024

relProof :: Rel -> VariableProof -> VariableProof -> VariableProof
relProof rel lhs rhs = FApp (CTerm (builtinFunct (Rel rel))) [lhs, rhs]

-- An Int result that does not fit in 64 bits is an error, as in compiled code (addition, subtraction and
-- multiplication overflow, and so does minInt / -1)
checkedInt :: Integer -> Result Value String
checkedInt n
    | inIntRange n = Ok (VInt n)
    | otherwise = Error "Integer overflow"

-- Equality is structural, for any two values that are not functions
comparable :: Value -> Value -> Bool
comparable VFunct{} _ = False
comparable _ VFunct{} = False
comparable VFnRef{} _ = False
comparable _ VFnRef{} = False
comparable (VInt _) (VInt _) = True
comparable (VBool _) (VBool _) = True
comparable (VList _) (VList _) = True
comparable (VData _ _) (VData _ _) = True
comparable _ _ = False
