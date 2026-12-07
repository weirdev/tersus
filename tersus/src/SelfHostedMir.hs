-- The host bridge to the validator written in Tersus (lib/validation/).
-- Production encoding and wire serialization live in lib/mir/encode/
-- (dispatched by the emitter's validation-encode / validation-mono-encode
-- passes). This module holds the MIR view preparation shared with
-- ValidatorNative, the wire deserializer back to MirValue, and the
-- interpreted validator entry points used by parity and regression tests.
module SelfHostedMir
    ( Verdict (..), verdictProved, validateMirSubset, validateByTersus
    , encode, deserializeWireFunction, stdIntHashMap
    , sourceContainerView, validationView, retainValidationTemplates, needsValidationMono
    ) where

import Control.Applicative ((<|>))
import Control.Monad (guard)
import Data.Bits ((.&.), shiftR, xor)
import qualified Data.ByteString.Char8 as BS
import Data.List (foldl', nub)
import qualified Data.Map.Strict as Map
import Data.Maybe (isJust)
import qualified Data.Set as Set
import Data.Word (Word64)
import System.IO.Unsafe (unsafePerformIO)
import Text.Read (readMaybe)

import LibPackage (LibPackage (..), libPackage)
import qualified Mir as M
import MirEval (MirValue (..), runNamedFunction)
import MirHousekeeping
    ( boxedSignatureStable
    , emitterForIdentity
    , emitterIdentity
    , eraseGhosts
    , guardEmitterDirectory
    , toolProgram
    , validationEntry
    , verifyCaptureEffects
    , verifyProgram
    )
import MirPass
    ( programData
    , runValidationEncodePassBytesWith
    , validationEncodeRequest
    , validationMonoEncodeRequest
    )
import PreludeSource (stdName)
import StdLib (builtinFunct)
import Syntax
import Types
import Utils (Result (..), bindResult, inIntRange)

-- What the validator said of a program: every obligation proved, one not proved (where), or a part of the program the
-- bridge or the validator does not model (what)
data Verdict = Proved | Unproved String | Unmodeled String

-- A verdict as a yes, a no, or no answer
verdictProved :: Verdict -> Maybe Bool
verdictProved verdict = case verdict of
    Proved -> Just True
    Unproved _ -> Just False
    Unmodeled _ -> Nothing

viewFor :: Bool -> M.Program -> M.Program
viewFor physical program = if physical then program else sourceContainerView program

-- The enum name before the last :: outside <> (variantOwnerName)
variantOwnerName :: Name -> Name
variantOwnerName s = case walk (0 :: Int) (0 :: Int) Nothing s of
    Just i -> take i s
    Nothing -> takeWhile (/= ':') s
  where
    walk _ _ acc [] = acc
    walk d i acc ('<' : rest) = walk (d + 1) (i + 1) acc rest
    walk d i acc ('>' : rest) = walk (max 0 (d - 1)) (i + 1) acc rest
    walk 0 i _ (':' : ':' : rest) = walk 0 (i + 2) (Just i) rest
    walk d i acc (_ : rest) = walk d (i + 1) acc rest

-- The bridge models source containers; their canonical native layouts are not proof facts.
sourceContainerView :: M.Program -> M.Program
sourceContainerView program = program
    { M.progTypes = Map.filterWithKey keep (M.progTypes program)
    , M.progGenerics = Map.filterWithKey keep (M.progGenerics program)
    , M.progGenericEnums = Map.filterWithKey keep (M.progGenericEnums program)
    , M.progInvariants = Map.filterWithKey keep (M.progInvariants program)
    }
  where
    keep name _ = baseNameOf name `Set.notMember` layouts
    storage = M.progStorage program
    layouts = Set.fromList
        [ name
        | name <- [storageList storage, storageBox storage]
        , not (null name)
        , Ok pkg <- [libPackage]
        , Just types <- [Map.lookup "core" (libPrograms pkg)]
        , Just generic <- [Map.lookup name (M.progGenerics types)]
        , Just invariant <- [Map.lookup name (M.progInvariants types)]
        , Map.lookup name (M.progGenerics program) == Just generic
        , Map.lookup name (M.progInvariants program) == Just invariant
        ]

validationView :: Bool -> M.Program -> Either String M.Program
validationView physical raw
    | any badBoxedSignature annotations = Left "a boxed closure has an unsupported signature"
    | otherwise = case verifyCaptureEffects raw of
        Error e -> Left e
        Ok _ -> Right program0
  where
    program0 = viewFor physical raw
    annotations =
        [ty | fn <- M.progMain raw : Map.elems (M.progFunctions raw), ty <- map M.localType (Map.elems (M.fnLocals fn)) ++ maybe [] pure (M.fnReturns fn)]
        ++ [ty | decl <- Map.elems (M.progTypes raw), ty <- case decl of
                M.StructDecl fields -> map snd fields
                M.EnumDecl variants -> map snd (concatMap snd variants)]
        ++ [ty | (_, fields) <- Map.elems (M.progGenerics raw), (_, ty) <- fields]
        ++ [ty | (_, variants) <- Map.elems (M.progGenericEnums raw), (_, fields) <- variants, (_, ty) <- fields]
        ++ [ty | (_, args) <- Map.elems (M.progInstances raw), ArgType ty <- args]
    badBoxedSignature ty = case ty of
        TBoxedClosure _ signature -> not (boxedSignatureStable signature && isJust (fnValueSignature (M.progStorage program0) (M.progTypes program0) signature)) || badBoxedSignature signature
        TFn args result -> any badBoxedSignature (result : args)
        TFnContract args result _ -> any badBoxedSignature (result : args)
        TNamed _ args -> any badBoxedSignature [t | ArgType t <- args]
        TArrayOf t _ -> badBoxedSignature t
        TForall _ _ t -> badBoxedSignature t
        TRef t -> badBoxedSignature t
        TMutRef t -> badBoxedSignature t
        TBlock t -> badBoxedSignature t
        TAddr t -> badBoxedSignature t
        TUninit t -> badBoxedSignature t
        _ -> False

needsValidationMono :: M.Program -> Bool
needsValidationMono = any genericForValidation . M.progFunctions

genericForValidation :: M.Function -> Bool
genericForValidation f = not (null (M.fnTypeParams f) && null (M.fnSizeParams f))

retainValidationTemplates :: M.Program -> M.Program -> M.Program
retainValidationTemplates original mono = mono
    { M.progFunctions = Map.union (M.progFunctions mono) (Map.filter genericForValidation (M.progFunctions original))
    , M.progTypes = Map.union (M.progTypes mono) (M.progTypes original)
    , M.progCaptureStorage = M.progCaptureStorage original
    }

unref :: Type -> Type
unref (TRef inner) = inner
unref (TMutRef inner) = inner
unref ty = ty

holdsRefStored :: Storage -> Map.Map Name M.TypeDecl -> Type -> Bool
holdsRefStored storage types startTy = go Set.empty [startTy]
  where
    go _ [] = False
    go seen (t : rest) = case t of
        TMutRef _ -> True
        TRef _ -> True
        TArrayOf inner _ -> go seen (inner : rest)
        TUninit inner -> go seen (inner : rest)
        TBlock inner -> go seen (inner : rest)
        TNamed name args | Just element <- listElement storage t <|> boxContent storage t ->
            let key = instanceName name args
             in case Map.lookup key types <|> Map.lookup name types of
                    Just decl -> inDecl seen key decl (element : rest)
                    Nothing -> go seen (element : rest)
        TNamed name args | Map.member (instanceName name args) types -> declHolds seen (instanceName name args) rest
        TNamed name args -> declHolds seen name ([a | ArgType a <- args] ++ rest)
        TVariant name -> declHolds seen (variantOwnerName name) rest
        _ -> go seen rest
    declHolds seen name rest = case Map.lookup name types of
        Just decl -> inDecl seen name decl rest
        Nothing -> True
    inDecl seen name decl rest
        | Set.member name seen = go seen rest
        | otherwise =
            let seen' = Set.insert name seen
             in case decl of
                    M.StructDecl fields -> go seen' (map snd fields ++ rest)
                    M.EnumDecl variants -> go seen' ([snd f | (_, fs) <- variants, f <- fs] ++ rest)

fnContractSpec :: Storage -> [Type] -> Type -> FnContract -> Maybe ([ValidationStatement], [ValidationStatement])
fnContractSpec storage args result contract = do
    let names = fnParamNames contract
        named = filter (not . null) names
        params = Map.fromList (filter (not . null . fst) (zip names (map unref args)))
    guard (length args == length names && length (nub named) == length named && "return" `notElem` named)
    (,) <$> clauses params (fnRequires contract) <*> clauses (Map.insert "return" result params) (fnEnsures contract)
  where
    clauses env = traverse $ \(FnClause tokens) -> do
        (TBool, expr@(FApp (CTerm (VFunct _ _ _ (BuiltinFunct (Rel _)) _)) _), []) <- term env tokens
        pure (ProofAssert expr)
    term env (FnWord "name" : FnName name : rest) = do
        ty <- Map.lookup name env
        pure (ty, ATerm name, rest)
    term _ (FnWord "int" : FnWord text : rest) = do
        n <- readMaybe text
        guard (inIntRange n)
        pure (TInt, CTerm (VInt n), rest)
    term _ (FnWord "bool" : FnWord text : rest) = do
        b <- lookup text [("true", True), ("false", False)]
        pure (TBool, CTerm (VBool b), rest)
    term env (FnWord "app" : FnWord "Size" : FnWord "1" : rest) = do
        (ty, arg, tail') <- term env rest
        guard (isSized ty)
        pure (TInt, apply Size [arg], tail')
    term env (FnWord "app" : FnWord name : FnWord "2" : rest) = do
        (a, left, rest') <- term env rest
        (b, right, tail') <- term env rest'
        guard (a == b)
        case readMaybe name of
            Just rel | a == TInt || (a == TBool && rel `elem` [Eq, NotEq]) ->
                pure (TBool, apply (Rel rel) [left, right], tail')
            _ -> do
                guard (a == TInt)
                op <- lookup name [("Plus", Plus), ("Minus", Minus), ("Times", Times)]
                pure (TInt, apply op [left, right], tail')
    term _ _ = Nothing
    apply op = FApp (CTerm (builtinFunct op))
    isSized TArrayOf{} = True
    isSized ty = isJust (listElement storage ty) || case boxContent storage ty of
        Just TArrayOf{} -> True
        _ -> False

fnValueType :: Type -> Maybe ([Type], Type, FnContract)
fnValueType ty = case ty of
    TFn args result -> Just (args, result, FnContract (replicate (length args) "") [] [])
    TFnContract args result contract -> Just (args, result, contract)
    _ -> Nothing

fnValueSignature :: Storage -> Map.Map Name M.TypeDecl -> Type -> Maybe ([Type], Type, FnContract, [ValidationStatement], [ValidationStatement])
fnValueSignature storage types ty = do
    (args, result, contract) <- fnValueType ty
    guard (all (not . holdsRefStored storage types . unref) args && not (holdsRefStored storage types result))
    guard (not (any isMutable args) && not (any mentionsParameter (result : args)))
    guard (permissionFree (result : map unref args))
    (requires, ensures) <- fnContractSpec storage args result contract
    pure (args, result, contract, requires, ensures)
  where
    isMutable TMutRef{} = True
    isMutable _ = False
    permissionFree = go Set.empty
      where
        go _ [] = True
        go seen (cur : rest) = case cur of
            TBlock{} -> False
            TUninit t -> go seen (t : rest)
            TArrayOf t _ -> go seen (t : rest)
            TNamed base namedArgs ->
                let name = instanceName base namedArgs
                    argTypes = [t | ArgType t <- namedArgs]
                 in declarationFree seen name base (argTypes ++ rest)
            TVariant name -> declarationFree seen name (variantOwnerName name) rest
            _ -> go seen rest
        declarationFree seen name base rest
            | Set.member name seen = go seen rest
            | otherwise = case Map.lookup name types <|> Map.lookup base types of
                Just (M.StructDecl fields) -> go (Set.insert name seen) (map snd fields ++ rest)
                Just (M.EnumDecl variants) -> go (Set.insert name seen) ([snd f | (_, fs) <- variants, f <- fs] ++ rest)
                Nothing -> base /= "" && base `elem` [storageList storage, storageBox storage] && go (Set.insert name seen) rest

-- Exact inverse of the validator wire format written by lib/mir/encode/wire.tersus:
-- "<entry>\n" followed by serialized ExecutionState and serialized List<ExecutionBlock>.
deserializeWireFunction :: BS.ByteString -> Either String (MirValue, MirValue, Integer)
deserializeWireFunction raw = do
    (entry, afterEntry) <- readWireInteger raw
    afterNewline <- case BS.uncons afterEntry of
        Just ('\n', rest) -> Right rest
        _ -> Left "expected newline after validator wire entry block"
    (initial, afterInitial) <- parseWireValue afterNewline
    (blocks, afterBlocks) <- parseWireValue afterInitial
    let trailing = skipWireSpace afterBlocks
    if BS.null trailing
        then Right (blocks, initial, entry)
        else Left ("trailing bytes in validator wire payload: " ++ show (BS.take 40 trailing))

skipWireSpace :: BS.ByteString -> BS.ByteString
skipWireSpace = BS.dropWhile (<= ' ')

readWireInteger :: BS.ByteString -> Either String (Integer, BS.ByteString)
readWireInteger input =
    let bs = skipWireSpace input
     in case BS.readInteger bs of
            Just (n, rest) | BS.null rest || BS.head rest <= ' ' -> Right (n, rest)
            _ -> Left ("expected integer in validator wire payload near " ++ show (BS.take 24 bs))

readWireCount :: BS.ByteString -> Either String (Int, BS.ByteString)
readWireCount input = do
    (n, rest) <- readWireInteger input
    if n < 0 || n > toInteger (maxBound :: Int)
        then Left ("invalid count in validator wire payload: " ++ show n)
        else Right (fromInteger n, rest)

parseWireValue :: BS.ByteString -> Either String (MirValue, BS.ByteString)
parseWireValue input =
    let bs = skipWireSpace input
     in case BS.uncons bs of
            Nothing -> Left "unexpected end of validator wire payload"
            Just ('i', rest) -> do
                (n, rest') <- readWireInteger rest
                Right (MInt n, rest')
            Just ('b', rest) -> do
                (n, rest') <- readWireInteger rest
                case n of
                    0 -> Right (MBool False, rest')
                    1 -> Right (MBool True, rest')
                    _ -> Left ("invalid boolean on validator wire: " ++ show n)
            Just ('l', rest) -> do
                (count, rest') <- readWireCount rest
                (items, rest'') <- parseWireList count rest'
                Right (MList items, rest'')
            Just ('d', rest) -> do
                let afterD = skipWireSpace rest
                afterN <- case BS.uncons afterD of
                    Just ('n', r) -> Right r
                    _ -> Left ("expected 'n' after 'd' in validator wire payload near " ++ show (BS.take 24 afterD))
                (nameLen, afterLen) <- readWireCount afterN
                afterSpace <- case BS.uncons afterLen of
                    Just (' ', r) -> Right r
                    _ -> Left ("expected space before record name in validator wire payload near " ++ show (BS.take 24 afterLen))
                if BS.length afterSpace < nameLen
                    then Left "truncated record name in validator wire payload"
                    else do
                        let (nameBytes, afterName) = BS.splitAt nameLen afterSpace
                            name = BS.unpack nameBytes
                        (fieldCount, afterCount) <- readWireCount afterName
                        (values, rest') <- parseWireList fieldCount afterCount
                        fields <- assignWireFields name values
                        Right (MData name fields, rest')
            Just (c, _) -> Left ("unexpected tag " ++ show c ++ " in validator wire payload")

parseWireList :: Int -> BS.ByteString -> Either String ([MirValue], BS.ByteString)
parseWireList total = go total []
  where
    go 0 acc bs = Right (reverse acc, bs)
    go remaining acc bs = do
        (item, rest) <- parseWireValue bs
        go (remaining - 1) (item : acc) rest

assignWireFields :: String -> [MirValue] -> Either String [(String, MirValue)]
assignWireFields name values = case Map.lookup name wireRecordFields of
    Nothing -> Left ("unknown validator record on wire: " ++ name)
    Just fieldNames
        | length fieldNames /= length values ->
            Left ("validator record " ++ name ++ " expected " ++ show (length fieldNames) ++ " fields, got " ++ show (length values))
        | otherwise -> Right (zip fieldNames values)

-- Wire-format records omit field names; this table mirrors lib/validation/model.tersus and driver.tersus.
wireRecordFields :: Map.Map String [String]
wireRecordFields = Map.fromList
    [ ("ExecutionState", ["context", "locals", "templates", "floor"])
    , ("ValidatorContext", ["equalities", "applications", "constants", "orders", "different", "variants", "fieldFunctions", "constructorFunctions", "constructorFields", "differences"])
    , ("EqualityFact", ["left", "right"])
    , ("ApplicationTerm", ["id", "function", "arguments"])
    , ("ConstantTerm", ["id", "kind", "value"])
    , ("OrderFact", ["smaller", "greater", "strict"])
    , ("DisequalityFact", ["left", "right"])
    , ("VariantFact", ["object", "family", "constructor", "matches"])
    , ("ConstructorField", ["constructor", "field", "index"])
    , ("DifferenceFact", ["left", "right", "bound"])
    , ("HashMap", ["buckets", "count"])
    , ("Entry", ["key", "value"])
    , ("LocalBinding", ["local", "term"])
    , ("ExecutionBlock", ["id", "steps", "end"])
    , ("ValueRef::Local", ["local"])
    , ("ValueRef::Term", ["term"])
    , ("ForallTemplate", ["id", "nodes", "guards", "body"])
    , ("TemplateNode", ["kind", "function", "value", "arguments"])
    , ("TemplateRelation", ["relation", "left", "right"])
    , ("LoopTest", ["relation", "left", "right"])
    , ("ExecutionStep::Assign", ["local", "value"])
    , ("ExecutionStep::Apply", ["local", "result", "function", "arguments"])
    , ("ExecutionStep::ApplyFresh", ["local", "function", "arguments"])
    , ("ExecutionStep::Literal", ["result", "function", "arguments"])
    , ("ExecutionStep::Push", ["local", "list", "value", "zero"])
    , ("ExecutionStep::Last", ["local", "list", "zero"])
    , ("ExecutionStep::Set", ["local", "list", "index", "value"])
    , ("ExecutionStep::Pop", ["local", "list"])
    , ("ExecutionStep::NewArray", ["local", "length", "value"])
    , ("ExecutionStep::Havoc", ["local"])
    , ("ExecutionStep::RequireDefined", ["value"])
    , ("ExecutionStep::Check", ["relation", "left", "right"])
    , ("ExecutionStep::Assume", ["relation", "left", "right"])
    , ("ExecutionStep::AssumeForall", ["template"])
    , ("ExecutionStep::AssumeVariant", ["object", "family", "constructor", "matches"])
    , ("ExecutionStep::RequireVariant", ["object", "family", "constructor"])
    , ("ExecutionStep::CheckWithin", ["inner", "outer"])
    , ("ExecutionStep::Scoped", ["steps"])
    , ("ExecutionStep::Unsupported", [])
    , ("ExecutionEnd::Done", [])
    , ("ExecutionEnd::Jump", ["target"])
    , ("ExecutionEnd::Branch", ["yes", "no", "yesSteps", "noSteps"])
    , ("ExecutionEnd::BooleanBranch", ["yes", "no", "value", "trueValue", "falseValue"])
    , ("ExecutionEnd::Loop", ["exit", "body", "region", "checks", "assumptions", "havoc", "relation", "left", "right", "variant", "variantMode", "variantOther", "zero", "variantObject", "variantFamily", "variantConstructor", "orTests"])
    , ("ExecutionEnd::Unsupported", [])
    ]

encodeNative :: Bool -> M.Program -> IO (Result (Either String [(Name, (MirValue, MirValue, Integer))]) String)
encodeNative physical raw = case validationView physical raw of
    Left what -> pure (Ok (Left what))
    Right view -> case programData view of
        Error e -> pure (Error e)
        Ok mirText -> do
            selected <- emitterIdentity
            case selected of
                Error e -> pure (Error e)
                Ok producer -> do
                    let request
                            | needsValidationMono view = validationMonoEncodeRequest physical mirText
                            | otherwise = validationEncodeRequest physical mirText
                    encoded <- guardEmitterDirectory producer $
                        runValidationEncodePassBytesWith (emitterForIdentity producer) request
                    pure $ case encoded of
                        Error e -> Error e
                        Ok (Left refusal) -> Ok (Left refusal)
                        Ok (Right entries) -> case mapM (\(name, bytes) -> fmap ((,) name) (deserializeWireFunction bytes)) entries of
                            Left err -> Error err
                            Right decoded -> Ok (Right decoded)

encode :: M.Program -> Either String [(Name, (MirValue, MirValue, Integer))]
encode program = case unsafePerformIO (encodeNative False program) of
    Error e -> Left e
    Ok (Left what) -> Left what
    Ok (Right functions) -> Right functions

-- Exact mirror of `impl Hash for Int` in lib/std/prelude/prelude.tersus.
hashInt :: Integer -> Integer
hashInt n =
    let w = fromIntegral n :: Word64
        lo = w .&. 2147483647
        hi = (w `shiftR` 31) .&. 2147483647
        top = w `shiftR` 62
        x0 = lo `xor` (hi `xor` top)
        x1 = ((x0 `xor` (x0 `shiftR` 16)) * 73244475) .&. 2147483647
        x2 = ((x1 `xor` (x1 `shiftR` 15)) * 73244475) .&. 2147483647
     in toInteger ((x2 `xor` (x2 `shiftR` 15)) .&. 1073741823)

-- Build a `std::map::HashMap<Int, V>` value in the flat dense-entries IndexMap layout.
stdIntHashMap :: [(Integer, MirValue)] -> MirValue
stdIntHashMap pairs =
    let dedup = reverse (foldl' (\acc (k, v) -> (k, v) : filter ((/= k) . fst) acc) [] pairs)
        n = length dedup
        cap = head [c | c <- iterate (* 2) (8 :: Int), (n + 1) * 4 < c * 3]
        insertOne (idxMap, hashMap, ents) (pos, (k, v)) =
            let h = hashInt k
                start = fromInteger (h .&. (toInteger cap - 1))
                probe i = if Map.notMember i idxMap then i else probe ((i + 1) `mod` cap)
                slot = probe start
                entry = MData (stdName "map" "Entry") [("key", MInt k), ("value", v)]
             in (Map.insert slot (toInteger pos) idxMap, Map.insert slot h hashMap, ents ++ [entry])
        (idxMap, hashMap, entries) = foldl' insertOne (Map.empty, Map.empty, []) (zip [0 :: Int ..] dedup)
        indexList = [MInt (Map.findWithDefault (-1) i idxMap) | i <- [0 .. cap - 1]]
        hashesList = [MInt (Map.findWithDefault 0 i hashMap) | i <- [0 .. cap - 1]]
     in MData (stdName "map" "HashMap")
            [ ("index", MList indexList)
            , ("hashes", MList hashesList)
            , ("entries", MList entries)
            , ("used", MInt (toInteger (length entries)))
            ]

-- The wire format names the HashMap of an entry state's locals as driver.tersus reads it
-- (or a LocalBinding list for proof rules); the interpreted validator expects std's HashMap.
checkerNames :: MirValue -> MirValue
checkerNames (MData "ExecutionState" fields) = MData "ExecutionState" [(f, if f == "locals" then checkerLocals v else v) | (f, v) <- fields]
  where
    checkerLocals (MData "HashMap" [("buckets", MList buckets), _]) =
        stdIntHashMap
            [ (k, val)
            | MList entries <- buckets
            , MData "Entry" [("key", MInt k), ("value", val)] <- entries
            ]
    checkerLocals (MList bindings) =
        stdIntHashMap [(k, val) | MData "LocalBinding" [("local", MInt k), ("term", val)] <- bindings]
    checkerLocals other = other
checkerNames other = other

validateMirSubset :: M.Program -> M.Program -> Result Verdict String
validateMirSubset checker program = verifyProgram program `bindResult` \_ ->
    unsafePerformIO (encodeNative False program) `bindResult` \encoded -> case encoded of
        Left what -> Ok (Unmodeled what)
        Right functions -> checkFunctions functions
  where
    checkFunctions [] = Ok Proved
    checkFunctions ((name, (blocks, initial, entry)) : rest) = runNamedFunction checker "validateExecution" [blocks, MInt entry, checkerNames initial] `bindResult` \result -> case result of
        Just (MData "ExecutionFlowResult" fields) -> case (lookup "status" fields, lookup "block" fields, lookup "step" fields) of
            (Just (MInt 0), _, _) -> checkFunctions rest
            (Just (MInt st), Just (MInt b), Just (MInt i)) | st == 1 || st >= 16 -> Ok (Unproved (name ++ ", block " ++ show b ++ ", step " ++ show i))
            (Just (MInt 2), Just (MInt b), _) -> Ok (Unmodeled ("an operation in " ++ name ++ ", block " ++ show b))
            (Just (MInt 3), _, _) -> Ok (Unmodeled ("the control flow of " ++ name))
            (Just (MInt _), Just (MInt b), _) -> Ok (Unmodeled ("a loop of " ++ name ++ " at block " ++ show b))
            _ -> Error "Tersus validator returned an invalid status"
        _ -> Error "Tersus validator returned an invalid result"

checkerProgram :: Result M.Program String
checkerProgram = toolProgram validationEntry `bindResult` eraseGhosts

validateByTersus :: M.Program -> Result () String
validateByTersus program = checkerProgram `bindResult` \checker -> validateMirSubset checker program `bindResult` \verdict -> case verdict of
    Proved -> Ok ()
    Unproved place -> Error ("Could not prove: an obligation could not be proved by the Tersus validator (in " ++ place ++ ")")
    Unmodeled what -> Error ("the program uses a feature the Tersus validator does not model yet: " ++ what)
