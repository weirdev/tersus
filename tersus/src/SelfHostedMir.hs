{-# LANGUAGE ViewPatterns #-}

-- The bridge from MIR to the validator written in Tersus
-- (lib/validation/validation.tersus): encode is a data-only translation, and anything it
-- does not fully model is reported as an Unmodeled verdict, never accepted.
module SelfHostedMir
    ( Verdict (..), verdictProved, validateMirSubset, validateByTersus
    , encode, encodeLibrary, encodePrepared, encodePreparedTasks, obligationNote, obligationNotePrepared
    , sourceContainerView, validationView, retainValidationTemplates, needsValidationMono
    , trackedBorrowsForTest, aliasEffectsForTest, heldParamsForTest, validationLivenessForTest
    , literalListLength, localReferenceLeavesForTest, candidateInputsForTest, candidateStatementsForTest, candidateRoundForTest
    , candidateResultForTest, invariantParentsForTest, worldReadersForTest
    ) where

import Control.Monad (foldM, guard)
import Data.Containers.ListUtils (nubOrd)
import Data.Graph (SCC (..), stronglyConnComp)
import Data.List (find, isInfixOf, isPrefixOf, nub, sortOn)
import Text.Read (readMaybe)
import FieldPaths (fieldPaths)
import MirMoves (liveness)
import Data.Maybe (fromMaybe, isJust, mapMaybe, isNothing)
import Control.Applicative ((<|>))
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import qualified Mir as M
import Pretty (renderVarProof)
import MirEval (MirValue (..), runNamedFunction)
import LibPackage (LibPackage (..), libPackage)
import Compile (lowerSource)
import MirHousekeeping (eraseGhosts, verifyProgram, verifyCaptureEffects, boxedSignatureStable, toolProgram, validationEntry)
import PreludeSource (stdName)
import MirMono (monomorphizeForValidation)
import StdLib (builtinFunct, eqVarProof, stdLibRuleCtx)
import StdLibDefs (stdLibValCtx)
import Syntax
import Types
import Utils (Result (..), bindResult, inIntRange)
import MirCopies (coveredKey, genericKey, isCopyName, isStubName, opaqueKey, proofPackElement)

data Build = Build { nextTerm :: Integer, literalIds :: [(M.Constant, Integer)], literalTerms :: [MirValue], literalApps :: [MirValue], namedFunctions :: [(String, Integer)], ctorFields :: [(Integer, Integer, Integer)], buildFunctions :: Map.Map Name M.Function, buildRules :: Rules, buildInline :: Int, buildReaders :: Set.Set Name, buildInputReaders :: Set.Set Name, buildExports :: Map.Map Name M.Operand, buildLambdas :: [(Integer, Variable, VariableProof, M.Env)], buildKeepForalls :: Bool, buildDefined :: Maybe (Set.Set M.Local) , buildPhysical :: Bool, buildCopy :: Bool, buildGeneric :: Bool, buildLive :: Maybe (Set.Set M.Local), buildStorage :: Storage }

emptyBuild :: Build
emptyBuild = Build 0 [] [] [] [] [] Map.empty Map.empty 0 Set.empty Set.empty Map.empty [] True Nothing False False False Nothing noStorage

-- The function the validator sees for a name: a check function of an impl, `Tr for O::g`, is its impl's function
-- `<O as Tr>::g`, since its body is the call of that function with its parameters (traitCheckWrapper); a reference to
-- either gives one value, and differs only in the contract it brings
validatorSymbol :: Name -> Name
validatorSymbol name = case parseImplCheckName name of
    Just (trait, owner, function) -> "<" ++ owner ++ " as " ++ trait ++ ">::" ++ function
    Nothing -> name

record :: String -> [(String, MirValue)] -> MirValue
record = MData

localNum :: M.Local -> Integer
localNum (M.Local n) = toInteger n

fresh :: Build -> (Integer, Build)
fresh b = (nextTerm b, b{nextTerm = nextTerm b + 1})

namedFunction :: String -> Build -> (Integer, Build)
namedFunction name b = case lookup name (namedFunctions b) of
    Just i -> (i, b)
    Nothing -> let (i, b') = fresh b in (i, b'{namedFunctions = (name, i) : namedFunctions b'})

-- A block's ghost arrays have one entry per slot: the size of the
-- filled (or contents) array of a block is the block's capacity.
arraySizeSteps :: MirValue -> MirValue -> Build -> ([MirValue], Build)
arraySizeSteps arrayRef blockRef b0 =
    let (capFunction, b1) = namedFunction "blockcap" b0
        (ci, b2) = fresh b1
        capLocal = negate ci - 1
        (si, b3) = fresh b2
        sizeLocal = negate si - 1
     in ( [ step "ApplyFresh" [("local", MInt capLocal), ("function", MInt capFunction), ("arguments", MList [blockRef])]
          , step "ApplyFresh" [("local", MInt sizeLocal), ("function", MInt (-13)), ("arguments", MList [arrayRef])]
          , step "Assume" [("relation", MInt 0), ("left", record "ValueRef::Local" [("local", MInt sizeLocal)]), ("right", record "ValueRef::Local" [("local", MInt capLocal)])] ]
        , b3 )

literal :: M.Constant -> Build -> Maybe (Integer, Build)
literal c b = case lookup c (literalIds b) of
    Just i -> Just (i, b)
    Nothing | Just (constructor, values) <- sequenceLiteral c -> do
        (ids, b1) <- foldM addLiteral ([], b) values
        (len, b2) <- literal (M.CInt (toInteger (length values))) b1
        let (i, b3) = fresh b2
            listApp = record "ApplicationTerm" [("id", MInt i), ("function", MInt constructor), ("arguments", MList (map MInt ids))]
            sizeApp = record "ApplicationTerm" [("id", MInt len), ("function", MInt (-13)), ("arguments", MList [MInt i])]
            b4 = b3{literalIds = (c, i) : literalIds b3, literalApps = listApp : sizeApp : literalApps b3}
        b5 <- foldM (addElement i) b4 (zip [0..] ids)
        pure (i, b5)
    Nothing -> do
        case c of
            -- (a function as a value is a term of its own, the same for each mention, of which nothing else is known)
            M.CFn _ -> let (i, b') = fresh b in Just (i, b'{literalIds = (c, i) : literalIds b'})
            _ -> do
                (kind, value) <- case c of
                    M.CInt n | inIntRange n -> Just (0, n)
                    M.CBool x -> Just (1, if x then 1 else 0)
                    _ -> Nothing
                let (i, b') = fresh b
                    entry = record "ConstantTerm" [("id", MInt i), ("kind", MInt kind), ("value", MInt value)]
                pure (i, b'{literalIds = (c, i) : literalIds b', literalTerms = entry : literalTerms b'})
  where
    sequenceLiteral (M.CList values) = Just (-12, values)
    sequenceLiteral (M.CArray values) = Just (-15, values)
    sequenceLiteral _ = Nothing
    addLiteral (ids, current) value = do
        (i, next) <- literal value current
        pure (ids ++ [i], next)
    addElement listId current (index, valueId) = do
        (indexId, next) <- literal (M.CInt index) current
        let app = record "ApplicationTerm" [("id", MInt valueId), ("function", MInt (-14)), ("arguments", MList [MInt listId, MInt indexId])]
        pure next{literalApps = app : literalApps next}

operand :: M.Operand -> Build -> Maybe (MirValue, Build)
operand (M.Copy (M.Local n)) b = Just (record "ValueRef::Local" [("local", MInt (toInteger n))], b)
operand (M.Const c) b = do
    (i, b') <- literal c b
    pure (record "ValueRef::Term" [("term", MInt i)], b')
operand _ _ = Nothing

step :: String -> [(String, MirValue)] -> MirValue
step name = record ("ExecutionStep::" ++ name)

-- Evaluate proof expressions into temporary symbolic terms. The arithmetic
-- operations are pure; division and remainder require a proved nonzero
-- divisor before the application is introduced.
proofOperand :: M.Env -> VariableProof -> Build -> Maybe ([MirValue], MirValue, Build)
proofOperand env (ATerm name) b = do
    o <- Map.lookup name env
    (v, b') <- operand o b
    pure ([], v, b')
proofOperand env (BVar name) b = do
    o <- Map.lookup name env
    (v, b') <- operand o b
    pure ([], v, b')
proofOperand _ (CTerm (VInt n)) b = do
    (v, b') <- operand (M.Const (M.CInt n)) b
    pure ([], v, b')
proofOperand _ (CTerm (VBool x)) b = do
    (v, b') <- operand (M.Const (M.CBool x)) b
    pure ([], v, b')
proofOperand _ (CTerm (VList values)) b = do
    constants <- mapM valueConstant values
    (v, b') <- operand (M.Const (M.CList constants)) b
    pure ([], v, b')
  where
    valueConstant (VInt n) = Just (M.CInt n)
    valueConstant (VBool x) = Just (M.CBool x)
    valueConstant (VList vs) = M.CList <$> mapM valueConstant vs
    valueConstant (VData name fields) = M.CData name <$> mapM (\(f, v) -> (,) f <$> valueConstant v) fields
    valueConstant _ = Nothing
-- #[1, 2] in a proof is the array constant the code would make
proofOperand _ (FApp (CTerm (VFunct _ _ _ (BuiltinFunct ArrayFrom) _)) [CTerm (VList values)]) b = do
    constants <- mapM arrayItem values
    (v, b') <- operand (M.Const (M.CArray constants)) b
    pure ([], v, b')
  where
    arrayItem (VInt n) = Just (M.CInt n)
    arrayItem (VBool x) = Just (M.CBool x)
    arrayItem _ = Nothing
proofOperand env (FApp (CTerm (VFunct _ _ _ (BuiltinFunct (ToWord signed bits)) _)) [arg]) b0 = do
    (prefix, value, b1) <- proofOperand env arg b0
    let (lowValue, highValue) = wordRange signed bits
    (low, b2) <- operand (M.Const (M.CInt lowValue)) b1
    (high, b3) <- operand (M.Const (M.CInt highValue)) b2
    pure (prefix ++ [check 3 low value, check 2 value high], value, b3)
proofOperand env (FApp (CTerm (VFunct _ _ _ (BuiltinFunct (FromWord _ _)) _)) [arg]) b = proofOperand env arg b
proofOperand env (FApp (CTerm (VFunct _ _ _ (BuiltinFunct BytesFrom) _)) [arg]) b = proofOperand env arg b
proofOperand env (FApp (CTerm (VFunct _ _ _ (BuiltinFunct DerefOf) _)) [arg]) b = proofOperand env arg b
proofOperand env (FApp (CTerm (VFunct _ _ _ (BuiltinFunct Size) _)) [arg]) b0 = do
    (prefix, value, b1) <- proofOperand env arg b0
    let (i, b2) = fresh b1
        local = negate i - 1
        ref = record "ValueRef::Local" [("local", MInt local)]
        apply = step "ApplyFresh" [("local", MInt local), ("function", MInt (-13)), ("arguments", MList [value])]
    pure (prefix ++ [apply], ref, b2)
-- (s as E::V) is s, once s is proved to be that variant (an assumed clause
-- drops the check, as it drops the bounds of a get); a projection of a
-- field of a variant reads that field.
proofOperand env (FApp (CTerm (VFunct _ _ _ (BuiltinFunct (Cast variantName)) _)) [arg]) b0 = do
    (prefix, value, b1) <- proofOperand env arg b0
    let (familyId, b2) = namedFunction ("enum:" ++ takeWhile (/= ':') variantName) b1
        (constructorId, b3) = namedFunction ("variant:" ++ variantName) b2
        require = withNote ("value is " ++ variantName) (step "RequireVariant" [("object", value), ("family", MInt familyId), ("constructor", MInt constructorId)])
    pure (prefix ++ [require], value, b3)
proofOperand env (FApp (CTerm (VFunct _ _ _ (BuiltinFunct (Project _ field)) _)) [arg]) b0 =
    proofOperand env (FApp (CTerm (builtinFunct (Field Nothing field))) [arg]) b0
proofOperand env (FApp (CTerm (VFunct _ _ _ (BuiltinFunct (Field owner field)) _)) [arg]) b0 = do
    (prefix, value, b1) <- proofOperand env arg b0
    let (function, b2) = namedFunction (fieldKey b1 owner field) b1
        (i, b3) = fresh b2
        local = negate i - 1
        ref = record "ValueRef::Local" [("local", MInt local)]
        apply = step "ApplyFresh" [("local", MInt local), ("function", MInt function), ("arguments", MList [value])]
    pure (prefix ++ [apply], ref, b3)
proofOperand env (FApp (CTerm (VFunct _ _ _ (BuiltinFunct Get) _)) [list, index]) b0 = do
    (listSteps, listRef, b1) <- proofOperand env list b0
    (indexSteps, indexRef, b2) <- proofOperand env index b1
    let (i, b3) = fresh b2
        local = negate i - 1
        ref = record "ValueRef::Local" [("local", MInt local)]
        -- A get in a proof is a term, as in the reference: its bounds are
        -- checked where a get runs in code, not where one is written in a
        -- contract or an affirm.
        steps = [step "ApplyFresh" [("local", MInt local), ("function", MInt (-14)), ("arguments", MList [listRef, indexRef])]]
    pure (listSteps ++ indexSteps ++ steps, ref, b3)
proofOperand env (FApp (CTerm (VFunct _ _ _ (BuiltinFunct Push) _)) [list, value]) b0 = do
    (listSteps, listRef, b1) <- proofOperand env list b0
    (valueSteps, valueRef, b2) <- proofOperand env value b1
    let (i, b3) = fresh b2
        local = negate i - 1
        ref = record "ValueRef::Local" [("local", MInt local)]
    (steps, b4) <- pushSteps local listRef valueRef b3
    pure (listSteps ++ valueSteps ++ steps, ref, b4)
proofOperand env (FApp (CTerm (VFunct _ _ _ (BuiltinFunct NewArray) _)) [lengthExpr, valueExpr]) b0 = do
    (lengthSteps, lengthRef, b1) <- proofOperand env lengthExpr b0
    (valueSteps, valueRef, b2) <- proofOperand env valueExpr b1
    let (i, b3) = fresh b2
        local = negate i - 1
        ref = record "ValueRef::Local" [("local", MInt local)]
    (steps, b4) <- arraySteps local lengthRef valueRef b3
    pure (lengthSteps ++ valueSteps ++ steps, ref, b4)
proofOperand env (FApp (CTerm (VFunct _ _ _ (BuiltinFunct Pop) _)) [list]) b0 = do
    (prefix, listRef, b1) <- proofOperand env list b0
    let (i, b2) = fresh b1
        local = negate i - 1
        ref = record "ValueRef::Local" [("local", MInt local)]
    (steps, b3) <- popSteps local listRef b2
    pure (prefix ++ steps, ref, b3)
-- Proof parsing leaves pop as a name; it denotes the builtin only when the
-- MIR environment does not bind that name to a program value.
proofOperand env (FApp (ATerm "pop") [list]) b
    | Map.notMember "pop" env = proofOperand env (FApp (CTerm (builtinFunct Pop)) [list]) b
-- A program function named in a proof denotes the same call application as a
-- call in the code, so its result is the term the function's contract speaks of.
proofOperand env (FApp (ATerm name) args) b0
    | Just (M.Const (M.CFn named)) <- Map.lookup name env = do
        -- (a generic function named in a proof is the copy of it the program
        -- has, when it has one: monomorphisation renamed the calls, not the proofs)
        -- (a body validated generically names the generic function itself)
        callee <- if buildGeneric b0 then Just named else case [n | n <- Map.keys (buildFunctions b0), takeWhile (/= '<') n == named, '<' `elem` n, '<' `notElem` named] of
            [single] -> Just single
            [] -> Just named
            _ -> if Map.member named (buildFunctions b0) then Just named else Nothing
        -- (a function that reads the input has no one value to speak of)
        if Set.member callee (buildInputReaders b0) then Nothing else Just ()
        (prefixes, refs, b1) <- foldM evalArg ([], [], b0) args
        let (function, b2) = namedFunction ("call:" ++ validatorSymbol callee) b1
            (i, b3) = fresh b2
            local = negate i - 1
            ref = record "ValueRef::Local" [("local", MInt local)]
            apply = step "ApplyFresh" [("local", MInt local), ("function", MInt function), ("arguments", MList refs)]
        (facts, b4) <- proofCallFacts callee refs local b3
        pure (prefixes ++ [apply] ++ facts, ref, b4)
  where
    evalArg (steps, refs, b) arg = do
        (more, ref, b') <- proofOperand env arg b
        pure (steps ++ more, refs ++ [ref], b')

-- A method named in a proof of its own impl is named by its source
-- name (sz), where the environment binds the function it denotes by
-- its full name (<HM>::sz): the one the name is the source name of.
proofOperand env (FApp (ATerm name) args) b
    | Map.notMember name env
    , [full] <- [key | (key, M.Const (M.CFn f)) <- Map.toList env, sourceNameOf key == name, not (isStubName f)] =
        proofOperand env (FApp (ATerm full) args) b
  where
    sourceNameOf key = case break (== ':') (reverse key) of
        (revSuffix, ':' : ':' : _) -> reverse revSuffix
        _ -> key
-- Builtins also occur in proofs under their source names (size, get, ...);
-- they denote the builtin only when the name is not a program value.
proofOperand env (FApp (ATerm name) args) b
    | Map.notMember name env = case name of
        "size" -> proofOperand env (FApp (CTerm (builtinFunct Size)) args) b
        "get" -> proofOperand env (FApp (CTerm (builtinFunct Get)) args) b
        "first" -> proofOperand env (FApp (CTerm (builtinFunct First)) args) b
        "last" -> proofOperand env (FApp (CTerm (builtinFunct Last)) args) b
        "push" -> proofOperand env (FApp (CTerm (builtinFunct Push)) args) b
        "set" -> proofOperand env (FApp (CTerm (builtinFunct Set)) args) b
        "newArray" -> proofOperand env (FApp (CTerm (builtinFunct NewArray)) args) b
        "toByte" -> case args of
            [arg] -> proofOperand env arg b
            _ -> Nothing
        "toInt" -> case args of
            [arg] -> proofOperand env arg b
            _ -> Nothing
        _ -> Nothing
proofOperand env (FApp (CTerm (VFunct _ _ _ (BuiltinFunct Set) _)) [list, index, value]) b0 = do
    (listSteps, listRef, b1) <- proofOperand env list b0
    (indexSteps, indexRef, b2) <- proofOperand env index b1
    (valueSteps, valueRef, b3) <- proofOperand env value b2
    let (i, b4) = fresh b3
        local = negate i - 1
        ref = record "ValueRef::Local" [("local", MInt local)]
    (steps, b5) <- setSteps local listRef indexRef valueRef b4
    pure (listSteps ++ indexSteps ++ valueSteps ++ steps, ref, b5)
proofOperand env (FApp (CTerm (VFunct _ _ _ (BuiltinFunct f) _)) [list]) b0
    | f == First || f == Last = do
        (prefix, listRef, b1) <- proofOperand env list b0
        let (i, b2) = fresh b1
            local = negate i - 1
            ref = record "ValueRef::Local" [("local", MInt local)]
        (steps, b4) <- if f == First then do
            (zero, b3) <- operand (M.Const (M.CInt 0)) b2
            (gets, b3') <- getSteps local listRef zero b3
            pure (map (renote "size(list) > 0") gets, b3')
          else proofLastSteps local listRef b2
        pure (prefix ++ steps, ref, b4)
proofOperand env (FApp (CTerm (VFunct _ _ _ (BuiltinFunct (Is variantName)) _)) [arg]) b0 = do
    (prefix, value, b1) <- proofOperand env arg b0
    let (predicate, b2) = namedFunction ("isvariant:" ++ variantName) b1
        (i, b3) = fresh b2
        local = negate i - 1
        ref = record "ValueRef::Local" [("local", MInt local)]
        apply = step "ApplyFresh" [("local", MInt local), ("function", MInt predicate), ("arguments", MList [value])]
    pure (prefix ++ [apply], ref, b3)
proofOperand env (FApp (CTerm (VFunct _ _ _ (BuiltinFunct (Ctor name _ fields)) _)) args) b0 = do
    (prefixes, refs, b1) <- foldM evalArg ([], [], b0) args
    let (constructor, b2) = namedFunction ("ctor:" ++ name) b1
        (i, b3) = fresh b2
        local = negate i - 1
        ref = record "ValueRef::Local" [("local", MInt local)]
        apply = step "ApplyFresh" [("local", MInt local), ("function", MInt constructor), ("arguments", MList refs)]
        (fieldIds, b4) = foldl register ([], b3) fields
        b5 = b4{ctorFields = nub ([(constructor, fieldId, toInteger index) | (index, fieldId) <- zip [0 ..] fieldIds] ++ ctorFields b4)}
    pure (prefixes ++ [apply], ref, b5)
  where
    evalArg (steps, refs, b) arg = do
        (more, ref, b') <- proofOperand env arg b
        pure (steps ++ more, refs ++ [ref], b')
    register (ids, b) field = let (fieldId, b') = namedFunction ("field:" ++ field) b in (ids ++ [fieldId], b')
-- A relation used as a value in a proof (`return = (a = b)` in a contract) is
-- the comparison application itself, as a comparison in code is.
proofOperand env (FApp (CTerm (VFunct _ _ _ (BuiltinFunct (Rel r)) _)) [a, b]) b0 = do
    (leftSteps, x, b1) <- proofOperand env a b0
    (rightSteps, y, b2) <- proofOperand env b b1
    let function = case r of
            Eq -> -6
            NotEq -> -7
            Lt -> -8
            LtEq -> -9
            Gt -> -10
            GtEq -> -11
        (i, b3) = fresh b2
        local = negate i - 1
        ref = record "ValueRef::Local" [("local", MInt local)]
        apply = step "ApplyFresh" [("local", MInt local), ("function", MInt function), ("arguments", MList [x, y])]
    pure (leftSteps ++ rightSteps ++ [apply], ref, b3)
-- What a permission is (its base, its size, its ghost arrays, ...): an
-- application the contracts relate, as a field is.
proofOperand env (FApp (CTerm (VFunct _ _ _ (BuiltinFunct f) _)) args) b0
    | Just name <- accessorName f = do
        (prefixes, refs, b1) <- foldM evalArg ([], [], b0) args
        let (function, b2) = namedFunction name b1
            (i, b3) = fresh b2
            local = negate i - 1
            ref = record "ValueRef::Local" [("local", MInt local)]
            apply = step "ApplyFresh" [("local", MInt local), ("function", MInt function), ("arguments", MList refs)]
        (sizeSteps, b4) <- case f of
            _ | (f == BlockFilled || f == BlockContents), [blockRef] <- refs -> Just (arraySizeSteps ref blockRef b3)
            _ -> Just ([], b3)
        pure (prefixes ++ [apply] ++ sizeSteps, ref, b4)
  where
    evalArg (steps, refs, b) arg = do
        (more, ref, b') <- proofOperand env arg b
        pure (steps ++ more, refs ++ [ref], b')
    accessorName g = case g of
        BlockBase -> Just "blockbase"
        BlockCap -> Just "blockcap"
        BlockOrigin -> Just "blockorigin"
        BlockStart -> Just "blockstart"
        BlockExtent -> Just "blockextent"
        BlockCount -> Just "blockcount"
        BlockFilled -> Just "blockfilled"
        BlockContents -> Just "blockcontents"
        UninitFilled -> Just "uninitfilled"
        UninitAt -> Just "uninitat"
        AddrOffset -> Just "ghostop:addroffset"
        AddrCast -> Just "ghostop:addrcast"
        AddrToInt -> Just "ghostop:addrtoint"
        AddrFromInt -> Just "ghostop:addrfromint"
        BitAnd -> Just "bitAnd"
        BitOr -> Just "bitOr"
        BitXor -> Just "bitXor"
        Shl -> Just "shl"
        Lshr -> Just "lshr"
        _ -> Nothing
-- An operation on a permission in a proof (the parts of one, in the
-- contract of another): an application, with what the operation needs
-- and promises, as a call in the code is worth.
proofOperand env (FApp (CTerm (VFunct _ _ _ (BuiltinFunct f) _)) args) b0
    | Just _ <- pointerFunctName f = do
        (prefixes, refs, b1) <- foldM evalArg ([], [], b0) args
        let (function, b2) = namedFunction ("ghostop:" ++ pointerFunctName' f) b1
            (i, b3) = fresh b2
            local = negate i - 1
            ref = record "ValueRef::Local" [("local", MInt local)]
            apply = step "ApplyFresh" [("local", MInt local), ("function", MInt function), ("arguments", MList refs)]
        (facts, b4) <- builtinCallFacts f refs local b3
        pure (prefixes ++ [apply] ++ facts, ref, b4)
  where
    evalArg (steps, refs, b) arg = do
        (more, ref, b') <- proofOperand env arg b
        pure (steps ++ more, refs ++ [ref], b')
    pointerFunctName g = case g of
        BlockNew -> Just ()
        BlockTaken -> Just ()
        BlockResized -> Just ()
        BlockSplitLo -> Just ()
        BlockSplitHi -> Just ()
        BlockJoin -> Just ()
        BlockAssume -> Just ()
        BlockCast -> Just ()
        _ -> Nothing
    pointerFunctName' g = case g of
        BlockNew -> "blocknew"
        BlockTaken -> "blocktaken"
        BlockResized -> "blockresized"
        BlockSplitLo -> "blocksplitlo"
        BlockSplitHi -> "blocksplithi"
        BlockJoin -> "blockjoin"
        BlockAssume -> "blockassume"
        BlockCast -> "blockcast"
        _ -> "op"
proofOperand env (FApp (CTerm (VFunct _ _ _ (BuiltinFunct f) _)) [a, b]) b0 = do
    op <- case f of
        Plus -> Just M.Add
        Minus -> Just M.Sub
        Times -> Just M.Mul
        Div -> Just M.Div
        Mod -> Just M.Mod
        _ -> Nothing
    (leftSteps, x, b1) <- proofOperand env a b0
    (rightSteps, y, b2) <- proofOperand env b b1
    (requires, b3) <- case op of
        M.Div -> nonzero y b2
        M.Mod -> nonzero y b2
        _ -> Just ([], b2)
    let (i, b4) = fresh b3
        local = negate i - 1
        ref = record "ValueRef::Local" [("local", MInt local)]
        apply = step "ApplyFresh" [("local", MInt local), ("function", MInt (functionId op)), ("arguments", MList [x, y])]
    pure (leftSteps ++ rightSteps ++ requires ++ [apply], ref, b4)
  where
    nonzero y b' = do
        (zero, b'') <- operand (M.Const (M.CInt 0)) b'
        pure ([check 1 y zero], b'')
proofOperand _ _ _ = Nothing

-- What a call of an operation on a permission is worth: what it needs
-- (checked) and what it promises (assumed of the application's term),
-- one level deep, as proofCallFacts does for a function of the program.
builtinCallFacts :: BuiltinFunct -> [MirValue] -> Integer -> Build -> Maybe ([MirValue], Build)
builtinCallFacts funct refs result b
    | buildInline b > 0 = pure ([], b)
    | Just (params, ins, outs) <- builtinSpecOf funct
    , length argOperands == length refs
    , length params == length refs = do
        let env = Map.insert "return" (M.Copy (M.Local (fromInteger result))) (Map.fromList (zip params argOperands))
            deeper = b{buildInline = buildInline b + 1}
        (required, b1) <- contractSteps (buildRules b) False env ins deeper
        (promised, b2) <- contractSteps (buildRules b) True env outs b1
        pure (required ++ promised, b2{buildInline = buildInline b})
    | otherwise = pure ([], b)
  where
    argOperands = [op | ref <- refs, Just op <- [refOperandOf b ref]]


check :: Integer -> MirValue -> MirValue -> MirValue
check relation a b = step "Check" [("relation", MInt relation), ("left", a), ("right", b)]

-- The indexing preconditions must be proved before the pure application is
-- introduced, including when get occurs inside a proof expression.
getSteps :: Integer -> MirValue -> MirValue -> Build -> Maybe ([MirValue], Build)
getSteps dest listRef indexRef b0 = do
    (zero, b1) <- operand (M.Const (M.CInt 0)) b0
    let (i, b2) = fresh b1
        lengthLocal = negate i - 1
        lengthRef = record "ValueRef::Local" [("local", MInt lengthLocal)]
        size = step "ApplyFresh" [("local", MInt lengthLocal), ("function", MInt (-13)), ("arguments", MList [listRef])]
        get = step "ApplyFresh" [("local", MInt dest), ("function", MInt (-14)), ("arguments", MList [listRef, indexRef])]
    pure ([size, withNote "index >= 0" (check 3 zero indexRef), withNote "index < size(list)" (check 2 indexRef lengthRef), get], b2)

pushSteps :: Integer -> MirValue -> MirValue -> Build -> Maybe ([MirValue], Build)
pushSteps dest listRef valueRef b0 = do
    (zero, b1) <- operand (M.Const (M.CInt 0)) b0
    pure ([step "Push" [("local", MInt dest), ("list", listRef), ("value", valueRef), ("zero", zero)]], b1)

popSteps :: Integer -> MirValue -> Build -> Maybe ([MirValue], Build)
popSteps dest listRef b0 = do
    (zero, b1) <- operand (M.Const (M.CInt 0)) b0
    let (i, b2) = fresh b1
        local = negate i - 1
        sizeRef = record "ValueRef::Local" [("local", MInt local)]
        size = step "ApplyFresh" [("local", MInt local), ("function", MInt (-13)), ("arguments", MList [listRef])]
        pop = step "Pop" [("local", MInt dest), ("list", listRef)]
    pure ([size, withNote "size(list) > 0" (check 2 zero sizeRef), pop], b2)

arraySteps :: Integer -> MirValue -> MirValue -> Build -> Maybe ([MirValue], Build)
arraySteps dest lengthRef valueRef b0 = do
    (zero, b1) <- operand (M.Const (M.CInt 0)) b0
    let make = step "NewArray" [("local", MInt dest), ("length", lengthRef), ("value", valueRef)]
    pure ([check 3 zero lengthRef, make], b1)

lastSteps :: Integer -> MirValue -> Build -> Maybe ([MirValue], Build)
lastSteps dest listRef b0 = do
    (zero, b1) <- operand (M.Const (M.CInt 0)) b0
    pure ([withNote "size(list) > 0" (step "Last" [("local", MInt dest), ("list", listRef), ("zero", zero)])], b1)

-- last(list) in a proof: the element at size(list) - 1, the term the Last
-- step makes, with the check that the list is not empty kept as a check (an
-- assumed clause drops it, as it drops the bounds of a get)
proofLastSteps :: Integer -> MirValue -> Build -> Maybe ([MirValue], Build)
proofLastSteps dest listRef b0 = do
    (zero, b1) <- operand (M.Const (M.CInt 0)) b0
    (one, b2) <- operand (M.Const (M.CInt 1)) b1
    let (si, b3) = fresh b2
        sizeLocal = negate si - 1
        (ii, b4) = fresh b3
        indexLocal = negate ii - 1
        localRef' l = record "ValueRef::Local" [("local", MInt l)]
    pure
        ( [ step "ApplyFresh" [("local", MInt sizeLocal), ("function", MInt (-13)), ("arguments", MList [listRef])]
          , withNote "size(list) > 0" (check 2 zero (localRef' sizeLocal))
          , step "ApplyFresh" [("local", MInt indexLocal), ("function", MInt (-2)), ("arguments", MList [localRef' sizeLocal, one])]
          , step "ApplyFresh" [("local", MInt dest), ("function", MInt (-14)), ("arguments", MList [listRef, localRef' indexLocal])]
          ]
        , b4 )

-- A function's output contract, with the names its input contract defines
-- (`define s = size(l);` there is s here too)
ensuresOf :: M.FunctionSpec -> [ValidationStatement]
ensuresOf spec = [clause | clause@(AssignProofVar _ _) <- M.specRequires spec] ++ M.specEnsures spec

-- The functions whose result the world gives: they read the input or the
-- arguments, or add a byte to the path or to the file being stored, or store
-- it, or name one that does. A proof cannot name one (it has no one value).
-- A function that only allocates is not one of them; its calls are new values
-- all the same, so the allocating operations of `M.readsWorldOp` are left out.
inputReadersOf :: Map.Map Name M.Function -> Set.Set Name
inputReadersOf = M.worldReadersBy (`elem` inputOps)
  where
    inputOps = [M.ReadByte, M.ArgCount, M.ArgByte, M.PathByte, M.FileLoad, M.FileByte, M.StoreByte, M.FileStore, M.Syscall0, M.Syscall1, M.Syscall2, M.Syscall3, M.Syscall4, M.Syscall5, M.Syscall6, M.RuntimeState, M.RawLoadInt, M.RawStoreInt, M.RawLoadByte, M.RawStoreByte]

-- The names a contract defines (define s = size(lst);), each as the term it
-- stands for, with the names defined before it put in
contractDefinitions :: [ValidationStatement] -> [(Variable, VariableProof)]
contractDefinitions = go Map.empty
  where
    go _ [] = []
    go subst (AssignProofVar var expr : rest) =
        let proof = substituteProof subst (exprToProof expr)
         in (var, proof) : go (Map.insert var proof subst) rest
    go subst (_ : rest) = go subst rest

-- A defined name is the value of its term where it is defined: the term is
-- computed there into a local of its own, and later proofs that name it read
-- that local (buildExports), so a change to what the term mentions after the
-- definition does not change it. With keepChecks false the checks a partial
-- expression would make are dropped (a contract's definitions at a call,
-- whose input contract has been checked).
defineLocal :: Bool -> M.Env -> ([[MirValue]], Build) -> (Variable, VariableProof) -> ([[MirValue]], Build)
defineLocal keepChecks env (acc, bb) (var, proof) = case proofOperand (Map.union env (buildExports bb)) proof bb of
    Just (prefix, ref, bb1) ->
        let (i, bb2) = fresh bb1
            l = negate i - 1
         in (((if keepChecks then prefix else filter termStep prefix) ++ [step "Assign" [("local", MInt l), ("value", ref)]]) : acc, bb2{buildExports = Map.insert var (M.Copy (M.Local (fromInteger l))) (buildExports bb2)})
    Nothing -> (acc, bb{buildExports = Map.delete var (buildExports bb)})
  where
    termStep (MData "ExecutionStep::ApplyFresh" _) = True
    termStep (MData "ExecutionStep::Assign" _) = True
    termStep _ = False

-- An invariant's own definitions put into the clauses after them: an
-- invariant is read all at once, so a name defined in it is its term there
expandDefinitions :: [ValidationStatement] -> [ValidationStatement]
expandDefinitions = go Map.empty
  where
    go _ [] = []
    go subst (AssignProofVar var expr : rest) = go (Map.insert var (substituteProof subst (exprToProof expr)) subst) rest
    go subst (ProofAssert p : rest) = ProofAssert (substituteProof subst p) : go subst rest
    go subst (other : rest) = other : go subst rest

-- The program's own statements, which the lowering names main (no function of
-- the program can have that name)
isProgramMain :: M.Function -> Bool
isProgramMain fn = M.fnName fn == "main" && null (M.fnParams fn)

-- The parameters (not lent for updating) that a function's body assigns to,
-- or writes through a reference: its output contract names the value each
-- was given, kept at entry
reassignedParamsWith :: Aliasing -> Storage -> Map.Map Name M.TypeDecl -> Map.Map Name M.Function -> M.Function -> [(Name, M.Local)]
reassignedParamsWith alias storage types functions fn =
    [ (name, p)
    | p <- M.fnParams fn
    , Just d <- [Map.lookup p (M.fnLocals fn)]
    , Just name <- [M.localName d]
    , name `notElem` M.specMutParams (M.fnSpec fn)
    , Set.member p changed
    -- (a held parameter, never assigned, changes only through its update reference: its contract speaks of what
    -- that reference is to after the call, which the caller sees; see heldParams)
    , p `notElem` held
    ]
  where
    held = map fst (fromMaybe [] (heldParams storage types functions fn))
    changed = Set.fromList (concatMap (changedBy alias) statements ++ concat [dest : staleAfter alias True dest | M.Call _ _ dest _ <- terminators] ++ concat (Map.elems (aliasCallChanges alias)))
    statements = concatMap M.blockStatements (Map.elems (M.fnBlocks fn))
    terminators = map M.blockTerminator (Map.elems (M.fnBlocks fn))

-- A lambda: the list whose element k is an expression of k (its index
-- variable), named by the expression and applied to the values of the names
-- the expression mentions, so the same expression of the same values is the
-- same list wherever it is made.
lambdaName :: Variable -> VariableProof -> String
lambdaName index t = "lambda:" ++ show (renameBound t)
  where
    renameBound p = case p of
        BVar v | v == index -> BVar "#"
        FApp f args -> FApp (renameBound f) (map renameBound args)
        other -> other

lambdaFree :: M.Env -> VariableProof -> [Name]
lambdaFree env t = nub (go t)
  where
    go p = case p of
        ATerm n -> case Map.lookup n env of
            Just (M.Const (M.CFn _)) -> []
            _ -> [n]
        FApp f args -> go f ++ concatMap go args
        _ -> []

lambdaOf :: M.Env -> Variable -> VariableProof -> Build -> Maybe ([MirValue], MirValue, Build)
lambdaOf env index t b0 = do
    let (fnId, b1) = namedFunction (lambdaName index t) b0
    (refs, b2) <- foldM (\(rs, bb) n -> do
        o <- Map.lookup n env
        (r, bb') <- operand o bb
        pure (rs ++ [r], bb')) ([], b1) (lambdaFree env t)
    let (i, b3) = fresh b2
        local = negate i - 1
        ref = record "ValueRef::Local" [("local", MInt local)]
    pure ([step "ApplyFresh" [("local", MInt local), ("function", MInt fnId), ("arguments", MList refs)]], ref, b3)

-- What each lambda the function has met says at an index: its element there
-- is its expression there. It is the lambda's definition, so it is assumed
-- wherever it is useful (no check of the expression's own reads is kept).
lambdaInstances :: M.Operand -> Build -> ([MirValue], Build)
lambdaInstances k b0 = foldl one ([], b0) (buildLambdas b0)
  where
    one (acc, bb) (_, index, t, env0) = case instantiate index t env0 bb of
        Just (more, bb') -> (acc ++ more, bb')
        Nothing -> (acc, bb)
    instantiate index t env0 bb = do
        (sM, refM, b1) <- lambdaOf env0 index t bb
        (sT, refT, b2) <- proofOperand (Map.insert index k env0) t b1
        (refK, b3) <- operand k b2
        let (i, b4) = fresh b3
            local = negate i - 1
            refG = record "ValueRef::Local" [("local", MInt local)]
            element = step "ApplyFresh" [("local", MInt local), ("function", MInt (-14)), ("arguments", MList [refM, refK])]
        pure (sM ++ filter termStep sT ++ [element, step "Assume" [("relation", MInt 0), ("left", refG), ("right", refT)]], b4)
    termStep (MData "ExecutionStep::ApplyFresh" _) = True
    termStep (MData "ExecutionStep::Assign" _) = True
    termStep _ = False

-- A forall that holds is kept by the path (an AssumeForall step), with the
-- values of the names it mentions copied where it is assumed (a later change
-- to them does not change what it said), and the validator uses it at the
-- elements a check that fails reads (saturate, in lib/validation/saturation.tersus). Its
-- terms are the template's nodes: the index, a copy or a literal, or a
-- function of earlier nodes. A forall whose terms need more than that (a
-- check of a divisor, a call that is not a function of its arguments) is not
-- kept, which only loses a fact.
registerForall :: M.Env -> VariableProof -> Build -> ([MirValue], Build)
registerForall _ (Forall _ _ _) b0
    | not (buildKeepForalls b0) || buildInline b0 > 0 = ([], b0)
registerForall env (Forall index guards body) b0 =
    let names = nub (concatMap (proofNamesIn env) (body : guards))
        copyOne (acc, newEnv, bb) n = case Map.lookup n env of
            Just o -> case operand o bb of
                Just (ref, bb1) ->
                    let (i, bb2) = fresh bb1
                        l = negate i - 1
                     in (step "Assign" [("local", MInt l), ("value", ref)] : acc, Map.insert n (M.Copy (M.Local (fromInteger l))) newEnv, bb2)
                Nothing -> (acc, newEnv, bb)
            Nothing -> (acc, newEnv, bb)
        (copiesNewestFirst, copiedEnv, b1) = foldl copyOne ([], Map.filter isFunctionConstant env, b0) names
        copies = reverse copiesNewestFirst
     in if not (all (`Map.member` copiedEnv) names)
            then ([], b0)
            else case forallTemplate index guards body copiedEnv b1 of
                Just (template, b2) -> (copies ++ [step "AssumeForall" [("template", template)]], b2)
                Nothing -> ([], b0)
  where
    isFunctionConstant (M.Const (M.CFn _)) = True
    isFunctionConstant _ = False
registerForall _ _ b0 = ([], b0)

forallTemplate :: Variable -> [VariableProof] -> VariableProof -> M.Env -> Build -> Maybe (MirValue, Build)
forallTemplate index guards body env0 b0 = do
    let (mi, b1) = fresh b0
        marker = negate mi - 1
        env1 = Map.insert index (M.Copy (M.Local (fromInteger marker))) env0
    (guardPartsNewestFirst, b2) <- foldM (\(acc, bb) g -> do
        (more, rel, bb') <- relationParts env1 g bb
        pure ((more, rel) : acc, bb')) ([], b1) guards
    let guardParts = reverse guardPartsNewestFirst
    (bodySteps, bodyRel, b3) <- relationParts env1 body b2
    start <- Just ([indexNode], Map.singleton marker (0 :: Int))
    built <- foldM addStep start (concatMap fst guardParts ++ bodySteps)
    (guardRecordsNewestFirst, built') <- foldM (\(rs, acc) (_, rel) -> do
        (r, acc') <- relationRecord acc rel
        pure (r : rs, acc')) ([], built) guardParts
    let guardRecords = reverse guardRecordsNewestFirst
    (bodyRecord, (nodes, _)) <- relationRecord built' bodyRel
    let (tid, b4) = fresh b3
    pure (record "ForallTemplate" [("id", MInt tid), ("nodes", MList nodes), ("guards", MList guardRecords), ("body", bodyRecord)], b4)
  where
    termZero = record "ValueRef::Term" [("term", MInt 0)]
    indexNode = record "TemplateNode" [("kind", MInt 0), ("function", MInt 0), ("value", termZero), ("arguments", MList [])]
    valueNode ref = record "TemplateNode" [("kind", MInt 1), ("function", MInt 0), ("value", ref), ("arguments", MList [])]
    appNode f ns = record "TemplateNode" [("kind", MInt 2), ("function", MInt f), ("value", termZero), ("arguments", MList (map (MInt . toInteger) ns))]
    nodeOfRef (nodes, table) ref = case ref of
        MData "ValueRef::Local" [("local", MInt l)] | Just n <- Map.lookup l table -> Just (n, (nodes, table))
        MData "ValueRef::Local" _ -> Just (length nodes, (nodes ++ [valueNode ref], table))
        MData "ValueRef::Term" _ -> Just (length nodes, (nodes ++ [valueNode ref], table))
        _ -> Nothing
    addStep acc s0 = case s0 of
        MData "ExecutionStep::ApplyFresh" fields -> do
            MInt l <- lookup "local" fields
            MInt f <- lookup "function" fields
            MList args <- lookup "arguments" fields
            (argNodes, (nodes, table)) <- foldM (\(ns, a) r -> do
                (n, a') <- nodeOfRef a r
                pure (ns ++ [n], a')) ([], acc) args
            pure (nodes ++ [appNode f argNodes], Map.insert l (length nodes) table)
        MData "ExecutionStep::Assign" fields -> do
            MInt l <- lookup "local" fields
            r <- lookup "value" fields
            (n, (nodes, table)) <- nodeOfRef acc r
            pure (nodes, Map.insert l n table)
        -- (what a term's builtin contract adds is a fact the template does without)
        MData "ExecutionStep::Assume" _ -> Just acc
        _ -> Nothing
    relationRecord acc (kind, l, r) = do
        (ln, acc1) <- nodeOfRef acc l
        (rn, acc2) <- nodeOfRef acc1 r
        pure (record "TemplateRelation" [("relation", MInt kind), ("left", MInt (toInteger ln)), ("right", MInt (toInteger rn))], acc2)
    relationParts env (FApp (CTerm (VFunct _ _ _ (BuiltinFunct (Rel r)) _)) [x, y]) bx = do
        (sx, rx, bx1) <- proofOperand env x bx
        (sy, ry, bx2) <- proofOperand env y bx1
        let rel = case r of
                Eq -> (0, rx, ry)
                NotEq -> (1, rx, ry)
                Lt -> (2, rx, ry)
                LtEq -> (3, rx, ry)
                Gt -> (2, ry, rx)
                GtEq -> (3, ry, rx)
        pure (sx ++ sy, rel, bx2)
    relationParts _ _ _ = Nothing

proofNamesIn :: M.Env -> VariableProof -> [Name]
proofNamesIn env p = case p of
    ATerm n -> case Map.lookup n env of
        Just (M.Const (M.CFn _)) -> []
        _ -> [n]
    FApp f args -> proofNamesIn env f ++ concatMap (proofNamesIn env) args
    _ -> []

-- The instances, at an index, of what the function knows of lambdas
indexInstances :: M.Operand -> Build -> ([MirValue], Build)
indexInstances = lambdaInstances

-- The indexes a proof reads elements at, as operands (a number or a name)
proofIndexes :: M.Env -> VariableProof -> [M.Operand]
proofIndexes env p = case p of
    FApp (CTerm (VFunct _ _ _ (BuiltinFunct Get) _)) [list, idx] -> indexOf idx ++ proofIndexes env list ++ proofIndexes env idx
    FApp (CTerm (VFunct _ _ _ (BuiltinFunct First) _)) [list] -> M.Const (M.CInt 0) : proofIndexes env list
    -- (a type's own get, String::get, reads its sequence at the index too)
    FApp (ATerm name) [x, idx] | reverse (takeWhile (/= ':') (reverse name)) == "get" -> indexOf idx ++ proofIndexes env x ++ proofIndexes env idx
    FApp f args -> proofIndexes env f ++ concatMap (proofIndexes env) args
    _ -> []
  where
    indexOf (CTerm (VInt n)) = [M.Const (M.CInt n)]
    indexOf (ATerm n) = maybe [] (: []) (Map.lookup n env)
    indexOf _ = []

setSteps :: Integer -> MirValue -> MirValue -> MirValue -> Build -> Maybe ([MirValue], Build)
setSteps dest listRef indexRef valueRef b0 = do
    let (i, b1) = fresh b0
    (bounds, b2) <- getSteps (negate i - 1) listRef indexRef b1
    let update = step "Set" [("local", MInt dest), ("list", listRef), ("index", indexRef), ("value", valueRef)]
    pure (bounds ++ [update], b2)

-- The operand a step's value reference names, where it names a local
-- or a literal: what a contract is bound with at a call.
refOperandOf :: Build -> MirValue -> Maybe M.Operand
refOperandOf b (MData "ValueRef::Local" fields) = case lookup "local" fields of
    Just (MInt n) -> Just (M.Copy (M.Local (fromInteger n)))
    _ -> Nothing
refOperandOf b (MData "ValueRef::Term" fields) = case lookup "term" fields of
    Just (MInt t) -> case [c | (c, i) <- literalIds b, i == t] of
        c : _ -> Just (M.Const c)
        [] -> Nothing
    _ -> Nothing
refOperandOf _ _ = Nothing

-- What a call in a proof is worth beyond the call application itself:
-- the callee's ensures, with its parameters bound to the argument
-- terms and its result to the application's term, as a call in the
-- code is worth. One level only: a contract whose proofs call again
-- leaves those inner calls as applications.
proofCallFacts :: Name -> [MirValue] -> Integer -> Build -> Maybe ([MirValue], Build)
proofCallFacts callee refs result b
    | Just fn <- Map.lookup callee (buildFunctions b)
    , M.specTermination (M.fnSpec fn) == Just MayDiverge = Nothing
    | buildInline b > 0 = pure ([], b)
    | Just fn <- Map.lookup callee (buildFunctions b)
    , length argOperands == length argRefs
    , let params = take (length (M.fnParams fn) - length (M.fnSizeParams fn)) (M.fnParams fn)
    , length params == length argRefs = do
        let bindings = Map.fromList (zip params argOperands)
            substitute op = case op of
                M.Copy l | Just replacement <- Map.lookup l bindings -> replacement
                M.Move l | Just replacement <- Map.lookup l bindings -> replacement
                _ -> op
            env = Map.insert "return" (M.Copy (M.Local (fromInteger result))) (Map.map substitute (M.specEnv (M.fnSpec fn)))
            deeper = b{buildInline = buildInline b + 1}
        (required, b1) <- contractSteps (buildRules b) False env (M.specRequires (M.fnSpec fn)) deeper
        (promised, b2) <- contractSteps (buildRules b) True env (ensuresOf (M.fnSpec fn)) b1
        -- (a check function named outside the body of a copy also brings its impl's contract: a concrete caller may use what
        -- the impl promises, and a check function proves the trait's contract from it; a copy knows the trait's alone)
        (implFacts, b3) <- case validatorSymbol callee of
            impl | impl /= callee, not (buildCopy b), Map.member impl (buildFunctions b) -> proofCallFacts impl refs result b2{buildInline = buildInline b}
            _ -> pure ([], b2)
        pure (required ++ promised ++ implFacts, b3{buildInline = buildInline b})
    | otherwise = pure ([], b)
  where
    argOperands = [op | ref <- refs, Just op <- [refOperandOf b ref]]
    argRefs = refs

proofCheck :: M.Env -> VariableProof -> Build -> Maybe ([MirValue], MirValue, Build)
proofCheck env (FApp (CTerm (VFunct _ _ _ (BuiltinFunct (Rel r)) _)) [a, b]) b0 = do
    (leftSteps, x, b1) <- proofOperand env a b0
    (rightSteps, y, b2) <- proofOperand env b b1
    let (kind, left, right) = case r of
            Eq -> (0, x, y)
            NotEq -> (1, x, y)
            Lt -> (2, x, y)
            LtEq -> (3, x, y)
            Gt -> (2, y, x)
            GtEq -> (3, y, x)
    pure (leftSteps ++ rightSteps, check kind left right, b2)
-- A bounded forall is checked by universal generalisation: the index is
-- havoced to a fresh term, the guards are assumed for it, and the body is
-- checked. (Using such a fact at a particular index is not modelled yet.)
proofCheck env (Forall index guards body) b0 = do
    let (i, b1) = fresh b0
        local = negate i - 1
        env' = Map.insert index (M.Copy (M.Local (fromInteger local))) env
        havoc = step "Havoc" [("local", MInt local)]
        assumeGuard (steps, b) guard = do
            (prefix, checked, b') <- proofCheck env' guard b
            if all totalStep prefix then Just () else Nothing
            assumed <- case checked of
                MData "ExecutionStep::Check" fields -> Just (MData "ExecutionStep::Assume" fields)
                _ -> Nothing
            pure (steps ++ prefix ++ [assumed], b')
        totalStep (MData "ExecutionStep::ApplyFresh" _) = True
        totalStep _ = False
    (guardSteps, b2a) <- foldM assumeGuard ([], b1) guards
    let (instances, b2) = indexInstances (M.Copy (M.Local (fromInteger local))) b2a
    (bodyPrefix, checked, b3) <- proofCheck env' body b2
    -- Nothing the check learns is kept: an index whose guards cannot hold
    -- (an empty range) proves anything inside it.
    pure ([], step "Scoped" [("steps", MList (havoc : guardSteps ++ instances ++ bodyPrefix ++ [checked]))], b3)
proofCheck env (FApp (CTerm (VFunct _ _ _ (BuiltinFunct (Is variantName)) _)) [arg]) b0 = do
    (prefix, value, b1) <- proofOperand env arg b0
    let (familyId, b2) = namedFunction ("enum:" ++ takeWhile (/= ':') variantName) b1
        (constructorId, b3) = namedFunction ("variant:" ++ variantName) b2
        require = step "RequireVariant" [("object", value), ("family", MInt familyId), ("constructor", MInt constructorId)]
    pure (prefix, require, b3)
proofCheck _ _ _ = Nothing

-- A forall over the elements of two lists, assumed as one fact (function
-- -30) that the checker instantiates: `forall j in lo..hi: get(a, j) =
-- get(b, j)`. An index the guards exclude (`j != i`: the one slot an
-- operation changed) splits the range at that index: one fact below it
-- and one above it, so nothing is claimed of the changed slot.
forallFactSteps :: M.Env -> VariableProof -> Build -> Maybe ([MirValue], Build)
forallFactSteps env (Forall index guards body) b0
    | otherwise = case body of
    FApp (CTerm (VFunct _ _ _ (BuiltinFunct (Rel Eq)) _)) [x, y]
        | Just (a1, base, c) <- constSide x y -> emitConst a1 base c
        | Just (a1, base, c) <- constSide y x -> emitConst a1 base c
      where
        constSide g c = do
            (list, off) <- getParts g
            if mentionsIndex c then Nothing else Just ()
            Just (list, maybe (CTerm (VInt 0)) id off, c)
        emitConst a1 base c = do
            if any excluded guards then Nothing else Just ()
            lo <- guardLo
            hi <- guardHi
            (sA, refA, b1) <- proofOperand env a1 b0
            (sC, refC, b2) <- proofOperand env c b1
            (sLo, refLo, b3) <- proofOperand env lo b2
            (sHi, refHi, b4) <- proofOperand env hi b3
            (sBase, refBase, b5) <- proofOperand env base b4
            let (i, b6) = fresh b5
                local = negate i - 1
                apply = step "ApplyFresh" [("local", MInt local), ("function", MInt (-32)), ("arguments", MList [refA, refLo, refHi, refBase, refC])]
            pure (sA ++ sC ++ sLo ++ sHi ++ sBase ++ [apply], b6)
    -- get(l, j) = an expression of j that is not an element of a list at j
    -- (get(a, j) + get(b, j), say): the expression is the element j of a list
    -- of its own, a lambda (lambdaOf), so the fact is one between two lists'
    -- elements; each time a proof reads an element, the lambda's element there
    -- is said to be the expression there (lambdaInstances)
    FApp (CTerm (VFunct _ _ _ (BuiltinFunct (Rel Eq)) _)) [x, y]
        | Just (a1, base, t) <- lambdaSide x y -> emitLambda a1 base t
        | Just (a1, base, t) <- lambdaSide y x -> emitLambda a1 base t
      where
        lambdaSide g t = do
            (list, off) <- getParts g
            if mentionsIndex t && not (isJust (getParts t)) then Just () else Nothing
            Just (list, maybe (CTerm (VInt 0)) id off, t)
        emitLambda a1 base t = do
            if any excluded guards then Nothing else Just ()
            lo <- guardLo
            hi <- guardHi
            (sA, refA, b1) <- proofOperand env a1 b0
            (sM, refM, b2) <- lambdaOf env index t b1
            (sLo, refLo, b3) <- proofOperand env lo b2
            (sHi, refHi, b4) <- proofOperand env hi b3
            (sBase, refBase, b5) <- proofOperand env base b4
            let (i, b6) = fresh b5
                local = negate i - 1
                apply = step "ApplyFresh" [("local", MInt local), ("function", MInt (-30)), ("arguments", MList [refA, refM, refLo, refHi, refBase])]
                (fnId, _) = namedFunction (lambdaName index t) b6
            pure (sA ++ sM ++ sLo ++ sHi ++ sBase ++ [apply], b6{buildLambdas = (fnId, index, t, env) : buildLambdas b6})
    FApp (CTerm (VFunct _ _ _ (BuiltinFunct (Rel Eq)) _)) [x, y]
        | Just (a1, base, a2, delta, mode) <- shiftSide x y -> emitShift a1 base a2 delta mode
        | Just (a1, base, a2, delta, mode) <- shiftSide y x -> emitShift a1 base a2 delta mode
      where
        shiftSide g e = do
            (listA, off) <- getParts g
            (listB, delta, mode) <- shiftParts e
            Just (listA, maybe (CTerm (VInt 0)) id off, listB, delta, mode)
        shiftParts (FApp (CTerm (VFunct _ _ _ (BuiltinFunct Plus) _)) [g, d]) = do
            (listB, off) <- getParts g
            if off == Nothing && not (mentionsIndex d) then Just () else Nothing
            Just (listB, d, 0)
        shiftParts (FApp (CTerm (VFunct _ _ _ (BuiltinFunct Plus) _)) [d, g]) = do
            (listB, off) <- getParts g
            if off == Nothing && not (mentionsIndex d) then Just () else Nothing
            Just (listB, d, 0)
        shiftParts (FApp (CTerm (VFunct _ _ _ (BuiltinFunct Minus) _)) [g, d]) = do
            (listB, off) <- getParts g
            if off == Nothing && not (mentionsIndex d) then Just () else Nothing
            Just (listB, d, 1)
        shiftParts _ = Nothing
        emitShift a1 base a2 delta mode = do
            if any excluded guards then Nothing else Just ()
            lo <- guardLo
            hi <- guardHi
            (sA, refA, b1) <- proofOperand env a1 b0
            (sB, refB, b2) <- proofOperand env a2 b1
            (sLo, refLo, b3) <- proofOperand env lo b2
            (sHi, refHi, b4) <- proofOperand env hi b3
            (sBase, refBase, b5) <- proofOperand env base b4
            (sD, refD, b6) <- proofOperand env delta b5
            (sM, refM, b7) <- proofOperand env (CTerm (VInt mode)) b6
            let (i, b8) = fresh b7
                local = negate i - 1
                apply = step "ApplyFresh" [("local", MInt local), ("function", MInt (-33)), ("arguments", MList [refA, refB, refLo, refHi, refBase, refD, refM])]
            pure (sA ++ sB ++ sLo ++ sHi ++ sBase ++ sD ++ sM ++ [apply], b8)
    FApp (CTerm (VFunct _ _ _ (BuiltinFunct (Rel Eq)) _)) [x, y] -> do
        (listL, offL) <- getParts x
        (listR, offR) <- getParts y
        (a1, a2, base) <- case (offL, offR) of
            (Nothing, Nothing) -> Just (listL, listR, CTerm (VInt 0))
            (Just e, Nothing) -> Just (listL, listR, e)
            (Nothing, Just e) -> Just (listR, listL, e)
            (Just _, Just _) -> Nothing
        lo <- guardLo
        hi <- guardHi
        (sA, refA, b1) <- proofOperand env a1 b0
        (sB, refB, b2) <- proofOperand env a2 b1
        (sLo, refLo, b3) <- proofOperand env lo b2
        (sHi, refHi, b4) <- proofOperand env hi b3
        (sBase, refBase, b5) <- proofOperand env base b4
        let (i, b6) = fresh b5
            local = negate i - 1
            apply = step "ApplyFresh" [("local", MInt local), ("function", MInt (-30)), ("arguments", MList [refA, refB, refLo, refHi, refBase])]
            baseSteps = sA ++ sB ++ sLo ++ sHi ++ sBase
        case exclusionProof of
            Just excl -> do
                (sE, refE, c1) <- proofOperand env excl b5
                (sOne, refOne, c2) <- proofOperand env (CTerm (VInt 1)) c1
                let (pi, c3) = fresh c2
                    plocal = negate pi - 1
                    plus = step "ApplyFresh" [("local", MInt plocal), ("function", MInt (-1)), ("arguments", MList [refE, refOne])]
                    (i1, c4) = fresh c3
                    below = step "ApplyFresh" [("local", MInt (negate i1 - 1)), ("function", MInt (-30)), ("arguments", MList [refA, refB, refLo, refE, refBase])]
                    (i2, c5) = fresh c4
                    above = step "ApplyFresh" [("local", MInt (negate i2 - 1)), ("function", MInt (-30)), ("arguments", MList [refA, refB, record "ValueRef::Local" [("local", MInt plocal)], refHi, refBase])]
                pure (baseSteps ++ sE ++ sOne ++ [plus, below, above], c5)
            Nothing
                | any excluded guards -> Nothing
                | otherwise -> pure (baseSteps ++ [apply], b6)
    FApp (CTerm (VFunct _ _ _ (BuiltinFunct (Rel NotEq)) _)) [x, y] -> do
        if any excluded guards then Nothing else Just ()
        (a1, base) <- getArg x
        if indexOf x == Just index && not (mentionsIndex y) then Just () else Nothing
        lo <- guardLo
        hi <- guardHi
        (sA, refA, b1) <- proofOperand env a1 b0
        (sC, refC, b2) <- proofOperand env y b1
        (sLo, refLo, b3) <- proofOperand env lo b2
        (sHi, refHi, b4) <- proofOperand env hi b3
        (sBase, refBase, b5) <- proofOperand env base b4
        let (i, b6) = fresh b5
            local = negate i - 1
            apply = step "ApplyFresh" [("local", MInt local), ("function", MInt (-31)), ("arguments", MList [refA, refLo, refHi, refBase, refC])]
        pure (sA ++ sC ++ sLo ++ sHi ++ sBase ++ [apply], b6)
    _ -> Nothing
  where
    getParts (FApp (CTerm (VFunct _ _ _ (BuiltinFunct Get) _)) [list, idx]) = case idx of
        BVar i -> if i == index then Just (list, Nothing) else Nothing
        FApp (CTerm (VFunct _ _ _ (BuiltinFunct Plus) _)) [e, BVar i] -> if i == index && not (mentionsIndex e) then Just (list, Just e) else Nothing
        FApp (CTerm (VFunct _ _ _ (BuiltinFunct Plus) _)) [BVar i, e] -> if i == index && not (mentionsIndex e) then Just (list, Just e) else Nothing
        _ -> Nothing
    getParts _ = Nothing
    excluded (FApp (CTerm (VFunct _ _ _ (BuiltinFunct (Rel NotEq)) _)) [BVar i, _]) = i == index
    excluded (FApp (CTerm (VFunct _ _ _ (BuiltinFunct (Rel NotEq)) _)) [_, BVar i]) = i == index
    excluded _ = False
    exclusionProof = case [e | FApp (CTerm (VFunct _ _ _ (BuiltinFunct (Rel NotEq)) _)) [BVar i, e] <- guards, i == index, not (mentionsIndex e)] ++ [e | FApp (CTerm (VFunct _ _ _ (BuiltinFunct (Rel NotEq)) _)) [e, BVar i] <- guards, i == index, not (mentionsIndex e)] of
        e : _ -> Just e
        [] -> Nothing
    mentionsIndex (BVar i) = i == index
    mentionsIndex (FApp f args) = mentionsIndex f || any mentionsIndex args
    mentionsIndex _ = False
    indexOf (FApp (CTerm (VFunct _ _ _ (BuiltinFunct Get) _)) [_, idx]) = case idx of
        BVar i -> Just i
        FApp (CTerm (VFunct _ _ _ (BuiltinFunct Plus) _)) [_, BVar i] -> Just i
        FApp (CTerm (VFunct _ _ _ (BuiltinFunct Plus) _)) [BVar i, _] -> Just i
        _ -> Nothing
    indexOf _ = Nothing
    -- get(a, base + j) or get(a, j): the list and the offset of the index
    getArg (FApp (CTerm (VFunct _ _ _ (BuiltinFunct Get) _)) [list, idx]) = case idx of
        BVar i -> Just (list, CTerm (VInt 0))
        FApp (CTerm (VFunct _ _ _ (BuiltinFunct Plus) _)) [e, BVar i] -> if mentions e then Nothing else Just (list, e)
        FApp (CTerm (VFunct _ _ _ (BuiltinFunct Plus) _)) [BVar i, e] -> if mentions e then Nothing else Just (list, e)
        _ -> Nothing
      where
        mentions (BVar i) = i == index
        mentions (FApp f args) = mentions f || any mentions args
        mentions _ = False
    getArg _ = Nothing
    guardLo = case [e | FApp (CTerm (VFunct _ _ _ (BuiltinFunct (Rel GtEq)) _)) [BVar i, e] <- guards, i == index] ++ [e | FApp (CTerm (VFunct _ _ _ (BuiltinFunct (Rel Lt)) _)) [e, BVar i] <- guards, i == index] of
        e : _ -> Just e
        [] -> Nothing
    guardHi = case [e | FApp (CTerm (VFunct _ _ _ (BuiltinFunct (Rel Lt)) _)) [BVar i, e] <- guards, i == index] ++ [e | FApp (CTerm (VFunct _ _ _ (BuiltinFunct (Rel Gt)) _)) [e, BVar i] <- guards, i == index] of
        e : _ -> Just e
        [] -> Nothing
forallFactSteps _ _ _ = Nothing

fnContractSpec :: Storage -> [Type] -> Type -> FnContract -> Maybe ([ValidationStatement], [ValidationStatement])
fnContractSpec storage args result contract = do
    let names = fnParamNames contract
        named = filter (not . null) names
        params = Map.fromList (filter (not . null . fst) (zip names (map unref args)))
    guard (length args == length names && length (nub named) == length named && "return" `notElem` named)
    (,) <$> clauses params (fnRequires contract) <*> clauses (Map.insert "return" result params) (fnEnsures contract)
  where
    clauses env = traverse $ \(FnClause tokens) -> do
        -- Only relational assertions reach contractSteps as assumptions.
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

localTypeOf :: M.Function -> M.Local -> Maybe Type
localTypeOf fn l = M.localType <$> Map.lookup l (M.fnLocals fn)

boxedLoan :: Type -> Maybe (Bool, Type)
boxedLoan (TRef (TBoxedClosure False signature)) = Just (False, signature)
boxedLoan (TMutRef (TBoxedClosure mutable signature)) = Just (mutable, signature)
boxedLoan _ = Nothing

fnValueSignature :: Storage -> Map.Map Name M.TypeDecl -> Type -> Maybe ([Type], Type, FnContract, [ValidationStatement], [ValidationStatement])
fnValueSignature storage types ty = do
    (args, result, contract) <- fnValueType ty
    -- The type does not say where an escaping reference comes from, nor how to version an update.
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
        go seen (ty : rest) = case ty of
            TBlock{} -> False
            TUninit t -> go seen (t : rest)
            TArrayOf t _ -> go seen (t : rest)
            TNamed base namedArgs ->
                let name = instanceName base namedArgs
                    argTypes = [t | ArgType t <- namedArgs]
                 in declarationFree seen name base (argTypes ++ rest)
            TVariant name -> declarationFree seen name (takeWhile (/= ':') name) rest
            _ -> go seen rest
        declarationFree seen name base rest
            | Set.member name seen = go seen rest
            | otherwise = case Map.lookup name types <|> Map.lookup base types of
                Just (M.StructDecl fields) -> go (Set.insert name seen) (map snd fields ++ rest)
                Just (M.EnumDecl variants) -> go (Set.insert name seen) ([snd f | (_, fs) <- variants, f <- fs] ++ rest)
                Nothing -> base /= "" && base `elem` [storageList storage, storageBox storage] && go (Set.insert name seen) rest

indirectCall :: Map.Map Name M.TypeDecl -> Rules -> M.Function -> M.Local -> [M.Operand] -> M.Local -> Build -> Maybe ([MirValue], Build)
indirectCall types rules caller callee args dest b0 = do
    ty <- localTypeOf caller callee
    let signature = maybe ty snd (boxedLoan ty)
    (parameters, _, contract, requires, ensures) <- fnValueSignature (buildStorage b0) types signature
    guard (length args == length parameters)
    (snaps, b1) <- foldM snapshot ([], b0) args
    let env = Map.fromList [(name, M.Copy local) | (name, (local, _)) <- zip (fnParamNames contract) snaps, not (null name)]
        resultEnv = Map.insert "return" (M.Copy dest) env
    (checks, b2) <- contractSteps rules False env requires b1
    (posts, b3) <- contractSteps rules True resultEnv ensures b2
    (value, b4) <- operand (M.Copy callee) b3
    pure (step "RequireDefined" [("value", value)] : map snd snaps ++ checks ++ [step "Havoc" [("local", MInt (localNum dest))]] ++ posts, b4)
  where
    snapshot (snaps, b) arg = do
        (value, b1) <- operand arg b
        let (local, _, b2) = temporary b1
        pure (snaps ++ [(local, step "Assign" [("local", MInt (localNum local)), ("value", value)])], b2)

-- Evaluate total expressions before assuming a clause. The reference can
-- assume partial expressions without proving their safety, so decline those
-- rather than treating an unproved safety check as a validation failure.
contractSteps :: Rules -> Bool -> M.Env -> [ValidationStatement] -> Build -> Maybe ([MirValue], Build)
contractSteps rules assume env clauses b0 = do
    (chunks, _, b) <- foldM add ([], Map.empty, b0) clauses
    pure (concat (reverse chunks), b)
  where
    add (chunks, subst, b) clause = case clause of
        ProofAssert proof
            | assume, Just (fsteps, b') <- forallFactSteps env (substituteProof subst proof) b -> let (kept, b'') = registerForall env (substituteProof subst proof) b' in pure ((fsteps ++ kept) : chunks, subst, b'')
            -- A forall that is not one of the fact shapes is assumed as
            -- nothing: the havoced-instance encoding assumes the guards
            -- for one index, and an index whose guards cannot hold would
            -- make the whole context contradictory.
            | assume, Forall _ _ _ <- substituteProof subst proof -> let (kept, b') = registerForall env (substituteProof subst proof) b in pure (kept : chunks, subst, b')
            | otherwise -> do
                (prefix, checked0, b') <- proofCheck env (substituteProof subst proof) b
                let checked = if assume then checked0 else notedProof proof checked0
                if not assume || callsFunction env (substituteProof subst proof) || all droppable prefix then Just () else Nothing
                encoded <- if assume then case checked of
                    MData "ExecutionStep::Check" fields -> Just (MData "ExecutionStep::Assume" fields)
                    MData "ExecutionStep::RequireVariant" fields -> Just (MData "ExecutionStep::AssumeVariant" (fields ++ [("matches", MBool True)]))
                    _ -> Nothing
                  else Just checked
                pure (((if assume && not (callsFunction env (substituteProof subst proof)) then filter keptStep prefix else prefix) ++ [encoded]) : chunks, subst, b')
        AssignProofVar var expr -> pure (chunks, Map.insert var (substituteProof subst (exprToProof expr)) subst, b)
        Rewrite rule -> do
            -- (a rule's arguments are terms: a forall is not one)
            case substituteRule subst rule of
                UserRewrite _ args | any proofHasForall args -> Nothing
                _ -> Just ()
            (more, b') <- if assume then assumeRule (substituteRule subst rule) b else rewriteSteps rules env (substituteRule subst rule) b
            pure (more : chunks, subst, b')
        _ -> Nothing
    assumeRule (UserRewrite name args) b = assumeRewrite (UserRewrite name args) b
    assumeRule (CheckRel proof) b = assumeProof proof b
    assumeRule (CheckGtZero proof) b = assumeProof (FApp (CTerm (builtinFunct (Rel Gt))) [proof, CTerm (VInt 0)]) b
    assumeRule (Refl proof) b = assumeProof (FApp eqVarProof [proof, proof]) b
    assumeRule (Eval _) b = Just ([], b)
    assumeRule EvalAll b = Just ([], b)
    assumeRule _ _ = Nothing
    assumeProof (Forall _ _ _) b = pure ([], b)
    assumeProof proof b = do
        (prefix, checked, b') <- proofCheck env proof b
        if all droppable prefix then Just () else Nothing
        encoded <- case checked of
            MData "ExecutionStep::Check" fields -> Just (MData "ExecutionStep::Assume" fields)
            _ -> Nothing
        pure (filter keptStep prefix ++ [encoded], b')
    -- A clause list that is itself assumed assumes a rewrite's inputs too:
    -- they are part of the same hypothesis.
    assumeRewrite (UserRewrite name args) b0 = do
        (params, ins, outs, _) <- Map.lookup name rules
        if length params == length args then Just () else Nothing
        let substIn = buildSubst (Map.fromList (zip params args)) ins
        inClauses <- instantiate substIn ins
        (s1, b1) <- contractSteps rules True env inClauses b0
        let substOut = buildSubst substIn outs
        outClauses <- instantiate substOut outs
        (s2, b2) <- contractSteps rules True env outClauses b1
        pure (s1 ++ s2, b2)
    assumeRewrite _ _ = Nothing
    totalStep (MData "ExecutionStep::ApplyFresh" _) = True
    totalStep _ = False
    -- An assumed clause may mention a partial expression (a get, a division):
    -- the reference assumes it without proving it safe, so its safety checks
    -- are dropped rather than required. Anything else unmodelled declines.
    keptStep (MData "ExecutionStep::Havoc" _) = True
    keptStep (MData "ExecutionStep::Assign" _) = True
    keptStep (MData "ExecutionStep::AssumeForall" _) = True
    keptStep (MData "ExecutionStep::Assume" _) = True
    keptStep value = totalStep value
    droppable value = keptStep value || case value of
        MData "ExecutionStep::Check" _ -> True
        MData "ExecutionStep::RequireVariant" _ -> True
        _ -> False
    -- A clause that calls a program function: what the call needs (the
    -- callee's requires) is an obligation wherever the clause is used,
    -- assumed or checked, so the checks the call produced are kept.
    callsFunction env proof = case proof of
        FApp (ATerm name) _ -> isCall name
        FApp (CTerm (VFunct _ _ _ (BuiltinFunct (Rel _)) _)) [x, y] -> callsFunction env x || callsFunction env y
        FApp f args -> callsFunction env f || any (callsFunction env) args
        Forall _ _ body -> callsFunction env body
        _ -> False
      where
        isCall name = case Map.lookup name env of
            Just (M.Const (M.CFn _)) -> True
            _ -> case [key | (key, M.Const (M.CFn _)) <- Map.toList env, sourceSuffix key == name] of
                [_] -> True
                _ -> False
        sourceSuffix key = case break (== ':') (reverse key) of
            (revSuffix, ':' : ':' : _) -> reverse revSuffix
            _ -> key

-- A rewrite rule: its parameters, input clauses, output clauses, and (for a
-- proof, not an axiom) the body that is checked once, generically.
type Rule = ([Variable], [ValidationStatement], [ValidationStatement], Maybe [ValidationStatement])

type Rules = Map.Map Variable Rule

collectRules :: M.Program -> Maybe Rules
collectRules program
    | length names /= length (nub names) = Nothing
    | otherwise = Just (Map.union programRules stdRules)
  where
    fns = M.progMain program : Map.elems (M.progFunctions program)
    found = [(name, rule) | fn <- fns, blk <- Map.elems (M.fnBlocks fn), stmt <- M.blockStatements blk, (name, rule) <- ruleOf stmt]
    names = map fst found
    programRules = Map.fromList found
    ruleOf (M.Ghost _ (M.GhostProof name args ins outs body)) = [(name, (args, ins, outs, Just body))]
    ruleOf (M.Ghost _ (M.GhostAxiom name args ins outs)) = [(name, (args, ins, outs, Nothing))]
    ruleOf _ = []
    stdRules = Map.fromList [(name, (args, ins, outs, Nothing)) | (name, AxiomRule args ins outs) <- Map.toList stdLibRuleCtx]

substituteProof :: Map.Map Variable VariableProof -> VariableProof -> VariableProof
substituteProof definitions proof = case proof of
    ATerm name -> Map.findWithDefault proof name definitions
    FApp function arguments -> FApp (substituteProof definitions function) (map (substituteProof definitions) arguments)
    Forall index guards body ->
        let scoped = Map.delete index definitions
         in Forall index (map (substituteProof scoped) guards) (substituteProof scoped body)
    _ -> proof

-- Definitions in a clause list, expanded in order against the bindings in
-- scope at their definition point (the semantics Ghost.defineProofRule gives
-- exported facts, expressed as translation).
buildSubst :: Map.Map Variable VariableProof -> [ValidationStatement] -> Map.Map Variable VariableProof
buildSubst bindings clauses = foldl add bindings [(var, expr) | AssignProofVar var expr <- clauses]
  where
    add m (var, expr) = Map.insert var (substituteProof m (exprToProof expr)) m

instantiate :: Map.Map Variable VariableProof -> [ValidationStatement] -> Maybe [ValidationStatement]
instantiate subst = fmap concat . traverse clause
  where
    clause (ProofAssert proof) = Just [ProofAssert (substituteProof subst proof)]
    clause (AssignProofVar _ _) = Just []
    clause (Assume proof) = Just [ProofAssert (substituteProof subst proof)]
    clause (Rewrite (CheckGtZero proof)) = Just [ProofAssert (FApp (CTerm (builtinFunct (Rel Gt))) [substituteProof subst proof, CTerm (VInt 0)])]
    clause (Rewrite (CheckRel proof)) = Just [ProofAssert (substituteProof subst proof)]
    clause (Rewrite _) = Nothing

substituteRule :: Map.Map Variable VariableProof -> RwRule -> RwRule
substituteRule subst (UserRewrite name args) = UserRewrite name (map (substituteProof subst) args)
substituteRule subst (Refl proof) = Refl (substituteProof subst proof)
substituteRule subst (CheckGtZero proof) = CheckGtZero (substituteProof subst proof)
substituteRule subst (CheckRel proof) = CheckRel (substituteProof subst proof)
substituteRule _ rule = rule

rewriteSteps :: Rules -> M.Env -> RwRule -> Build -> Maybe ([MirValue], Build)
rewriteSteps rules env (UserRewrite name args) b0 = do
    (params, ins, outs, _) <- Map.lookup name rules
    if length params == length args then Just () else Nothing
    -- (a rule's arguments are terms: a forall is not one)
    if any proofHasForall args then Nothing else Just ()
    let substIn = buildSubst (Map.fromList (zip params args)) ins
    inClauses <- instantiate substIn ins
    (checks, b1) <- contractSteps rules False env inClauses b0
    let substOut = buildSubst substIn outs
    outClauses <- instantiate substOut outs
    (assumptions, b2) <- contractSteps rules True env outClauses b1
    pure (checks ++ assumptions, b2)
rewriteSteps _ env (Refl proof) b0 = do
    (prefix, checked, b1) <- proofCheck env (FApp eqVarProof [proof, proof]) b0
    assumed <- case checked of
        MData "ExecutionStep::Check" fields -> Just (MData "ExecutionStep::Assume" fields)
        _ -> Nothing
    pure (prefix ++ [checked, assumed], b1)
rewriteSteps _ env (CheckGtZero proof) b0 = do
    (prefix, checked, b1) <- proofCheck env (FApp (CTerm (builtinFunct (Rel Gt))) [proof, CTerm (VInt 0)]) b0
    pure (prefix ++ [checked], b1)
rewriteSteps _ env (CheckRel proof) b0 = do
    (prefix, checked, b1) <- proofCheck env proof b0
    pure (prefix ++ [checked], b1)
-- (concrete evaluation is what the validator does of every term it can, so
-- asking for it adds nothing)
rewriteSteps _ _ (Eval _) b0 = Just ([], b0)
rewriteSteps _ _ EvalAll b0 = Just ([], b0)
rewriteSteps _ _ _ _ = Nothing

-- Stable negative identifiers name pure builtin operations; all literals and
-- fresh results use non-negative identifiers from the same allocation stream.
functionId :: M.BinOp -> Integer
functionId op = case op of
    M.Add -> -1
    M.Sub -> -2
    M.Mul -> -3
    M.Div -> -4
    M.Mod -> -5
    M.Compare Eq -> -6
    M.Compare NotEq -> -7
    M.Compare Lt -> -8
    M.Compare LtEq -> -9
    M.Compare Gt -> -10
    M.Compare GtEq -> -11

-- The operations on addresses and permissions (POINTERS.md), and on
-- Uninit: what they need and what they promise is what the standard
-- library's builtin says of them (StdLib), with the permission's ghost
-- arrays read as the lists the proofs read them as.
pointerSpec :: M.ListOp -> Maybe ([Variable], [ValidationStatement], [ValidationStatement])
pointerSpec op = do
    funct <- case op of
        M.AddrNull -> Just AddrNull
        M.AddrOffset -> Just AddrOffset
        M.AddrCast -> Just AddrCast
        M.AddrToInt -> Just AddrToInt
        M.AddrFromInt -> Just AddrFromInt
        M.AddrAlloc -> Just AddrAlloc
        M.AddrGet -> Just AddrGet
        M.AddrWrite -> Just AddrWrite
        M.AddrTake -> Just AddrTake
        M.AddrDropValue -> Just AddrDropValue
        M.AddrDropRange -> Just AddrDropRange
        M.AddrResize -> Just AddrResize
        M.AddrFree -> Just AddrFree
        M.BlockNew -> Just BlockNew
        M.BlockTaken -> Just BlockTaken
        M.BlockResized -> Just BlockResized
        M.BlockSplitLo -> Just BlockSplitLo
        M.BlockSplitHi -> Just BlockSplitHi
        M.BlockJoin -> Just BlockJoin
        M.BlockAssume -> Just BlockAssume
        M.BlockAssumeShared -> Just BlockAssumeShared
        M.BlockCast -> Just BlockCast
        M.UninitEmpty -> Just UninitEmpty
        M.UninitNew -> Just UninitNew
        M.UninitGet -> Just UninitGet
        M.UninitTake -> Just UninitTake
        M.UninitDiscard -> Just UninitDiscard
        _ -> Nothing
    builtinSpecOf funct

-- The name of an operation on a permission, shared by the statement
-- that runs it and a proof that names its result.
ghostOpShort :: M.ListOp -> String
ghostOpShort op = case op of
    M.AddrNull -> "addrnull"
    M.AddrOffset -> "addroffset"
    M.AddrCast -> "addrcast"
    M.AddrToInt -> "addrtoint"
    M.AddrFromInt -> "addrfromint"
    M.AddrAlloc -> "addralloc"
    M.AddrGet -> "addrget"
    M.AddrWrite -> "addrwrite"
    M.AddrTake -> "addrtake"
    M.AddrDropValue -> "addrdropvalue"
    M.AddrDropRange -> "addrdroprange"
    M.AddrResize -> "addrresize"
    M.AddrFree -> "addrfree"
    M.BlockNew -> "blocknew"
    M.BlockTaken -> "blocktaken"
    M.BlockResized -> "blockresized"
    M.BlockSplitLo -> "blocksplitlo"
    M.BlockSplitHi -> "blocksplithi"
    M.BlockJoin -> "blockjoin"
    M.BlockAssume -> "blockassume"
    M.BlockAssumeShared -> "blockassumeshared"
    M.BlockCast -> "blockcast"
    M.UninitEmpty -> "uninitempty"
    M.UninitNew -> "uninitnew"
    M.UninitGet -> "uninitget"
    M.UninitTake -> "uninittake"
    M.UninitDiscard -> "uninitdiscard"
    _ -> "op"

builtinSpecOf :: BuiltinFunct -> Maybe ([Variable], [ValidationStatement], [ValidationStatement])
builtinSpecOf funct = case builtinFunct funct of
    VFunct params ins outs _ extra -> Just (params, ins, outs ++ map ProofAssert extra)
    _ -> Nothing

narrowSteps :: Int -> Bool -> Integer -> M.Operand -> Build -> Maybe ([MirValue], Build)
narrowSteps dest signed width source b0 = do
    (value, b1) <- operand source b0
    let (lowValue, highValue) = wordRange signed width
    (low, b2) <- operand (M.Const (M.CInt lowValue)) b1
    (high, b3) <- operand (M.Const (M.CInt highValue)) b2
    pure ([check 3 low value, check 2 value high, step "Assign" [("local", MInt (toInteger dest)), ("value", value)]], b3)

statement :: Rules -> M.Statement -> Build -> Maybe ([MirValue], Build)
statement rules (M.Assign (M.Local dest) (M.Use source)) b = do
    (v, b') <- operand source b
    pure ([step "Assign" [("local", MInt (toInteger dest)), ("value", v)]], b')
-- Boxes and unsizing preserve the proof value, as in the reference MIR
-- validator. Ownership and representation are handled by later passes.
statement rules (M.Assign dest (M.MakeBox source)) b = statement rules (M.Assign dest (M.Use source)) b
statement _ (M.Assign (M.Local dest) (M.PackClosure (M.Move capture) _)) b = do
    (value, b') <- operand (M.Copy capture) b
    pure ([step "RequireDefined" [("value", value)], step "Havoc" [("local", MInt (toInteger dest))]], b')
statement rules (M.Assign dest (M.Unbox source)) b = statement rules (M.Assign dest (M.Use source)) b
statement rules (M.Assign dest (M.Unsize source)) b = statement rules (M.Assign dest (M.Use source)) b
statement rules (M.Assign dest (M.CopyOf source)) b = statement rules (M.Assign dest (M.Use source)) b
statement rules (M.Assign dest (M.ListOp M.FromList [source])) b = statement rules (M.Assign dest (M.Use source)) b
-- A reference to a whole local has the value of what it is to, as in the reference MIR validator; a reference
-- to a part of one, a read through one and an assignment through one are outside this bridge's subset for now
statement rules (M.Assign dest (M.Borrow root [] _)) b = statement rules (M.Assign dest (M.Use (M.Copy root))) b
statement rules (M.Assign dest (M.Deref source)) b = statement rules (M.Assign dest (M.Use source)) b
statement rules (M.Assign (M.Local dest) (M.MakeData name fields)) b0 = do
    (snapshots, b1) <- foldM snapshot ([], b0) fields
    let (constructor, b2) = namedFunction ("ctor:" ++ name) b1
        destination = record "ValueRef::Local" [("local", MInt (toInteger dest))]
        create = step "ApplyFresh" [("local", MInt (toInteger dest)), ("function", MInt constructor), ("arguments", MList [ref | (_, ref, _) <- snapshots])]
    (projections, b3) <- foldM (project destination) ([], b2) snapshots
    let b4 = b3{ctorFields = nub ([(constructor, fieldId, toInteger index) | (index, (field, _, _)) <- zip [0 ..] snapshots, let (fieldId, _) = namedFunction ("field:" ++ field) b3] ++ ctorFields b3)}
        (variantStep, b5) = case break (== ':') name of
            (family, ':' : ':' : _) ->
                let (familyId, b') = namedFunction ("enum:" ++ family) b4
                    (constructorId, b'') = namedFunction ("variant:" ++ name) b'
                 in ([step "AssumeVariant" [("object", destination), ("family", MInt familyId), ("constructor", MInt constructorId), ("matches", MBool True)]], b'')
            _ -> ([], b4)
    pure ([saved | (_, _, saved) <- snapshots] ++ [create] ++ variantStep ++ projections, b5)
  where
    snapshot (acc, b) (field, source) = do
        (value, b1) <- operand source b
        let (i, b2) = fresh b1
            local = negate i - 1
            ref = record "ValueRef::Local" [("local", MInt local)]
            save = step "Assign" [("local", MInt local), ("value", value)]
        pure (acc ++ [(field, ref, save)], b2)
    project destination (acc, b) (field, original, _) = do
        let (function, b1) = namedFunction ("field:" ++ field) b
            (i, b2) = fresh b1
            local = negate i - 1
            ref = record "ValueRef::Local" [("local", MInt local)]
            readField = step "ApplyFresh" [("local", MInt local), ("function", MInt function), ("arguments", MList [destination])]
            known = step "Assume" [("relation", MInt 0), ("left", ref), ("right", original)]
        pure (acc ++ [readField, known], b2)
statement rules (M.Assign (M.Local dest) (M.ReadField source owner field)) b0 = do
    (value, b1) <- operand source b0
    let (function, b2) = namedFunction (fieldKey b1 (Just owner) field) b1
    pure ([step "ApplyFresh" [("local", MInt (toInteger dest)), ("function", MInt function), ("arguments", MList [value])]], b2)
statement rules (M.Assign (M.Local dest) (M.IsVariant source variantName)) b0 = do
    (value, b1) <- operand source b0
    let (predicate, b2) = namedFunction ("isvariant:" ++ variantName) b1
    pure ([step "ApplyFresh" [("local", MInt (toInteger dest)), ("function", MInt predicate), ("arguments", MList [value])]], b2)
-- (a cast to a struct's own type, which a value of it always is)
statement _ (M.Assign (M.Local dest) (M.AsVariant source variantName)) b0
    | not ("::" `isInfixOf` variantName) = do
        (value, b1) <- operand source b0
        pure ([step "Assign" [("local", MInt (toInteger dest)), ("value", value)]], b1)
statement rules (M.Assign (M.Local dest) (M.AsVariant source variantName)) b0 = do
    (value, b1) <- operand source b0
    let assign = step "Assign" [("local", MInt (toInteger dest)), ("value", value)]
        (familyId, b2) = namedFunction ("enum:" ++ takeWhile (/= ':') variantName) b1
        (constructorId, b3) = namedFunction ("variant:" ++ variantName) b2
        require = withNote ("value is " ++ variantName) (step "RequireVariant" [("object", record "ValueRef::Local" [("local", MInt (toInteger dest))]), ("family", MInt familyId), ("constructor", MInt constructorId)])
    pure ([assign, require], b3)
statement rules (M.Assign (M.Local dest) (M.ListOp M.Length [source])) b = do
    (value, b') <- operand source b
    pure ([step "ApplyFresh" [("local", MInt (toInteger dest)), ("function", MInt (-13)), ("arguments", MList [value])]], b')
statement rules (M.Assign (M.Local dest) (M.ListOp M.Get [source, index])) b0 = do
    (listRef, b1) <- operand source b0
    (indexRef, b2) <- operand index b1
    (steps, b3) <- getSteps (toInteger dest) listRef indexRef b2
    let (instances, b4) = indexInstances index b3
    pure (steps ++ instances, b4)
statement rules (M.Assign (M.Local dest) (M.ListOp M.Push [source, value])) b0 = do
    (listRef, b1) <- operand source b0
    (valueRef, b2) <- operand value b1
    pushSteps (toInteger dest) listRef valueRef b2
statement rules (M.Assign (M.Local dest) (M.ListOp M.Pop [source])) b0 = do
    (listRef, b1) <- operand source b0
    popSteps (toInteger dest) listRef b1
statement rules (M.Assign (M.Local dest) (M.ListOp operation [lengthValue, value])) b0
    | operation == M.NewArray || operation == M.NewBoxed = do
        (lengthRef, b1) <- operand lengthValue b0
        (valueRef, b2) <- operand value b1
        arraySteps (toInteger dest) lengthRef valueRef b2
statement rules (M.Assign (M.Local dest) (M.ListOp M.NewEmptyBoxed [])) b0 = do
    (zero, b1) <- operand (M.Const (M.CInt 0)) b0
    let (i, b2) = fresh b1
        sizeLocal = negate i - 1
        resultRef = record "ValueRef::Local" [("local", MInt (toInteger dest))]
        sizeRef = record "ValueRef::Local" [("local", MInt sizeLocal)]
        make = step "ApplyFresh" [("local", MInt (toInteger dest)), ("function", MInt (-15)), ("arguments", MList [])]
        size = step "ApplyFresh" [("local", MInt sizeLocal), ("function", MInt (-13)), ("arguments", MList [resultRef])]
        known = step "Assume" [("relation", MInt 0), ("left", sizeRef), ("right", zero)]
    pure ([make, size, known], b2)
statement rules (M.Assign (M.Local dest) (M.ListOp M.Set [source, index, value])) b0 = do
    (listRef, b1) <- operand source b0
    (indexRef, b2) <- operand index b1
    (valueRef, b3) <- operand value b2
    setSteps (toInteger dest) listRef indexRef valueRef b3
statement rules (M.Assign (M.Local dest) (M.ListOp M.ReadByte [])) b0 = do
    let (function, b1) = namedFunction "readByte" b0
    (minusOne, b2) <- operand (M.Const (M.CInt (-1))) b1
    (limit, b3) <- operand (M.Const (M.CInt 256)) b2
    let ref = record "ValueRef::Local" [("local", MInt (toInteger dest))]
    -- (each read is a value of its own: the input moves on)
    let _ = function
    pure ([step "Havoc" [("local", MInt (toInteger dest))], step "Assume" [("relation", MInt 3), ("left", minusOne), ("right", ref)], step "Assume" [("relation", MInt 2), ("left", ref), ("right", limit)]], b3)
statement rules (M.Assign (M.Local dest) (M.ListOp M.ToByte [source])) b0 =
    narrowSteps dest False 8 source b0
statement rules (M.Assign (M.Local dest) (M.ListOp M.FromByte [source])) b = do
    (value, b') <- operand source b
    pure ([step "Assign" [("local", MInt (toInteger dest)), ("value", value)]], b')
statement rules (M.Assign (M.Local dest) (M.ListOp (M.Narrow signed width) [source])) b0
    | width >= 64 && signed = do
        (value, b') <- operand source b0
        pure ([step "Assign" [("local", MInt (toInteger dest)), ("value", value)]], b')
    | otherwise = narrowSteps dest signed width source b0
statement _ (M.Assign (M.Local dest) (M.ListOp op [lhs, rhs])) b0
    | op `elem` [M.BitAnd, M.BitOr, M.BitXor] = do
        let name = case op of M.BitAnd -> "bitAnd"; M.BitOr -> "bitOr"; _ -> "bitXor"
            (function, b1) = namedFunction name b0
        (lRef, b2) <- operand lhs b1
        (rRef, b3) <- operand rhs b2
        let destRef = record "ValueRef::Local" [("local", MInt (toInteger dest))]
            applyStep = step "ApplyFresh" [("local", MInt (toInteger dest)), ("function", MInt function), ("arguments", MList [lRef, rRef])]
        case (op, lhs, rhs) of
            (M.BitAnd, _, M.Const (M.CInt k)) | k >= 0 -> do
                (zero, b4) <- operand (M.Const (M.CInt 0)) b3
                (maskRef, b5) <- operand (M.Const (M.CInt k)) b4
                pure ([applyStep, step "Assume" [("relation", MInt 3), ("left", zero), ("right", destRef)], step "Assume" [("relation", MInt 3), ("left", destRef), ("right", maskRef)]], b5)
            (M.BitAnd, M.Const (M.CInt k), _) | k >= 0 -> do
                (zero, b4) <- operand (M.Const (M.CInt 0)) b3
                (maskRef, b5) <- operand (M.Const (M.CInt k)) b4
                pure ([applyStep, step "Assume" [("relation", MInt 3), ("left", zero), ("right", destRef)], step "Assume" [("relation", MInt 3), ("left", destRef), ("right", maskRef)]], b5)
            _ -> pure ([applyStep], b3)
statement _ (M.Assign (M.Local dest) (M.ListOp op [lhs, rhs])) b0
    | op `elem` [M.Shl, M.Lshr] = do
        let name = case op of M.Shl -> "shl"; _ -> "lshr"
            (function, b1) = namedFunction name b0
        (lRef, b2) <- operand lhs b1
        (rRef, b3) <- operand rhs b2
        (zero, b4) <- operand (M.Const (M.CInt 0)) b3
        (limit, b5) <- operand (M.Const (M.CInt 64)) b4
        let destRef = record "ValueRef::Local" [("local", MInt (toInteger dest))]
            applyStep = step "ApplyFresh" [("local", MInt (toInteger dest)), ("function", MInt function), ("arguments", MList [lRef, rRef])]
            checks = [check 3 zero rRef, check 2 rRef limit]
        case (op, rhs) of
            (M.Lshr, M.Const (M.CInt k)) | k >= 1 && k < 64 ->
                pure (checks ++ [applyStep, step "Assume" [("relation", MInt 3), ("left", zero), ("right", destRef)]], b5)
            _ -> pure (checks ++ [applyStep], b5)
statement _ (M.Assign (M.Local dest) (M.ListOp M.RawLoadByte [addr])) b0 = do
    (_, b1) <- operand addr b0
    (zero, b2) <- operand (M.Const (M.CInt 0)) b1
    (limit, b3) <- operand (M.Const (M.CInt 256)) b2
    let ref = record "ValueRef::Local" [("local", MInt (toInteger dest))]
    pure ([step "Havoc" [("local", MInt (toInteger dest))], step "Assume" [("relation", MInt 3), ("left", zero), ("right", ref)], step "Assume" [("relation", MInt 2), ("left", ref), ("right", limit)]], b3)
statement _ (M.Assign (M.Local dest) (M.ListOp op args)) b0
    | op `elem` [M.Syscall0, M.Syscall1, M.Syscall2, M.Syscall3, M.Syscall4, M.Syscall5, M.Syscall6, M.RuntimeState, M.RawLoadInt, M.RawStoreInt, M.RawStoreByte] = do
        (_, b1) <- foldM (\(rs, bb) a -> do (r, bb') <- operand a bb; pure (rs ++ [r], bb')) ([], b0) args
        pure ([step "Havoc" [("local", MInt (toInteger dest))]], b1)
-- (a write gives the byte it was given; what a byte added to a path or to a
-- file to be stored gives is the length so far, which the clause below havocs)
statement rules (M.Assign (M.Local dest) (M.ListOp op [source])) b
    | op `elem` [M.WriteByte, M.WriteError] = do
    (value, b') <- operand source b
    let ref = record "ValueRef::Local" [("local", MInt (toInteger dest))]
    pure
        ( [ step "Assign" [("local", MInt (toInteger dest)), ("value", value)]
          , step "Assume" [("relation", MInt 3), ("left", value), ("right", ref)]
          , step "Assume" [("relation", MInt 3), ("left", ref), ("right", value)]
          ]
        , b'
        )
statement rules (M.Assign (M.Local dest) (M.ListOp op [])) b0
    | op `elem` [M.ArgCount, M.FileLoad] = do
        let (function, b1) = namedFunction (case op of M.ArgCount -> "argCount"; _ -> "fileLoad") b0
        (minusOne, b2) <- operand (M.Const (M.CInt (-1))) b1
        (zero, b3) <- operand (M.Const (M.CInt 0)) b2
        let ref = record "ValueRef::Local" [("local", MInt (toInteger dest))]
            bound = if op == M.ArgCount then zero else minusOne
        -- (what the world gives is a value of its own at each call)
        let _ = function
        pure ([step "Havoc" [("local", MInt (toInteger dest))], step "Assume" [("relation", MInt 3), ("left", bound), ("right", ref)]], b3)
statement rules (M.Assign (M.Local dest) (M.ListOp op args)) b
    | op `elem` [M.ArgByte, M.PathByte, M.FileByte, M.StoreByte] = do
        let name = case op of M.ArgByte -> "argByte"; M.PathByte -> "pathByte"; M.FileByte -> "fileByte"; _ -> "storeByte"
            (function, b1) = namedFunction name b
        (refs, b2) <- foldM (\(rs, bb) a -> do (r, bb') <- operand a bb; pure (rs ++ [r], bb')) ([], b1) args
        (low, b3) <- operand (M.Const (M.CInt (if op == M.ArgByte || op == M.FileByte then -1 else 0))) b2
        (high, b4) <- operand (M.Const (M.CInt 256)) b3
        (zero, b5) <- operand (M.Const (M.CInt 0)) b4
        let ref = record "ValueRef::Local" [("local", MInt (toInteger dest))]
            bounds = case op of
                M.ArgByte -> [step "Assume" [("relation", MInt 3), ("left", low), ("right", ref)], step "Assume" [("relation", MInt 2), ("left", ref), ("right", high)]]
                M.FileByte -> [step "Assume" [("relation", MInt 3), ("left", low), ("right", ref)], step "Assume" [("relation", MInt 2), ("left", ref), ("right", high)]]
                _ -> [step "Assume" [("relation", MInt 3), ("left", zero), ("right", ref)]]
        let _ = (function, refs)
        pure (step "Havoc" [("local", MInt (toInteger dest))] : bounds, b5)
statement rules (M.Assign (M.Local dest) (M.ListOp op args)) b0
    | Just (params, ins, outs) <- pointerSpec op = do
        if length params == length args then Just () else Nothing
        -- The arguments are read as they are, into terms of their own,
        -- before the result is the local's value: one local can be both
        -- an argument and the result (b = Addr::write(p, i, x, b)), and
        -- what the operation needs and promises is read of each in its
        -- own time.
        (snapshots, snapped, b1) <- foldM snapshot ([], [], b0) args
        let env = Map.fromList (zip params snapped ++ [("return", M.Copy (M.Local dest))])
            (function, b2) = namedFunction ("ghostop:" ++ ghostOpShort op) b1
        (argRefs, b3) <- foldM (\(rs, bb) a -> do (r, bb') <- operand a bb; pure (rs ++ [r], bb')) ([], b2) snapped
        -- An operation that makes a new address or permission is not a
        -- function of its arguments: doing it twice makes two things, so
        -- its application carries a tag no other application has.
        (argRefs, b3) <- if op `elem` [M.AddrAlloc, M.BlockNew, M.BlockAssume, M.BlockAssumeShared, M.UninitNew, M.UninitEmpty]
            then do
                let (tag, bx) = fresh b3
                (tagRef, bx') <- operand (M.Const (M.CInt tag)) bx
                pure (argRefs ++ [tagRef], bx')
            else pure (argRefs, b3)
        (required, b4) <- contractSteps rules False env ins b3
        -- (what an operation on memory promises is known through its facts
        -- and frames: its foralls are not kept for instances)
        (promised, b5') <- contractSteps rules True env outs b4{buildKeepForalls = False}
        let b5 = b5'{buildKeepForalls = buildKeepForalls b4}
        (framed, b6) <- frameSteps op snapped (toInteger dest) b5
        pure (snapshots ++ required ++ [step "ApplyFresh" [("local", MInt (toInteger dest)), ("function", MInt function), ("arguments", MList argRefs)]] ++ promised ++ framed, b6)
  where
    -- A slot written (or emptied) is a set on the permission's ghost
    -- arrays, so what the checker knows of a set is known of the block
    -- after: every other slot as it was, without a forall said again.
    snapshot (steps, ops, b) arg = do
        (ref, b1) <- operand arg b
        let (i, b2) = fresh b1
            local = M.Local (negate (fromInteger i) - 1)
        pure (steps ++ [step "Assign" [("local", MInt (toInteger (localNum local))), ("value", ref)]], ops ++ [M.Copy local], b2)
    frameSteps operation operands dest bIn = case (operation, operands) of
        (M.AddrWrite, [_, indexOp, valueOp, blockOp]) -> written dest blockOp indexOp (Just valueOp) True bIn
        (M.AddrDropValue, [_, indexOp, blockOp]) -> written dest blockOp indexOp Nothing False bIn
        _ -> pure ([], bIn)
    written dest blockOp indexOp valueOp filled bIn = do
        (blockRef, b1) <- operand blockOp bIn
        (indexRef, b2) <- operand indexOp b1
        (destRef, b3) <- operand (M.Copy (M.Local (fromInteger dest))) b2
        (f1, srcFilled, b4) <- ghostApp "blockfilled" blockRef b3
        (f2, dstFilled, b5) <- ghostApp "blockfilled" destRef b4
        (flagRef, b6) <- operand (M.Const (M.CBool filled)) b5
        (f3, setFilled, b7) <- setResult srcFilled indexRef flagRef b6
        (rest, b8) <- case valueOp of
            Just vOp -> do
                (valueRef, c1) <- operand vOp b7
                (g1, srcContents, c2) <- ghostApp "blockcontents" blockRef c1
                (g2, dstContents, c3) <- ghostApp "blockcontents" destRef c2
                (g3, setContents, c4) <- setResult srcContents indexRef valueRef c3
                pure (g1 ++ g2 ++ g3 ++ [assumeEq dstContents setContents], c4)
            Nothing -> pure ([], b7)
        pure (f1 ++ f2 ++ f3 ++ [assumeEq dstFilled setFilled] ++ rest, b8)
    ghostApp name argRef bIn =
        let (function, b1) = namedFunction name bIn
            (i, b2) = fresh b1
            local = negate i - 1
            ref = record "ValueRef::Local" [("local", MInt local)]
            (sizeSteps, b3) = if name == "blockfilled" || name == "blockcontents" then arraySizeSteps ref argRef b2 else ([], b2)
         in pure ([step "ApplyFresh" [("local", MInt local), ("function", MInt function), ("arguments", MList [argRef])]] ++ sizeSteps, ref, b3)
    setResult listRef indexRef valueRef bIn =
        let (i, b1) = fresh bIn
            local = negate i - 1
            ref = record "ValueRef::Local" [("local", MInt local)]
         in pure ([step "ApplyFresh" [("local", MInt local), ("function", MInt (-17)), ("arguments", MList [listRef, indexRef, valueRef])]], ref, b1)
    assumeEq a b = step "Assume" [("relation", MInt 0), ("left", a), ("right", b)]
statement rules (M.Assign (M.Local dest) (M.ListOp M.FileStore [])) b0 = do
    let (function, b1) = namedFunction "fileStore" b0
    (minusOne, b2) <- operand (M.Const (M.CInt (-1))) b1
    (zero, b3) <- operand (M.Const (M.CInt 0)) b2
    let ref = record "ValueRef::Local" [("local", MInt (toInteger dest))]
    -- (storing is a value of its own at each call, as loading is)
    let _ = function
    pure ([step "Havoc" [("local", MInt (toInteger dest))], step "Assume" [("relation", MInt 3), ("left", minusOne), ("right", ref)], step "Assume" [("relation", MInt 3), ("left", ref), ("right", zero)]], b3)
statement rules (M.Assign (M.Local dest) (M.ListOp operation [source])) b0
    | operation == M.First || operation == M.Last = do
        (listRef, b1) <- operand source b0
        if operation == M.First then do
            (zero, b2) <- operand (M.Const (M.CInt 0)) b1
            (steps, b3) <- getSteps (toInteger dest) listRef zero b2
            let (instances, b4) = indexInstances (M.Const (M.CInt 0)) b3
            pure (map (renote "size(list) > 0") steps ++ instances, b4)
          else do
            (steps, b2) <- lastSteps (toInteger dest) listRef b1
            (one, b3) <- operand (M.Const (M.CInt 1)) b2
            let (si, b4) = fresh b3
                sizeLocal = negate si - 1
                (li, b5) = fresh b4
                lastIndex = negate li - 1
                sizeStep = step "ApplyFresh" [("local", MInt sizeLocal), ("function", MInt (-13)), ("arguments", MList [listRef])]
                indexStep = step "ApplyFresh" [("local", MInt lastIndex), ("function", MInt (functionId M.Sub)), ("arguments", MList [record "ValueRef::Local" [("local", MInt sizeLocal)], one])]
                (instances, b6) = indexInstances (M.Copy (M.Local (fromInteger lastIndex))) b5
            pure (steps ++ (if null instances then [] else sizeStep : indexStep : instances), b6)
statement rules (M.Assign (M.Local dest) (M.BinaryOp op a b)) b0 = do
    (x, b1) <- operand a b0
    (y, b2) <- operand b b1
    (checks, b3) <- case op of
        M.Div -> nonzero y b2
        M.Mod -> nonzero y b2
        _ -> Just ([], b2)
    let apply = step "ApplyFresh" [("local", MInt (toInteger dest)), ("function", MInt (functionId op)), ("arguments", MList [x, y])]
    pure (checks ++ [apply], b3)
  where
    nonzero y b' = do
        (zero, b'') <- operand (M.Const (M.CInt 0)) b'
        pure ([check 1 y zero], b'')
statement rules (M.Ghost env (M.GhostValidation (ProofAssert proof))) b = do
    (prefix, s, b') <- proofCheck env proof b
    pure (prefix ++ [notedProof proof s], b')
statement rules (M.Ghost env (M.GhostValidation (Rewrite rule))) b = rewriteSteps rules env rule b
statement rules (M.Ghost env (M.GhostValidation (Assume proof))) b = contractSteps rules True env [ProofAssert proof] b
-- Definitions are skipped where they stand: a proof rule is checked once,
-- generically (encodeRule), and an axiom is taken on trust.
statement _ (M.Ghost _ (M.GhostProof _ _ _ _ _)) b = Just ([], b)
statement _ (M.Ghost _ (M.GhostAxiom _ _ _ _)) b = Just ([], b)
-- Function bodies are checked independently before the main graph. Function
-- definitions have already been checked for uniqueness and placement.
statement _ (M.Ghost _ M.GhostFunction{}) b = Just ([], b)
-- Taking a value apart uses it up; its fields keep the values (the
-- reads of them are the statements of their own).
statement _ (M.Ghost _ (M.GhostDissolve _)) b = Just ([], b)
statement _ (M.Ghost _ (M.GhostPosition _ _)) b = Just ([], b)
statement _ _ _ = Nothing



proofNames :: VariableProof -> [Variable]
proofNames (ATerm name) = [name]
proofNames (BVar _) = []
proofNames (CTerm _) = []
proofNames (FApp f args) = proofNames f ++ concatMap proofNames args
proofNames (Forall index guards body) = filter (/= index) (concatMap proofNames guards ++ proofNames body)

-- The top-level program and a function declared ~ may use code that is not
-- guaranteed to end; other functions may not.
mayDivergeFn :: M.Function -> Bool
mayDivergeFn fn = M.fnName fn == "main" || M.specTermination (M.fnSpec fn) == Just MayDiverge

-- A call through a local that holds a builtin (h = size; h(xs)): the pure
-- sequence operations have no contract to check, only safety conditions.
stripBuiltin :: Name -> Name
stripBuiltin name
    | "builtin::" `isPrefixOf` name = takeWhile (/= '#') (drop 9 name)
    | otherwise = name

builtinCall :: Name -> [M.Operand] -> M.Local -> Build -> Maybe ([MirValue], Build)
builtinCall name args (M.Local dest) b0 = case (name, args) of
    ("size", [source]) -> do
        (value, b1) <- operand source b0
        pure ([step "ApplyFresh" [("local", MInt (toInteger dest)), ("function", MInt (-13)), ("arguments", MList [value])]], b1)
    ("get", [source, index]) -> do
        (listRef, b1) <- operand source b0
        (indexRef, b2) <- operand index b1
        getSteps (toInteger dest) listRef indexRef b2
    ("push", [source, value]) -> do
        (listRef, b1) <- operand source b0
        (valueRef, b2) <- operand value b1
        pushSteps (toInteger dest) listRef valueRef b2
    ("set", [source, index, value]) -> do
        (listRef, b1) <- operand source b0
        (indexRef, b2) <- operand index b1
        (valueRef, b3) <- operand value b2
        setSteps (toInteger dest) listRef indexRef valueRef b3
    ("pop", [source]) -> do
        (listRef, b1) <- operand source b0
        popSteps (toInteger dest) listRef b1
    ("last", [source]) -> do
        (listRef, b1) <- operand source b0
        lastSteps (toInteger dest) listRef b1
    ("first", [source]) -> do
        (listRef, b1) <- operand source b0
        (zero, b2) <- operand (M.Const (M.CInt 0)) b1
        (steps, b3) <- getSteps (toInteger dest) listRef zero b2
        pure (map (renote "size(list) > 0") steps, b3)
    _ -> Nothing

-- A direct call uses only contracts of bodies checked separately. Snapshot
-- arguments before writing the result, and decline callees that reassign a
-- parameter: their postconditions can refer to its final value.
readPlace :: Bool -> MirValue -> [M.RefStep] -> Build -> Maybe ([MirValue], MirValue, Build)
readPlace checked ref path b0 = case path of
    [] -> pure ([], ref, b0)
    M.RefField _ field : rest -> do
        let (function, b1) = namedFunction ("field:" ++ field) b0
            (local, value, b2) = temporary b1
        (more, result, b3) <- readPlace checked value rest b2
        pure (step "ApplyFresh" [("local", MInt (localNum local)), ("function", MInt function), ("arguments", MList [ref])] : more, result, b3)
    M.RefIndex index : rest -> do
        (indexRef, b1) <- operand index b0
        let (local, value, b2) = temporary b1
        (prefix, b3) <- if checked then getSteps (localNum local) ref indexRef b2 else pure ([step "ApplyFresh" [("local", MInt (localNum local)), ("function", MInt (-14)), ("arguments", MList [ref, indexRef])]], b2)
        (more, result, b4) <- readPlace checked value rest b3
        pure (prefix ++ more, result, b4)

-- A value with the value at a place of it replaced: each value rebuilt on the way has its type's invariants
-- checked, or, in assume mode, assumed
replacePlace :: Bool -> Rules -> Map.Map Name M.TypeDecl -> Map.Map Name [ValidationStatement] -> MirValue -> [M.RefStep] -> MirValue -> Build -> Maybe ([MirValue], MirValue, Build)
replacePlace assumeMode rules types invariants rootRef path valueRef b0 = case path of
    [] -> pure ([], valueRef, b0)
    M.RefField ctor field : rest -> do
        let (guards, bGuard) = ([], b0)
        (s1, inner, b1) <- readPlace False rootRef [M.RefField ctor field] bGuard
        (s2, changed, b2) <- replacePlace assumeMode rules types invariants inner rest valueRef b1
        (_, fields) <- fieldsOf types (TNamed ctor []) <|> fieldsOf types (TVariant ctor)
        (s3, refs, b3) <- foldM (\(acc, refs, b) (f, _) -> if f == field then pure (acc, refs ++ [changed], b) else do
            (more, ref, next) <- readPlace False rootRef [M.RefField ctor f] b
            pure (acc ++ more, refs ++ [ref], next)) ([], [], b2) fields
        let (constructor, b4) = namedFunction ("ctor:" ++ ctor) b3
            (local, newRef, b5) = temporary b4
            create = step "ApplyFresh" [("local", MInt (localNum local)), ("function", MInt constructor), ("arguments", MList refs)]
            register (ids, b) (f, _) = let (fid, next) = namedFunction ("field:" ++ f) b in (ids ++ [fid], next)
            (fieldIds, b6) = foldl register ([], b5) fields
            b7 = b6{ctorFields = nub ([(constructor, fid, toInteger idx) | (idx, fid) <- zip [0 ..] fieldIds] ++ ctorFields b6)}
        (projections, b8) <- foldM (\(acc, b) ((f, _), original) -> do
            (more, ref, next) <- readPlace False newRef [M.RefField ctor f] b
            pure (acc ++ more ++ [step "Assume" [("relation", MInt 0), ("left", ref), ("right", original)]], next)) ([], b7) (zip fields refs)
        let (tag, bTag) = ([], b8)
            clauses = Map.findWithDefault [] (baseNameOf ctor) invariants
        (checks, b9) <- if null clauses then pure ([], bTag) else do
            pairs <- mapM (\((field, _), ref) -> do op <- refOperandOf bTag ref; pure (field, op)) (zip fields refs)
            contractSteps rules assumeMode (Map.fromList pairs) clauses bTag
        pure (guards ++ s1 ++ s2 ++ s3 ++ [create] ++ projections ++ tag ++ checks, newRef, b9)
    M.RefIndex index : rest -> do
        (indexRef, b1) <- operand index b0
        (s1, inner, b2) <- readPlace False rootRef [M.RefIndex index] b1
        (s2, changed, b3) <- replacePlace assumeMode rules types invariants inner rest valueRef b2
        let (local, newRef, b4) = temporary b3
        (s3, b5) <- setSteps (localNum local) rootRef indexRef changed b4
        pure (s1 ++ s2 ++ s3, newRef, b5)

directCall :: Map.Map Name M.TypeDecl -> Map.Map Name [ValidationStatement] -> Rules -> M.Function -> M.Function -> [M.Operand] -> M.Local -> Maybe (Bool, MirValue) -> Bool -> Build -> Maybe ([MirValue], [(Name, MirValue)], [(Name, [M.RefStep], MirValue, MirValue)], Build)
directCall types invariants rules caller callee args (M.Local dest) termInfo recursiveCall b0 = do
    if length args == length params then Just () else Nothing
    if all validSizeArg (drop (length args - length (M.fnSizeParams callee)) args) then Just () else Nothing
    let calleeStmts = concatMap M.blockStatements (Map.elems (M.fnBlocks callee))
        calleeTerms = map M.blockTerminator (Map.elems (M.fnBlocks callee))
        reassignedNames = [name | local <- params, any (writesLocal local) calleeStmts || any (callWrites local) calleeTerms, Just name <- [M.localName =<< Map.lookup local (M.fnLocals callee)]]
        ensuredNames = concat [proofNames proof | ProofAssert proof <- M.specEnsures (M.fnSpec callee)]
    -- (a parameter the callee reassigns is, in its output contract, the value
    -- given; see reassignedParams)
    let _ = (reassignedNames, ensuredNames)
    case M.specFrom (M.fnSpec callee) of
        [] -> Just ()
        [from] -> if from `elem` map fst paramNameLocals then Just () else Nothing
        -- (a shared reference from one of several parameters is a value read
        -- from one of them, of which nothing more is known)
        froms -> case M.fnReturns callee of
            Just (TRef _) | all (`elem` map fst paramNameLocals) froms -> Just ()
            _ -> Nothing
    case M.fnReturns callee of Just _ -> Just (); Nothing -> Nothing
    -- (a parameter given a value that holds an update reference in a field: what the callee writes there is the
    -- one thing it can change of it; see heldParams)
    held <- heldParams (buildStorage b0) types (buildFunctions b0) callee
    (snapshots, b1) <- foldM snapshot ([], b0) args
    (postSteps, postLocals, b1'') <- foldM (addPost snapshots) ([], [], b1) (zip params args)
    (heldSteps, heldLocals, b1') <- foldM (heldPost snapshots) ([], [], b1'') held
    let bindings = Map.fromList (zip params [local | (local, _) <- snapshots])
        remap (M.Copy local) = M.Copy <$> Map.lookup local bindings
        remap constant@(M.Const _) = Just constant
        remap _ = Nothing
        env = Map.mapMaybe remap (M.specEnv (M.fnSpec callee))
    (sizeChecks, withSizes) <- sizeParameterSteps False callee (map fst snapshots) b1'
    (checks, b2c) <- contractSteps rules False env (M.specRequires (M.fnSpec callee)) withSizes
    let (definitionChunks, b2) = if null held then ([], b2c) else
            foldl (defineLocal False env) ([], b2c) (contractDefinitions (M.specRequires (M.fnSpec callee)))
        definitionSteps = concat (reverse definitionChunks)
    (variantSteps, b2') <- case (termInfo, recursiveCall, M.specTermination (M.fnSpec callee)) of
        (Just (isParts, callerRef), True, Just term) -> do
            expr <- case term of
                Counting e -> Just e
                Parts e -> Just e
                _ -> Nothing
            (steps, callRef, b') <- exprOperand env expr b2
            let chk = withNote ("the measure of " ++ M.fnName callee ++ " (its shrinks) is smaller at this call") (if isParts then step "CheckWithin" [("inner", callRef), ("outer", callerRef)] else check 2 callRef callerRef)
            pure (steps ++ [chk], b')
        (_, True, Nothing) -> noted ("a shrinks clause of " ++ M.fnName callee ++ ", which calls itself (directly or through another function) and says nothing shrinks") (impossible b2)
        (_, _, Just MayDiverge) | not (mayDivergeFn caller) -> noted ("that " ++ M.fnName callee ++ " ends: it may diverge, and " ++ M.fnName caller ++ " may not") (impossible b2)
        _ -> pure ([], b2)
    let declaredPostEnv = foldl (\e (name, postLocal, snapLocal) -> Map.insert name (M.Copy postLocal) (Map.insert ("$old " ++ name) (M.Copy snapLocal) e)) env [(name, post, snap) | (name, post, snap) <- postLocals]
        postEnv = foldl (\e (name, holder, _, _) -> Map.insert name (M.Copy holder) e) declaredPostEnv heldLocals
        resultEnv = Map.insert "return" (M.Copy (M.Local dest)) (if null held then postEnv else Map.union postEnv (buildExports b2'))
        outputClauses = if null held then ensuresOf (M.fnSpec callee) else M.specEnsures (M.fnSpec callee)
    (assumptions0, b3a) <- contractSteps rules True resultEnv outputClauses b2'
    -- What the callee's contracts define (define s = size(lst);) is the
    -- caller's to name after the call: each is computed here, at the call,
    -- into a local of its own.
    let exports = if null held then M.specRequires (M.fnSpec callee) ++ M.specEnsures (M.fnSpec callee) else M.specEnsures (M.fnSpec callee)
        (exportChunks, b3) = foldl (defineLocal False resultEnv) ([], b3a) (contractDefinitions exports)
        assumptions = assumptions0 ++ concat (reverse exportChunks)
    let (function, b4a) = namedFunction ("call:" ++ validatorSymbol (M.fnName callee)) b3
    -- A function that reads the input (or calls one that does) gives a new
    -- value at each call: its application carries a tag no other has.
    (tagRefs, b4) <- if Set.member (M.fnName callee) (buildReaders b4a)
        then do
            let (tag, bx) = fresh b4a
            (tagRef, bx') <- operand (M.Const (M.CInt tag)) bx
            pure ([tagRef], bx')
        else pure ([], b4a)
    let argumentRefs = [record "ValueRef::Local" [("local", MInt (toInteger n))] | (M.Local n, _) <- snapshots] ++ tagRefs
        applyResult = step "ApplyFresh" [("local", MInt (toInteger dest)), ("function", MInt function), ("arguments", MList argumentRefs)]
        result = case M.specFrom (M.fnSpec callee) of
            [from] | identityFrom from, Just (_, postLocal, _snapLocal) <- find (\(name, _, _) -> name == from) postLocals -> step "Assign" [("local", MInt (toInteger dest)), ("value", record "ValueRef::Local" [("local", MInt (toInteger (localNum postLocal)))])]
            [from] | identityFrom from, Just snapLocal <- lookup from (zip (map fst paramNameLocals) [local | (local, _) <- snapshots]) -> step "Assign" [("local", MInt (toInteger dest)), ("value", record "ValueRef::Local" [("local", MInt (toInteger (localNum snapLocal)))])]
            _ -> applyResult
    pure ([save | (_, save) <- snapshots] ++ postSteps ++ sizeChecks ++ checks ++ definitionSteps ++ variantSteps ++ heldSteps ++ [result] ++ assumptions, [(name, record "ValueRef::Local" [("local", MInt (toInteger (localNum post)))]) | (name, post, _) <- postLocals], [(name, path, value, localValue holder) | (name, holder, path, value) <- heldLocals], b4)
  where
    -- (a result under one parameter is that parameter's referent only when it has its type; a result that is a part
    -- of it is placed by the caller's may-places, which know the part)
    identityFrom name = case lookup name paramNameLocals >>= (\local -> lookup local (zip params [0 ..])) of
        Just idx -> identityResult (buildStorage b0) types callee idx
        Nothing -> False
    -- (what the callee leaves in a held parameter's field: an arbitrary value of its type, which the callee's output
    -- contract speaks of; the holder after the call is the one given with that value there)
    heldPost snaps (steps, entries, b) (param, [(path, refTy)]) = do
        name <- lookup param [(p', n) | (n, p') <- paramNameLocals]
        snap <- lookup param (zip params (map fst snaps))
        let (valueLocal, value, b1) = temporary b
            fake = callee{M.fnLocals = Map.insert valueLocal (M.LocalDecl (unref refTy) Nothing) (M.fnLocals callee)}
        (facts, b2) <- typeSteps rules types invariants fake valueLocal b1
        (rebuild, post, b3) <- rebuildHeld (localValue snap) path value b2
        let (postLocal, _, b4) = temporary b3
        pure (steps ++ [step "Havoc" [("local", MInt (localNum valueLocal))]] ++ facts ++ rebuild ++ [step "Assign" [("local", MInt (localNum postLocal)), ("value", post)]], entries ++ [(name, postLocal, path, value)], b4)
    heldPost _ _ _ = Nothing
    rebuildHeld = replacePlace True rules types invariants
    paramNameLocals = [(n, p) | p <- params, Just d <- [Map.lookup p (M.fnLocals callee)], Just n <- [M.localName d]]
    addPost snaps (steps, posts, b) (param, _) = case [name | (name, p) <- paramNameLocals, p == param] of
        [name] | name `elem` M.specMutParams (M.fnSpec callee) -> do
            let (i, b') = fresh b
                postLocal = M.Local (negate (fromInteger i) - 1)
                snapLocal = case lookup param (zip params [local | (local, _) <- snaps]) of Just l -> l; Nothing -> param
            pure (steps ++ [step "Havoc" [("local", MInt (toInteger (localNum postLocal)))]], posts ++ [(name, postLocal, snapLocal)], b')
        _ -> pure (steps, posts, b)
    -- A check no consistent context can prove (it still passes in a
    -- contradictory, unreachable one, as the reference treats such code).
    impossible b = do
        (zero, b') <- operand (M.Const (M.CInt 0)) b
        pure ([check 2 zero zero], b')
    noted text = fmap (\(steps, b') -> (map (withNote text) steps, b'))
    params = M.fnParams callee
    callerSizeParams = drop (length (M.fnParams caller) - length (M.fnSizeParams caller)) (M.fnParams caller)
    validSizeArg (M.Const (M.CInt _)) = True
    validSizeArg (M.Copy local) = local `elem` callerSizeParams
    validSizeArg _ = False
    writesLocal wanted (M.Assign local _) = local == wanted
    writesLocal wanted (M.Peek local _) = local == wanted
    writesLocal wanted (M.Drop local) = local == wanted
    writesLocal _ _ = False
    callWrites wanted (M.Call _ _ local _) = local == wanted
    callWrites _ _ = False
    snapshot (saved, b) arg = do
        (value, b1) <- operand arg b
        let (i, b2) = fresh b1
        if i <= toInteger (maxBound :: Int) then Just () else Nothing
        let local = M.Local (negate (fromInteger i) - 1)
            M.Local number = local
            save = step "Assign" [("local", MInt (toInteger number)), ("value", value)]
        pure (saved ++ [(local, save)], b2)

-- Size parameters are the trailing parameters and must be nonnegative. At a
-- call the corresponding fact is an obligation, not an assumption.
sizeParameterSteps :: Bool -> M.Function -> [M.Local] -> Build -> Maybe ([MirValue], Build)
sizeParameterSteps assume fn values b0
    | count > length values = Nothing
    | count == 0 = Just ([], b0)
    | otherwise = do
        (zero, b1) <- operand (M.Const (M.CInt 0)) b0
        let make (M.Local local) = step (if assume then "Assume" else "Check")
                [("relation", MInt 3), ("left", zero), ("right", record "ValueRef::Local" [("local", MInt (toInteger local))])]
        pure (map make (drop (length values - count) values), b1)
  where
    count = length (M.fnSizeParams fn)

-- Facts guaranteed by a value's type are trusted in the same places as in
-- the reference validator: parameters and values assigned to typed locals.
typeSteps :: Rules -> Map.Map Name M.TypeDecl -> Map.Map Name [ValidationStatement] -> M.Function -> M.Local -> Build -> Maybe ([MirValue], Build)
typeSteps rules types invariants fn local@(M.Local number) b0
    | Map.member (opaqueKey local) (M.specEnv (M.fnSpec fn)) = Just ([], b0)
    | otherwise = do
        decl <- Map.lookup local (M.fnLocals fn)
        facts (M.localType decl) b0
  where
    value = record "ValueRef::Local" [("local", MInt (toInteger number))]
    assume relation a b = step "Assume" [("relation", MInt relation), ("left", a), ("right", b)]
    wordRangeSteps signed bits b = do
        let (lowValue, highValue) = wordRange signed bits
        (low, b1) <- operand (M.Const (M.CInt lowValue)) b
        (high, b2) <- operand (M.Const (M.CInt highValue)) b1
        pure ([assume 3 low value, assume 2 value high], b2)
    facts TByte b = wordRangeSteps False 8 b
    facts (TWord signed bits) b = wordRangeSteps signed bits b
    facts (TArrayOf _ (SizeConst size)) b = sized size b
    -- (a value lent is a value of its type, with the facts of its type)
    facts (TRef inner) b = facts inner b
    -- (in the library a list and a Box are the structs they are made of)
    facts ty@(TNamed base _) b | buildPhysical b, base `elem` [storageList (buildStorage b), storageBox (buildStorage b)] = structFacts ty b
    facts ty b | Just (TArrayOf _ (SizeConst size)) <- boxContent (buildStorage b) ty = sized size b
    facts (TArrayOf _ (SizeParam name)) b = sizedByParam name b
    facts ty b | Just (TArrayOf _ (SizeParam name)) <- boxContent (buildStorage b) ty = sizedByParam name b
    facts ty b | Just inner <- boxContent (buildStorage b) ty = facts inner b
    -- (a list has a size: the term is made, so what is inferred of a loop
    -- can speak of it; nothing is assumed of it here)
    facts ty b | isJust (listElement (buildStorage b) ty) || isJust (proofPackElement (buildStorage b) ty) = do
        let (i, b1) = fresh b
            localId = negate i - 1
        pure ([step "ApplyFresh" [("local", MInt localId), ("function", MInt (-13)), ("arguments", MList [value])]], b1)
    facts ty@(TNamed _ _) b = structFacts ty b
    facts _ b = Just ([], b)
    structFacts (TNamed base args) b = do
        let name = instanceName base args
            clauses = Map.findWithDefault [] base invariants
        case Map.lookup name types <|> Map.lookup base types of
            Just (M.StructDecl fs) -> do
                let fields = map fst fs
                (projections, env, b1) <- foldM project ([], Map.empty, b) fields
                let (constructor, b2) = namedFunction ("ctor:" ++ name) b1
                    (i, b3) = fresh b2
                    clocal = negate i - 1
                    cref = record "ValueRef::Local" [("local", MInt clocal)]
                    argRefs = [record "ValueRef::Local" [("local", MInt (localNum l))] | f <- fields, Just (M.Copy l) <- [Map.lookup f env]]
                    create = step "ApplyFresh" [("local", MInt clocal), ("function", MInt constructor), ("arguments", MList argRefs)]
                    known = assume 0 value cref
                    (fieldIds, b4) = foldl (\(ids, bb) f -> let (fid, bb') = namedFunction ("field:" ++ f) bb in (ids ++ [fid], bb')) ([], b3) fields
                    b5 = b4{ctorFields = nub ([(constructor, fid, toInteger idx) | (idx, fid) <- zip [0 ..] fieldIds] ++ ctorFields b4)}
                (assumptions, b6) <- if null clauses then pure ([], b5) else contractSteps rules True env clauses b5
                pure (projections ++ [create, known] ++ assumptions, b6)
            _ -> if null clauses then Just ([], b) else do
                fields <- case Map.lookup name types <|> Map.lookup base types of Just (M.StructDecl fs) -> Just (map fst fs); _ -> Nothing
                (projections, env, b1) <- foldM project ([], Map.empty, b) fields
                (assumptions, b2) <- contractSteps rules True env clauses b1
                pure (projections ++ assumptions, b2)
    structFacts _ b = Just ([], b)
    sized size b = do
        (expected, b1) <- operand (M.Const (M.CInt size)) b
        let (i, b2) = fresh b1
            localId = negate i - 1
            sizeRef = record "ValueRef::Local" [("local", MInt localId)]
            apply = step "ApplyFresh" [("local", MInt localId), ("function", MInt (-13)), ("arguments", MList [value])]
        pure ([apply, assume 0 sizeRef expected], b2)
    sizedByParam name b = case [p | p <- sizeParams, Just d <- [Map.lookup p (M.fnLocals fn)], M.localName d == Just name] of
        param : _ -> do
            (expected, b1) <- operand (M.Copy param) b
            let (i, b2) = fresh b1
                localId = negate i - 1
                sizeRef = record "ValueRef::Local" [("local", MInt localId)]
                apply = step "ApplyFresh" [("local", MInt localId), ("function", MInt (-13)), ("arguments", MList [value])]
            pure ([apply, assume 0 sizeRef expected], b2)
        [] -> Just ([], b)
    sizeParams = drop (length (M.fnParams fn) - length (M.fnSizeParams fn)) (M.fnParams fn)
    project (steps, env, b) field = do
        let (function, b1) = namedFunction ("field:" ++ field) b
            (i, b2) = fresh b1
        if i <= toInteger (maxBound :: Int) then Just () else Nothing
        let localId = negate (fromInteger i) - 1
            fieldLocal = M.Local localId
            apply = step "ApplyFresh" [("local", MInt (toInteger localId)), ("function", MInt function), ("arguments", MList [value])]
        pure (steps ++ [apply], Map.insert field (M.Copy fieldLocal) env, b2)

-- Evaluate a pure expression (as inferred loop bounds are written) into
-- steps and a reference, mirroring proofOperand for proof terms.
exprOperand :: M.Env -> Expression -> Build -> Maybe ([MirValue], MirValue, Build)
exprOperand env expr b0 = case expr of
    Var name -> do
        o <- Map.lookup name env
        (v, b1) <- operand o b0
        pure ([], v, b1)
    Val (VInt value) -> do
        (v, b1) <- operand (M.Const (M.CInt value)) b0
        pure ([], v, b1)
    Val (VBool value) -> do
        (v, b1) <- operand (M.Const (M.CBool value)) b0
        pure ([], v, b1)
    F (Var "size") [arg] -> apply1 "size" (-13) arg
    F (Val (VFunct _ _ _ (BuiltinFunct Size) _)) [arg] -> apply1 "size" (-13) arg
    -- A trait method in a loop bound or variant (size of a Vec, say) is a
    -- call of the impl's function, as it is in a proof.
    F (Var name) args
        | Just (M.Const (M.CFn callee)) <- Map.lookup name env -> do
            if Set.member callee (buildInputReaders b0) then Nothing else Just ()
            (prefixes, refs, b1) <- foldM evalArg ([], [], b0) args
            let (function, b2) = namedFunction ("call:" ++ validatorSymbol callee) b1
                (i, b3) = fresh b2
                local = negate i - 1
                ref = record "ValueRef::Local" [("local", MInt local)]
                apply = step "ApplyFresh" [("local", MInt local), ("function", MInt function), ("arguments", MList refs)]
            (facts, b4) <- proofCallFacts callee refs local b3
            pure (prefixes ++ [apply] ++ facts, ref, b4)
      where
        evalArg (steps, refs, b) arg = do
            (more, ref, b') <- exprOperand env arg b
            pure (steps ++ more, refs ++ [ref], b')
    -- (s as E::V) in a loop's measure, which impl Clone writes for a
    -- variant's list: s, once it is proved to be that variant
    F (Val (VFunct _ _ _ (BuiltinFunct (Cast variantName)) _)) [arg] -> do
        (steps, value, b1) <- exprOperand env arg b0
        let (familyId, b2) = namedFunction ("enum:" ++ takeWhile (/= ':') variantName) b1
            (constructorId, b3) = namedFunction ("variant:" ++ variantName) b2
            require = withNote ("value is " ++ variantName) (step "RequireVariant" [("object", value), ("family", MInt familyId), ("constructor", MInt constructorId)])
        pure (steps ++ [require], value, b3)
    F (Val (VFunct _ _ _ (BuiltinFunct (Project _ field)) _)) [arg] ->
        exprOperand env (F (Val (builtinFunct (Field Nothing field))) [arg]) b0
    F (Val (VFunct _ _ _ (BuiltinFunct (Field owner field)) _)) [arg] -> do
        (steps, value, b1) <- exprOperand env arg b0
        let (function, b2) = namedFunction (fieldKey b1 owner field) b1
            (i, b3) = fresh b2
            local = negate i - 1
            ref = record "ValueRef::Local" [("local", MInt local)]
            apply = step "ApplyFresh" [("local", MInt local), ("function", MInt function), ("arguments", MList [value])]
        pure (steps ++ [apply], ref, b3)
    F (Val (VFunct _ _ _ (BuiltinFunct f) _)) [a, b] -> do
        op <- case f of
            Plus -> Just M.Add
            Minus -> Just M.Sub
            Times -> Just M.Mul
            _ -> Nothing
        (leftSteps, x, b1) <- exprOperand env a b0
        (rightSteps, y, b2) <- exprOperand env b b1
        let (i, b3) = fresh b2
            local = negate i - 1
            ref = record "ValueRef::Local" [("local", MInt local)]
            apply = step "ApplyFresh" [("local", MInt local), ("function", MInt (functionId op)), ("arguments", MList [x, y])]
        pure (leftSteps ++ rightSteps ++ [apply], ref, b3)
    _ -> Nothing
  where
    apply1 _ function arg = do
        (steps, value, b1) <- exprOperand env arg b0
        let (i, b2) = fresh b1
            local = negate i - 1
            ref = record "ValueRef::Local" [("local", MInt local)]
            apply = step "ApplyFresh" [("local", MInt local), ("function", MInt function), ("arguments", MList [value])]
        pure (steps ++ [apply], ref, b2)


localValue :: M.Local -> MirValue
localValue local = record "ValueRef::Local" [("local", MInt (localNum local))]

temporary :: Build -> (M.Local, MirValue, Build)
temporary b = let (i, next) = fresh b; local = M.Local (fromInteger (negate i - 1)) in (local, localValue local, next)

operandLocal :: M.Operand -> Maybe M.Local
operandLocal (M.Copy local) = Just local
operandLocal (M.Move local) = Just local
operandLocal _ = Nothing

-- The place each reference local of a function is to, when every assignment
-- of it agrees: a borrow, a copy of a reference, or a call that returns a
-- reference from one of its arguments. A local lent two different places, and
-- what is copied from it, gets none here (the may-places, candidatePlaces,
-- describe it), and is listed apart.
borrowsAgreed :: Storage -> Map.Map Name M.TypeDecl -> Map.Map Name M.Function -> M.Function -> (Map.Map M.Local (M.Local, [M.RefStep]), Set.Set M.Local)
borrowsAgreed storage types functions fn = loop (Map.empty, Set.empty)
  where
    stmts = concatMap M.blockStatements (Map.elems (M.fnBlocks fn))
    terms = map M.blockTerminator (Map.elems (M.fnBlocks fn))
    seeds = [(d, (root, steps)) | M.Assign d (M.Borrow root steps _) <- stmts]
    edges = [(d, src) | M.Assign d (M.Use (M.Copy src)) <- stmts] ++ [(d, src) | M.Assign d (M.Use (M.Move src)) <- stmts] ++ callEdges
    callEdges =
        [ (dest, src)
        | M.Call (M.Const (M.CFn name)) args dest _ <- terms
        , Just callee <- [Map.lookup name functions]
        , [from] <- [M.specFrom (M.fnSpec callee)]
        , Just idx <- [lookup from (zip (paramNamesOf callee) [0 ..])]
        , idx < length args
        , identityResult storage types callee idx
        , M.Copy src <- [args !! idx]
        ]
    loop state@(known, conflicted) =
        let places = Map.fromListWith (\a b -> nub (a ++ b)) ([(d, [place]) | (d, place) <- seeds] ++ [(d, [place]) | (d, src) <- edges, Just place <- [Map.lookup src known]])
            conflicted' = Set.union conflicted (Map.keysSet (Map.filter ((> 1) . length) places)) `Set.union` Set.fromList [d | (d, src) <- edges, Set.member src conflicted]
            known' = Map.fromList [(d, place) | (d, [place]) <- Map.toList places, Set.notMember d conflicted']
            next = (known', conflicted')
         in if next == state then state else loop next

-- (a result under a parameter is that parameter's referent itself only when the callee's checked origins are that
-- parameter alone and the parameter's type has, completely, exactly one place of the result's type, the whole of it;
-- a result that may be a part of it is placed by the may-places, candidatePlaces, or not at all)
identityResult :: Storage -> Map.Map Name M.TypeDecl -> M.Function -> Int -> Bool
identityResult storage types callee idx = case (M.fnReturns callee, drop idx (M.fnParams callee)) of
    (Just result, param : _) | Just decl <- Map.lookup param (M.fnLocals callee) ->
        M.fnFrom callee == [param] && fieldPaths storage True types (unref result) (unref (M.localType decl)) == Just [[]]
    _ -> False

paramNamesOf :: M.Function -> [Variable]
paramNamesOf f = [n | p <- M.fnParams f, Just d <- [Map.lookup p (M.fnLocals f)], Just n <- [M.localName d]]

-- Targets and reference-valued members share one fixed point. A holder's own
-- storage is distinct from the storage its reference fields depend on.
type RefTargets = Map.Map M.Local [(M.Local, Maybe [M.RefStep])]

type RefMembers = [((M.Local, [M.RefStep]), [(M.Local, Maybe [M.RefStep])])]

memberLookup :: (M.Local, [M.RefStep]) -> RefMembers -> [(M.Local, Maybe [M.RefStep])]
memberLookup key = fromMaybe [] . lookup key

memberInsert :: (M.Local, [M.RefStep]) -> [(M.Local, Maybe [M.RefStep])] -> RefMembers -> RefMembers
memberInsert key points members = (key, nub (points ++ memberLookup key members)) : filter ((/= key) . fst) members

unref :: Type -> Type
unref (TRef inner) = inner
unref (TMutRef inner) = inner
unref ty = ty

referenceType :: Type -> Bool
referenceType TRef{} = True
referenceType TMutRef{} = True
referenceType _ = False

scalarType :: Type -> Bool
scalarType TInt = True
scalarType TBool = True
scalarType TByte = True
scalarType TWord{} = True
scalarType _ = False

fieldsOf :: Map.Map Name M.TypeDecl -> Type -> Maybe (Name, [(Variable, Type)])
fieldsOf types (TNamed base args) = do
    let name = instanceName base args
    M.StructDecl fields <- Map.lookup name types <|> Map.lookup base types
    pure (name, fields)
fieldsOf types (TVariant name) = case Map.lookup name types of
    Just (M.StructDecl fields) -> Just (name, fields)
    _ -> case [fields | (family, M.EnumDecl variants) <- Map.toList types, (variant, fields) <- variants, name == variant || name == family ++ "::" ++ variant] of
        [fields] -> Just (name, fields)
        _ -> Nothing
fieldsOf _ _ = Nothing

typeContainsReferences :: Storage -> Map.Map Name M.TypeDecl -> Type -> Bool
typeContainsReferences storage types = go []
  where
    go _ ty | referenceType ty = True
    -- (List and Box hold their argument; their declared fields can add reference-bearing storage independently of it)
    go seen ty@(listElement storage -> Just inner) = go seen inner || holdsRefStored storage types ty
    go seen ty@(boxContent storage -> Just inner) = go seen inner || holdsRefStored storage types ty
    go seen (TUninit inner) = go seen inner
    go seen (TArrayOf inner _) = go seen inner
    go seen ty | Just (ctor, fields) <- fieldsOf types ty = ctor `notElem` seen && any (go (ctor : seen) . snd) fields
    go seen (TNamed base args) = case Map.lookup (instanceName base args) types <|> Map.lookup base types of
        Just (M.EnumDecl variants) -> base `notElem` seen && any (any (go (base : seen) . snd) . snd) variants
        _ -> True
    go _ TInt = False
    go _ TByte = False
    go _ TBool = False
    go _ (TWord _ _) = False
    go _ TFn{} = False
    go _ TFnContract{} = False
    -- (a type this cannot see into may hold one)
    go _ _ = True

referenceLeaves :: Storage -> Map.Map Name M.TypeDecl -> Type -> Maybe [([M.RefStep], Type)]
referenceLeaves storage types = go [] 0
  where
    go _ _ ty | not (typeContainsReferences storage types ty) = Just []
    go _ _ ty | referenceType ty = do guard (not (typeContainsReferences storage types (unref ty))); pure [([], ty)]
    go _ _ ty | Just _ <- listElement storage ty = do guard (not (typeContainsReferences storage types ty)); pure []
    go seen depth (boxContent storage -> Just inner) = go seen (depth + 1) inner
    go seen depth ty | Just (ctor, fields) <- fieldsOf types ty =
        if ctor `elem` seen || depth >= 16 then do guard (not (typeContainsReferences storage types ty)); pure [] else
            concat <$> mapM (\(field, fieldTy) -> map (\(path, leaf) -> (M.RefField ctor field : path, leaf)) <$> go (ctor : seen) (depth + 1) fieldTy) fields
    go seen depth (TNamed base args) | Just (M.EnumDecl variants) <- Map.lookup (instanceName base args) types <|> Map.lookup base types = do
        guard (depth < 16 && base `notElem` seen)
        concat <$> mapM (\(variant, fields) -> concat <$> mapM (\(field, ty) -> map (\(path, leaf) -> (M.RefField (if "::" `isInfixOf` variant then variant else base ++ "::" ++ variant) field : path, leaf)) <$> go (base : seen) (depth + 1) ty) fields) variants
    go _ _ ty@(TArrayOf _ _) = do guard (not (typeContainsReferences storage types ty)); pure []
    go _ _ ty = do guard (not (typeContainsReferences storage types ty)); pure []

heldParams :: Storage -> Map.Map Name M.TypeDecl -> Map.Map Name M.Function -> M.Function -> Maybe [(M.Local, [([M.RefStep], Type)])]
heldParams storage types functions fn = do
    parts <- mapM one (M.fnParams fn)
    let held = [(param, leaves) | (param, leaves) <- parts, param `notElem` M.fnMutBorrowed fn, any (\(_, ty) -> case ty of TMutRef{} -> True; _ -> False) leaves]
    guard (all (\(param, leaves) -> length leaves == 1 && all (\(path, ty) -> not (null path) && scalarType (unref ty)) leaves && not (assigned param)) held)
    guard (null held || not ("extern " `isPrefixOf` M.fnName fn))
    guard (null held || not (any mutatesSlots blocks))
    pure held
  where
    blocks = Map.elems (M.fnBlocks fn)
    -- (a parameter is a reference, of a type whose places holding references are all known, or of one this cannot
    -- see into or does not support: only the second can be held; what a call does through the third the caller makes
    -- stale, as for any value given that may hold a reference, callStale)
    one param = do
        ty <- M.localType <$> Map.lookup param (M.fnLocals fn)
        pure (param, case (referenceType ty, referenceLeaves storage types ty) of
            (True, _) -> []
            (False, Just leaves) -> leaves
            (False, Nothing) -> [])
    assigned param = any (\blk -> any (\st -> case st of M.Assign d _ -> d == param; M.Peek d _ -> d == param; _ -> False) (M.blockStatements blk) || case M.blockTerminator blk of M.Call _ _ d _ -> d == param; _ -> False) blocks
    mutatesSlots blk = any slotWrite (M.blockStatements blk) || case M.blockTerminator blk of
        M.Call (M.Const (M.CFn name)) _ _ _ -> case Map.lookup name functions of
            Just callee -> any (\p -> p `elem` M.fnMutBorrowed callee && maybe True (not . null) (M.localType <$> Map.lookup p (M.fnLocals callee) >>= referenceLeaves storage types . unref)) (M.fnParams callee)
            Nothing -> True
        M.Call _ _ _ _ -> True
        _ -> False
    slotWrite (M.AssignRef root _ (M.Use value)) = maybe False (typeContainsReferences storage types . unref) (M.localType <$> Map.lookup root (M.fnLocals fn)) || case operandLocal value >>= (\l -> M.localType <$> Map.lookup l (M.fnLocals fn)) of
        Just ty -> maybe True (not . null) (referenceLeaves storage types ty)
        Nothing -> False
    slotWrite M.AssignRef{} = True
    slotWrite _ = False

heldParamsForTest :: M.Program -> M.Function -> Maybe [(M.Local, [([M.RefStep], Type)])]
heldParamsForTest p = heldParams (M.progStorage p) (M.progTypes p) (M.progFunctions p)

literalListLength :: M.Function -> M.Operand -> Maybe Integer
literalListLength fn = operandLength []
  where
    operandLength _ (M.Const (M.CList values)) = Just (toInteger (length values))
    operandLength seen op = do
        local <- operandLocal op
        guard (local `notElem` seen && local `notElem` M.fnParams fn)
        let definitions = [rv | blk <- Map.elems (M.fnBlocks fn), M.Assign dest rv <- M.blockStatements blk, dest == local]
            returned = any (\blk -> case M.blockTerminator blk of M.Call _ _ dest _ -> dest == local; _ -> False) (Map.elems (M.fnBlocks fn))
        guard (not returned && not (null definitions))
        sizes <- mapM (rvalueLength (local : seen)) definitions
        case nub sizes of [size] -> Just size; _ -> Nothing
    rvalueLength _ (M.MakeList values) = Just (toInteger (length values))
    rvalueLength seen (M.ListOp M.Push [source, _]) = (+ 1) <$> operandLength seen source
    rvalueLength seen (M.Use source) = operandLength seen source
    rvalueLength seen (M.CopyOf source) = operandLength seen source
    rvalueLength _ _ = Nothing

localReferenceLeaves :: Storage -> Map.Map Name M.TypeDecl -> M.Function -> M.Local -> Maybe [([M.RefStep], Type)]
localReferenceLeaves storage types fn = go []
  where
    go seen local = do
        guard (local `notElem` seen)
        ty <- unref . M.localType <$> Map.lookup local (M.fnLocals fn)
        case ty of
            (listElement storage -> Just inner) | typeContainsReferences storage types inner -> do
                let definitions = [rv | blk <- Map.elems (M.fnBlocks fn), M.Assign dest rv <- M.blockStatements blk, dest == local]
                    called = any (\blk -> case M.blockTerminator blk of M.Call _ _ dest _ -> dest == local; _ -> False) (Map.elems (M.fnBlocks fn))
                guard (not (null definitions) && not called && local `notElem` M.fnParams fn)
                paths <- mapM (shape (local : seen) inner) definitions
                pure (nub (concat paths))
            _ -> referenceLeaves storage types ty
    shape _ inner (M.MakeList values) = do
        leaves <- referenceLeaves storage types inner
        pure [(M.RefIndex (M.Const (M.CInt index)) : path, leaf) | (index, _) <- zip [0 ..] values, (path, leaf) <- leaves]
    shape _ inner (M.ListOp M.Push [source, _]) = do
        count <- (+ 1) <$> literalListLength fn source
        leaves <- referenceLeaves storage types inner
        pure [(M.RefIndex (M.Const (M.CInt index)) : path, leaf) | index <- [0 .. count - 1], (path, leaf) <- leaves]
    shape seen _ (M.Use op) = operandLocal op >>= go seen
    shape seen _ (M.CopyOf op) = operandLocal op >>= go seen
    shape _ _ _ = Nothing

localReferenceLeavesForTest :: M.Program -> M.Function -> M.Local -> Maybe [([M.RefStep], Type)]
localReferenceLeavesForTest p = localReferenceLeaves (M.progStorage p) (M.progTypes p)

candidateInitial :: Storage -> Map.Map Name M.TypeDecl -> Map.Map Name M.Function -> M.Function -> Maybe ([(M.Local, [([M.RefStep], Type)])], (RefTargets, RefMembers))
candidateInitial storage types functions fn = do
    paramLeaves <- mapM (\p -> do ty <- localTy p; leaves <- referenceLeaves storage types (unref ty); pure (p, leaves)) (M.fnParams fn)
    held <- heldParams storage types functions fn
    let virtual = [p | (p, _) <- held]
        initialMembers = [((p, path), [(p, if p `elem` virtual then Just path else Nothing)]) | (p, leaves) <- paramLeaves, (path, _) <- leaves]
    pure (held, (initialTargets, initialMembers))
  where
    localTy l = M.localType <$> Map.lookup l (M.fnLocals fn)
    isReference l = maybe False referenceType (localTy l)
    initialTargets = Map.fromList [(p, [(p, Nothing)]) | p <- M.fnParams fn, isReference p]

addCandidateTargets :: RefTargets -> M.Local -> [(M.Local, Maybe [M.RefStep])] -> RefTargets
addCandidateTargets table key values = Map.insertWith (\a b -> nub (a ++ b)) key values table

candidateRoots :: (M.Local -> Bool) -> RefTargets -> M.Local -> [(M.Local, Maybe [M.RefStep])]
candidateRoots isReference targets source
    | not (isReference source) = [(source, Just [])]
    | otherwise = Map.findWithDefault [] source targets

candidateStatement :: Storage -> Map.Map Name M.TypeDecl -> M.Function -> (RefTargets, RefMembers) -> M.Statement -> (RefTargets, RefMembers)
candidateStatement storage types fn = transfer
  where
    isReference l = maybe False (referenceType . M.localType) (Map.lookup l (M.fnLocals fn))
    roots = candidateRoots isReference
    member targets members source path = concat [case prefix of
        Just steps -> memberLookup (root, steps ++ path) members
        Nothing -> [(root, Nothing)] | (root, prefix) <- roots targets source]
    copies targets members dest source prefix = case localReferenceLeaves storage types fn dest of
        Just leaves -> foldl (\m (path, _) -> memberInsert (dest, path) (member targets members source (prefix ++ path)) m) members leaves
        Nothing -> members
    transfer (targets, members) stmt = case stmt of
        M.Assign dest (M.Borrow root steps _) -> (addCandidateTargets targets dest [(base, (++) <$> prefix <*> Just steps) | (base, prefix) <- roots targets root], members)
        M.Assign dest (M.Use source) | Just src <- operandLocal source -> copy dest src
        M.Assign dest (M.CopyOf source) | Just src <- operandLocal source -> copy dest src
        M.Assign dest (M.Deref source) | Just src <- operandLocal source -> copy dest src
        M.Assign dest (M.MakeBox source) | Just src <- operandLocal source ->
            if isReference src then (targets, memberInsert (dest, []) (roots targets src) members) else (targets, copies targets members dest src [])
        M.Assign dest (M.Unbox source) | Just src <- operandLocal source ->
            if isReference dest then (addCandidateTargets targets dest (member targets members src []), members) else (targets, copies targets members dest src [])
        M.Assign dest (M.AsVariant source _) | Just src <- operandLocal source -> copy dest src
        M.Assign dest (M.ReadField source owner field) | Just src <- operandLocal source ->
            let path = [M.RefField owner field] in if isReference dest then (addCandidateTargets targets dest (member targets members src path), members) else (targets, copies targets members dest src path)
        M.Assign dest (M.MakeData ctor fields) -> (targets, foldl (made ctor dest) members fields)
        M.Assign dest (M.MakeList values) -> (targets, foldl (\table (index, op) -> case operandLocal op of
            Just source | isReference source -> memberInsert (dest, [M.RefIndex (M.Const (M.CInt index))]) (roots targets source) table
            Just source -> foldl (\m ((root, path), points) -> if root == source then memberInsert (dest, M.RefIndex (M.Const (M.CInt index)) : path) points m else m) table members
            Nothing -> table) members (zip [0 ..] values))
        M.Assign dest (M.ListOp M.Push [source, value]) | Just index <- literalListLength fn source, Just child <- operandLocal value ->
            let copied = case operandLocal source of
                    Just src -> foldl (\m ((root, path), points) -> if root == src then memberInsert (dest, path) points m else m) members members
                    Nothing -> members
                appended = if isReference child then memberInsert (dest, [M.RefIndex (M.Const (M.CInt index))]) (roots targets child) copied else foldl (\m ((root, path), points) -> if root == child then memberInsert (dest, M.RefIndex (M.Const (M.CInt index)) : path) points m else m) copied members
             in (targets, appended)
        M.Assign dest (M.ListOp M.First [source]) | Just src <- operandLocal source -> element dest src (M.Const (M.CInt 0))
        M.Assign dest (M.ListOp M.Get [source, index]) | Just src <- operandLocal source -> element dest src index
        M.AssignRef root steps (M.Use source) | Just src <- operandLocal source ->
            (targets, foldl (replace src) members [(base, prefix ++ steps) | (base, Just prefix) <- roots targets root])
        _ -> (targets, members)
      where
        -- (an element that is a reference is the reference stored there: the places the members of that element are to;
        -- at an index not known here, those of every element)
        element dest src index
            | isReference dest = (addCandidateTargets targets dest (storedAt src index), members)
            | otherwise = (targets, copies targets members dest src [M.RefIndex index])
        storedAt src index = case index of
            M.Const (M.CInt _) -> member targets members src [M.RefIndex index]
            _ -> concat [points | (root, Just prefix) <- roots targets src, ((owner, path), points) <- members, owner == root, Just (M.RefIndex _ : rest) <- [stripPrefix' prefix path], null rest] ++ [(root, Nothing) | (root, Nothing) <- roots targets src]
        stripPrefix' prefix path = if prefix `isPrefixOf` path then Just (drop (length prefix) path) else Nothing
        copy dest src = if isReference dest then (addCandidateTargets targets dest (roots targets src), members) else (targets, copies targets members dest src [])
        made ctor dest table (field, source) = case (operandLocal source, (fieldsOf types (TNamed ctor []) <|> fieldsOf types (TVariant ctor)) >>= lookup field . snd) of
            (Just src, Just ty) | referenceType ty -> memberInsert (dest, [M.RefField ctor field]) (roots targets src) table
            (Just src, Just ty) | typeContainsReferences storage types ty -> foldl (\m ((root, path), points) -> if root == src then memberInsert (dest, M.RefField ctor field : path) points m else m) table (members)
            _ -> table
        replace src table (root, path)
            | isReference src = memberInsert (root, path) (roots targets src) table
            | otherwise = foldl (\m ((r, sub), points) -> if r == src then memberInsert (root, path ++ sub) points m else m) table (members)

candidateCall :: Storage -> Map.Map Name M.TypeDecl -> Map.Map Name M.Function -> M.Function -> (RefTargets, RefMembers) -> M.Terminator -> (RefTargets, RefMembers)
candidateCall storage types functions fn = call
  where
    localTy l = M.localType <$> Map.lookup l (M.fnLocals fn)
    isReference l = maybe False referenceType (localTy l)
    roots = candidateRoots isReference
    bounded targets members source = nub (roots targets source ++ concat
        [points | (root, Just prefix) <- roots targets source, ((owner, path), points) <- members, owner == root, prefix `isPrefixOf` path])
    call (targets, members) (M.Call called args dest _) = case candidateCallee functions called of
        Just callee ->
            let sources = [(src, scalarIdentity callee p) | (p, arg) <- zip (M.fnParams callee) args, p `elem` M.fnFrom callee, Just src <- [operandLocal arg]]
                points = case exactPoint targets members callee sources of
                    Just point | not (any snd sources) -> [point]
                    _ -> [(root, if exact then path else Nothing) | (src, exact) <- sources, (root, path) <- bounded targets members src]
                leaves = fromMaybe [] (localReferenceLeaves storage types fn dest)
                unknown = nub [(root, Nothing) | arg <- args, Just source <- [operandLocal arg], (root, _) <- bounded targets members source]
                invalidated = foldl (\m (param, arg) -> case (M.localType <$> Map.lookup param (M.fnLocals callee), operandLocal arg) of
                    (Just ty, Just source) | param `elem` M.fnMutBorrowed callee, typeContainsReferences storage types (unref ty) ->
                        foldl (\table ((owner, prefix), (path, _)) -> memberInsert (owner, prefix ++ path) unknown table) m
                            [((owner, prefix), leaf) | (owner, Just prefix) <- roots targets source, leaf <- fromMaybe [] (referenceLeaves storage types (unref ty))]
                    _ -> m) members (zip (M.fnParams callee) args)
             in if isReference dest then (addCandidateTargets targets dest points, invalidated) else (targets, foldl (\m (path, _) -> memberInsert (dest, path) points m) invalidated leaves)
        Nothing -> (targets, members)
    call info _ = info
    -- The one place a result under `from` is to, when the declared types show it: every place it may be in is a known
    -- path of an argument (never an unknown one), and FieldPaths lists, completely, exactly one place of the result's
    -- type in all of them together
    exactPoint targets members callee sources = do
        result <- M.fnReturns callee
        target <- case result of TRef inner -> Just inner; TMutRef inner -> Just inner; _ -> Nothing
        guard (not (null sources))
        entries <- mapM (\(root, path) -> (,) root <$> path) [entry | (src, _) <- sources, entry <- bounded targets members src]
        found <- concat <$> mapM (\(root, prefix) -> do
            ty <- placeType root prefix
            paths <- fieldPaths storage True types target ty
            pure [(root, prefix ++ map (uncurry M.RefField) path) | path <- paths]) entries
        case nub found of
            [(root, path)] -> Just (root, Just path)
            _ -> Nothing
    -- (the type of the value at a known path of a local: what a reference local stands for is its referent)
    placeType root path = do
        ty <- localTy root
        foldM (\current refStep -> case refStep of
            M.RefField ctor field -> do
                (name, fields) <- fieldsOf types current
                guard (name == ctor)
                lookup field fields
            _ -> Nothing) (unref ty) path
    scalarIdentity callee param = case (M.fnReturns callee, M.localType <$> Map.lookup param (M.fnLocals callee)) of
        (Just result, Just source) -> referenceType result && scalarType (unref result) && unref result == unref source
        _ -> False

candidateStatements :: Storage -> Map.Map Name M.TypeDecl -> M.Function -> (RefTargets, RefMembers) -> (RefTargets, RefMembers)
candidateStatements storage types fn initial =
    foldl (candidateStatement storage types fn) initial (concatMap M.blockStatements (Map.elems (M.fnBlocks fn)))

candidateRound :: Storage -> Map.Map Name M.TypeDecl -> Map.Map Name M.Function -> M.Function -> (RefTargets, RefMembers) -> (RefTargets, RefMembers)
candidateRound storage types functions fn initial =
    foldl (candidateCall storage types functions fn) (candidateStatements storage types fn initial) (map M.blockTerminator (Map.elems (M.fnBlocks fn)))

candidateStatementsForTest, candidateRoundForTest :: M.Program -> M.Function -> Maybe (RefTargets, RefMembers)
candidateStatementsForTest = candidatePassForTest $ \storage types _ -> candidateStatements storage types
candidateRoundForTest = candidatePassForTest candidateRound

candidatePassForTest
    :: (Storage -> Map.Map Name M.TypeDecl -> Map.Map Name M.Function -> M.Function -> (RefTargets, RefMembers) -> (RefTargets, RefMembers))
    -> M.Program -> M.Function -> Maybe (RefTargets, RefMembers)
candidatePassForTest pass p fn = do
    guard (candidateInputsSupported storage types functions fn)
    (_, initial) <- candidateInitial storage types functions fn
    pure (pass storage types functions fn initial)
  where
    storage = M.progStorage p
    types = M.progTypes p
    functions = M.progFunctions p

candidatePlaces :: Storage -> Aliasing -> Map.Map Name M.TypeDecl -> Map.Map Name M.Function -> M.Function -> Maybe (RefTargets, RefMembers)
candidatePlaces storage alias types functions fn = do
    (held, initial) <- candidateInitial storage types functions fn
    close held 0 initial
  where
    stmts = concatMap M.blockStatements (Map.elems (M.fnBlocks fn))
    terms = [(bid, M.blockTerminator blk) | (bid, blk) <- Map.toList (M.fnBlocks fn)]
    localTy l = M.localType <$> Map.lookup l (M.fnLocals fn)
    isReference l = maybe False referenceType (localTy l)
    produced = [d | M.Assign d _ <- stmts, isReference d] ++ [d | (_, M.Call _ _ d _) <- terms, isReference d]
    heldProduced = nub [d | d <- [d' | M.Assign d' _ <- stmts] ++ [d' | (_, M.Call _ _ d' _) <- terms], not (isReference d), maybe False (typeContainsReferences storage types . unref) (localTy d)]
    roots = candidateRoots isReference
    calleeAt _ = candidateCallee functions
    unstable = unstableIndexLocals fn
    stabilize (root, Just path) | any (\s -> case s of M.RefIndex o -> maybe False (`Set.member` unstable) (operandLocal o); _ -> False) path = (root, Nothing)
    stabilize point = point
    permitted held targets root suffix = all (\(owner, prefix) -> case lookup owner held of
        Nothing -> True
        Just leaves -> case prefix of Just path -> path ++ suffix `elem` map fst leaves; Nothing -> False) (roots targets root)
    preservesPrivate held targets st = case st of
        M.AssignRef root suffix _ -> permitted held targets root suffix
        _ -> True
    preservesCall held targets (bid, M.Call called args _ _) = case calleeAt bid called of
        Just callee -> all (\(param, arg) -> param `notElem` M.fnMutBorrowed callee || maybe False (\root -> permitted held targets root []) (operandLocal arg)) (zip (M.fnParams callee) args)
        Nothing -> null held
    preservesCall _ _ _ = True
    close held count info@(targets, members) = do
        guard (count <= 100 && candidateInputsSupported storage types functions fn)
        let (nextTargets, nextMembers) = candidateRound storage types functions fn info
            next = (Map.map (sortOn show . nub . map stabilize) nextTargets, sortOn (show . fst) [(key, sortOn show (nub (map stabilize values))) | (key, values) <- nextMembers])
            points = concat (Map.elems (fst next)) ++ concatMap snd (snd next)
        guard (all (\(_, path) -> maybe True ((<= 16) . length) path) points)
        if next == info then do
            guard (all (\d -> not (null (Map.findWithDefault [] d targets))) produced)
            -- (every place a held reference is kept has where it may be to: none known is not none)
            guard (all (not . null . snd) members)
            guard (all (\d -> case localReferenceLeaves storage types fn d of
                Just leaves -> all (\(path, _) -> not (null (memberLookup (d, path) members))) leaves
                Nothing -> False) heldProduced)
            guard (all (preservesPrivate held targets) stmts && all (preservesCall held targets) terms)
            pure (targets, members)
        else close held (count + 1) next

candidateCallee :: Map.Map Name M.Function -> M.Operand -> Maybe M.Function
candidateCallee functions (M.Const (M.CFn name)) = Map.lookup name functions
candidateCallee _ _ = Nothing

candidateInputsSupported :: Storage -> Map.Map Name M.TypeDecl -> Map.Map Name M.Function -> M.Function -> Bool
candidateInputsSupported storage types functions fn = all supported stmts && all covered terms
  where
    blocks = Map.elems (M.fnBlocks fn)
    stmts = concatMap M.blockStatements blocks
    terms = map M.blockTerminator blocks
    localTy l = M.localType <$> Map.lookup l (M.fnLocals fn)
    isReference l = maybe False referenceType (localTy l)
    holdsReferences = typeContainsReferences storage types . unref
    hasLeaves l = isJust (localReferenceLeaves storage types fn l)
    tracked d = isReference d || maybe False holdsReferences (localTy d)
    supported st = case st of
        M.Assign d _ | maybe False holdsReferences (localTy d), not (hasLeaves d) -> False
        M.Assign d _ | isReference d && maybe False (referenceType . unref) (localTy d) -> False
        M.Assign d rv | tracked d -> case rv of
            M.Borrow{} -> True
            M.MakeData{} -> not (isReference d)
            M.MakeList{} -> not (isReference d)
            M.ListOp M.Push [source, value] -> not (isReference d) && isJust (literalListLength fn source) && isJust (operandLocal value)
            M.ListOp M.First [source] -> maybe False hasLeaves (operandLocal source)
            M.ListOp M.Get [source, M.Const (M.CInt _)] -> maybe False hasLeaves (operandLocal source)
            M.AsVariant o _ -> not (isReference d) && isJust (operandLocal o)
            M.Use o -> isJust (operandLocal o)
            M.CopyOf o -> isJust (operandLocal o)
            M.ReadField o _ _ -> isJust (operandLocal o)
            M.Deref o -> not (isReference d) && isJust (operandLocal o)
            M.MakeBox o -> not (isReference d) && isJust (operandLocal o)
            M.Unbox o -> isJust (operandLocal o)
            _ -> False
        M.Peek d _ | tracked d -> False
        _ -> True
    covered (M.Call called args dest _) = case candidateCallee functions called of
        Just callee -> (not (tracked dest) || (hasLeaves dest && fromArguments callee args)) && updatesDescribed callee args
        Nothing -> not (tracked dest) && not (any (\arg -> maybe False holdsReferences (operandLocal arg >>= localTy)) args)
    covered _ = True
    fromArguments callee args = not (null (M.fnFrom callee)) && all supplied (M.fnFrom callee)
      where
        supplied param = case lookup param (zip (M.fnParams callee) [0 ..]) of
            Just idx -> idx < length args && isJust (operandLocal (args !! idx))
            Nothing -> False
    -- An update parameter must describe every place it may store a reference.
    updatesDescribed callee args = and
        [isJust (referenceLeaves storage types (unref ty)) | (param, _) <- zip (M.fnParams callee) args, param `elem` M.fnMutBorrowed callee, Just ty <- [M.localType <$> Map.lookup param (M.fnLocals callee)], holdsReferences ty]

unstableIndexLocals :: M.Function -> Set.Set M.Local
unstableIndexLocals fn = Set.fromList (repeated ++ loopAssigned)
  where
    blocks = Map.toList (M.fnBlocks fn)
    assigned = [d | (_, blk) <- blocks, M.Assign d _ <- M.blockStatements blk]
        ++ [d | (_, blk) <- blocks, M.Call _ _ d _ <- [M.blockTerminator blk]]
    repeated = [d | d <- assigned, length (filter (== d) assigned) > 1]
    regions = Map.elems (loopRegions fn)
    loopAssigned = [d | (bid, blk) <- blocks, any (Set.member bid) regions, M.Assign d _ <- M.blockStatements blk]

candidateInputsForTest :: M.Program -> M.Function -> Maybe (Set.Set M.Local)
candidateInputsForTest p fn = do
    guard (candidateInputsSupported (M.progStorage p) (M.progTypes p) (M.progFunctions p) fn)
    pure (unstableIndexLocals fn)

invariantParents :: Storage -> Aliasing -> Map.Map Name M.TypeDecl -> Map.Map Name [ValidationStatement] -> Map.Map Name M.Function -> M.Function -> Map.Map M.Local (Set.Set M.Local)
invariantParents storage alias types invariants functions fn = close Map.empty
  where
    takenPermissionTuple source dest = case Map.lookup source (M.fnLocals fn) of
        Just decl | Just name <- M.localName decl, "$tuple " `isPrefixOf` name
                  , ty@(TNamed base args) <- M.localType decl, Just [value, TBlock element] <- tupleParts ty ->
            value == element && referenceType value && maybe False ((== value) . M.localType) (Map.lookup dest (M.fnLocals fn))
                && all (null . (\n -> Map.findWithDefault [] n invariants)) [base, instanceName base args]
        _ -> False
    tracked local = maybe False (\ty -> referenceType ty || typeContainsReferences storage types ty) (M.localType <$> Map.lookup local (M.fnLocals fn))
    holder local = maybe False (typeContainsReferences storage types . unref) (M.localType <$> Map.lookup local (M.fnLocals fn))
    owner parents local = Map.findWithDefault Set.empty local parents `Set.union` (if holder local then Set.singleton local else Set.empty)
    parentsOf parents local = Map.findWithDefault Set.empty local parents
    put parents dest sources = if tracked dest then Map.insertWith Set.union dest sources parents else parents
    transfer parents stmt = case stmt of
        M.Assign dest (M.ReadField op _ _) | Just source <- operandLocal op ->
            put parents dest (if takenPermissionTuple source dest then parentsOf parents source else owner parents source)
        M.Assign dest (M.Borrow source _ _) -> put parents dest (owner parents source)
        M.Assign dest (M.MakeData _ fields) -> put parents dest (Set.unions [parentsOf parents source | (_, op) <- fields, Just source <- [operandLocal op]])
        M.Assign dest rv | [op] <- case rv of M.Use value -> [value]; M.CopyOf value -> [value]; M.MakeBox value -> [value]; M.Unbox value -> [value]; M.Deref value -> [value]; M.AsVariant value _ -> [value]; _ -> [], Just source <- operandLocal op -> put parents dest (parentsOf parents source)
        _ -> parents
    call parents _ (M.Call called args dest _) = case resolved of
        Just callee -> put parents dest (Set.unions [owner parents source | (param, arg) <- zip (M.fnParams callee) args, param `elem` M.fnFrom callee, Just source <- [operandLocal arg]])
        Nothing -> parents
      where
        resolved = case called of
            M.Const (M.CFn name) -> Map.lookup name functions
            _ -> Nothing
    call parents _ _ = parents
    close parents =
        let next = foldl (\p (bid, blk) -> call (foldl transfer p (M.blockStatements blk)) bid (M.blockTerminator blk)) parents (Map.toList (M.fnBlocks fn))
         in if next == parents then parents else close next

invariantParentsForTest :: M.Program -> M.Function -> Map.Map M.Local (Set.Set M.Local)
invariantParentsForTest p fn = invariantParents storage alias (M.progTypes p) (M.progInvariants p) (M.progFunctions p) fn
  where
    storage = M.progStorage p
    alias = aliasingOf storage (M.progTypes p) (M.progFunctions p) fn

worldReadersForTest :: M.Program -> (Set.Set Name, Set.Set Name)
worldReadersForTest p = (M.readersOfInput p, inputReadersOf (M.progFunctions p))

validationLiveness :: Storage -> Map.Map Name M.TypeDecl -> Map.Map Name M.Function -> M.Function -> (Map.Map M.BlockId [Set.Set M.Local], Map.Map M.BlockId (Set.Set M.Local))
validationLiveness storage types functions fn = liveness fn{M.fnBlocks = Map.mapWithKey observes (M.fnBlocks fn)}
  where
    peek values = M.Peek (M.Local (-1)) (M.MakeList values)
    used env names = [op | name <- nub names, Just op <- [Map.lookup name env]]
    proofUse env validation = case validation of
        ProofAssert proof -> used env (proofNames proof)
        Assume proof -> used env (proofNames proof)
        AssignProofVar _ expr -> used env (proofNames (exprToProof expr))
        _ -> Map.elems env
    statement st = case st of
        M.Ghost env (M.GhostValidation validation) -> peek (proofUse env validation)
        _ -> st
    held = map fst (fromMaybe [] (heldParams storage types functions fn))
    observes bid (M.BasicBlock stmts end) =
        let clauses = case Map.lookup bid (M.specLoops (M.fnSpec fn)) of
                Just spec -> concatMap (proofUse (M.loopEnv spec)) (M.loopInvariant spec)
                Nothing -> []
            outputs = case end of
                M.Return -> map M.Copy held ++ concatMap (proofUse (M.specEnv (M.fnSpec fn))) (M.specEnsures (M.fnSpec fn)) ++ [M.Copy (M.Local 0) | isJust (M.fnReturns fn)]
                _ -> []
         in M.BasicBlock (map statement stmts ++ [peek (clauses ++ outputs) | not (null clauses && null outputs)]) end

validationLivenessForTest :: M.Program -> M.Function -> (Map.Map M.BlockId [Set.Set M.Local], Map.Map M.BlockId (Set.Set M.Local))
validationLivenessForTest p = validationLiveness (M.progStorage p) (M.progTypes p) (M.progFunctions p)


-- Where a function's references go. A write through a reference is a write
-- of the place it is to, and every reference to a part of that place sees it.
-- A reference the bridge cannot place (one read out of a struct, a list or a
-- Box, or a call result no contract places) may be to any place a reference
-- escaped from into something the bridge does not follow.
-- (a function some reference of which is lent more than one place is in the bridge's subset only when every such
-- reference may be to known places only: a write through it is checked as a write of each, alternativeWrites)
modelled :: Aliasing -> Bool
modelled alias = all known (Set.toList (aliasJoined alias))
  where
    known r = case aliasCandidates alias of
        Just (targets, _) -> case Map.findWithDefault [] r targets of
            points@(_ : _) -> all (isJust . snd) points
            [] -> False
        Nothing -> False

data Aliasing = Aliasing
    { aliasBorrows :: Map.Map M.Local (M.Local, [M.RefStep]) -- the references to one place wherever they are assigned
    , aliasEscaped :: Set.Set M.Local -- the places of references that went where the bridge does not follow them
    , aliasEscapedPaths :: Map.Map M.Local [[M.RefStep]] -- the steps from each of those to the places lent
    , aliasUnplaced :: Set.Set M.Local -- the locals that hold a reference (shared or update) the bridge cannot place
    , aliasRefRoots :: Set.Set M.Local -- the update references among those, which a write can go through
    , aliasHolders :: Set.Set M.Local -- the locals that hold an update reference, or are a reference to something that does
    , aliasCallChanges :: Map.Map M.BlockId [M.Local] -- what the call ending a block may change besides its destination
    , aliasJoined :: Set.Set M.Local -- the references lent more than one place, or copied from one that is
    , aliasCandidates :: Maybe (RefTargets, RefMembers) -- every place each reference and each held reference may be to, when all of the function is described
    }

candidateResultForTest :: M.Program -> M.Function -> (Bool, Maybe (RefTargets, RefMembers))
candidateResultForTest p fn = (modelled alias, aliasCandidates alias)
  where
    alias = aliasingOf (M.progStorage p) (M.progTypes p) (M.progFunctions p) fn

trackedBorrowsForTest :: M.Program -> M.Function -> Map.Map M.Local (M.Local, [M.RefStep])
trackedBorrowsForTest p fn = aliasBorrows (aliasingOf (M.progStorage p) (M.progTypes p) (M.progFunctions p) fn)

aliasEffectsForTest :: M.Program -> M.Function
    -> ( Set.Set M.Local, Map.Map M.Local [[M.RefStep]], Set.Set M.Local, Set.Set M.Local, Set.Set M.Local
       , Map.Map M.BlockId [M.Local], [(M.Local, (M.Local, [M.RefStep], Bool), [M.Local], [M.Local])] )
aliasEffectsForTest p fn =
    ( aliasEscaped alias, aliasEscapedPaths alias, aliasUnplaced alias, aliasRefRoots alias, aliasHolders alias
    , aliasCallChanges alias
    , [(l, writeTarget alias l, staleAfter alias True l, writeReach alias l) | l <- Map.keys (M.fnLocals fn)] )
  where
    alias = aliasingOf (M.progStorage p) (M.progTypes p) (M.progFunctions p) fn

aliasingOf :: Storage -> Map.Map Name M.TypeDecl -> Map.Map Name M.Function -> M.Function -> Aliasing
aliasingOf storage types functions fn = alias
  where
    alias = Aliasing tracked escaped escapedPaths unplaced refRoots holders callChanges joined (candidatePlaces storage alias types functions fn)
    blocks = M.fnBlocks fn
    stmts = concatMap M.blockStatements (Map.elems blocks)
    terms = map M.blockTerminator (Map.elems blocks)
    locals = Map.toList (M.fnLocals fn)
    (agreed, joined) = borrowsAgreed storage types functions fn
    tracked = prune agreed
    -- (a reference also assigned something borrowsOf does not follow may be to another place)
    sources = Map.fromListWith (++) ([(d, [assignedFrom rv]) | M.Assign d rv <- stmts] ++ [(d, [Nothing]) | M.Peek d _ <- stmts] ++ [(d, [callSource t]) | t@(M.Call _ _ d _) <- terms])
    assignedFrom rv = case rv of
        M.Borrow{} -> Just Nothing
        M.Use (M.Copy src) -> Just (Just src)
        M.Use (M.Move src) -> Just (Just src)
        _ -> Nothing
    callSource (M.Call (M.Const (M.CFn name)) args _ _)
        | Just callee <- Map.lookup name functions
        , [from] <- M.specFrom (M.fnSpec callee)
        , Just idx <- lookup from (zip (paramNamesOf callee) [0 ..])
        , idx < length args
        , identityResult storage types callee idx
        , M.Copy src <- args !! idx = Just (Just src)
    callSource _ = Nothing
    prune m =
        let kept = Map.filterWithKey (\l _ -> l `notElem` M.fnParams fn && all (followed m) (Map.findWithDefault [Nothing] l sources)) m
         in if Map.size kept == Map.size m then m else prune kept
    followed _ (Just Nothing) = True
    followed m (Just (Just src)) = Map.member src m
    followed _ Nothing = False
    lender l = Map.member l tracked || l `elem` M.fnMutBorrowed fn
    lenders ops = [l | op <- ops, Just l <- [operandLocal op], lender l]
    operandLocal op = case op of
        M.Copy l -> Just l
        M.Move l -> Just l
        M.Const _ -> Nothing
    escapedPaths = Map.fromListWith (++) [(top, [above ++ steps]) | (l, steps) <- concatMap leaks stmts ++ concat [[(l, []) | l <- lenders args] | M.Call _ args _ _ <- terms], let (top, above) = resolveRef tracked l]
    escaped = Map.keysSet escapedPaths
    -- (only into something that can hold a reference: an update parameter
    -- is its referent's value, so reading it into a local lends nothing)
    leaks st = case st of
        M.Assign d (M.Borrow root steps _) -> [(root, steps) | not (Map.member d tracked)]
        M.Assign d (M.Use _) | Map.member d tracked -> []
        M.Assign d rv | canHold d -> [(l, []) | l <- rvalueLeaks rv]
        M.Peek d rv | canHold d -> [(l, []) | l <- rvalueLeaks rv]
        M.AssignRef root _ rv | storesRef root -> [(l, []) | l <- rvalueLeaks rv]
        _ -> []
    canHold l = maybe True (holdsRefStored storage types . M.localType) (Map.lookup l (M.fnLocals fn))
    storesRef l = maybe True (holdsRefStored storage types . referent . M.localType) (Map.lookup l (M.fnLocals fn))
    referent t = case t of
        TMutRef inner -> inner
        TRef inner -> inner
        _ -> t
    -- (reading through a reference, or a field of what it is to, lends nothing)
    rvalueLeaks rv = case rv of
        M.Deref _ -> []
        M.ReadField{} -> []
        M.BinaryOp{} -> []
        M.IsVariant{} -> []
        _ -> lenders (M.operandsOfRvalue rv)
    unplaced = Set.fromList [l | (l, d) <- locals, not (Map.member l tracked), holdsRef storage types (M.localType d)]
    refRoots = Set.fromList [l | (l, d) <- locals, not (Map.member l tracked), l `notElem` M.fnMutBorrowed fn, isMutRef (M.localType d)]
    isMutRef t = case t of
        TMutRef _ -> True
        _ -> False
    holders = Set.fromList [l | (l, d) <- locals, holdsMutRef storage types (referent (M.localType d))]
    callChanges = Map.mapMaybe (callChangesOf . M.blockTerminator) blocks
    callChangesOf (M.Call callee args _ _) =
        let updates = case callee of
                M.Const (M.CFn name) | not ("builtin::" `isPrefixOf` name), Just c <- Map.lookup name functions ->
                    concat [writeReach alias l | (pname, arg) <- zip (paramNamesOf c) args, pname `elem` M.specMutParams (M.fnSpec c), Just l <- [operandLocal arg]]
                _ -> []
         in Just (nubOrd (updates ++ heldStale functions alias callee args))
    callChangesOf _ = Nothing

-- What a call makes out of date through the references held in what it is
-- given (a builtin writes through none): every place a reference escaped
-- from, and whatever holds a reference the bridge cannot place
heldStale :: Map.Map Name M.Function -> Aliasing -> M.Operand -> [M.Operand] -> [M.Local]
heldStale functions alias callee args
    | builtin = []
    | any (`Set.member` aliasHolders alias) [l | arg <- args, l <- argLocal arg] = Set.toList (Set.union (aliasEscaped alias) (aliasUnplaced alias))
    | otherwise = []
  where
    builtin = case callee of
        M.Const (M.CFn name) -> "builtin::" `isPrefixOf` name || not (Map.member name functions)
        _ -> False
    argLocal op = case op of
        M.Copy l -> [l]
        M.Move l -> [l]
        M.Const _ -> []

-- (a reference in a permission's slot escapes when it is written there, and a call given the permission may write
-- through it; the permission is not a holder the bridge cannot place, holdsRef: its base, capacity and slot values
-- stay what they are when what a slot's reference is to changes)
holdsMutRef :: Storage -> Map.Map Name M.TypeDecl -> Type -> Bool
holdsMutRef storage = holdsWhere storage True (const False)

-- (a shared reference is a view too: storage it is to can change under it)
holdsRef :: Storage -> Map.Map Name M.TypeDecl -> Type -> Bool
holdsRef storage = holdsWhere storage False (const True)

holdsRefStored :: Storage -> Map.Map Name M.TypeDecl -> Type -> Bool
holdsRefStored storage = holdsWhere storage True (const True)

holdsWhere :: Storage -> Bool -> (Type -> Bool) -> Map.Map Name M.TypeDecl -> Type -> Bool
holdsWhere storage inSlots shared types startTy = go Set.empty [startTy]
  where
    go _ [] = False
    go seen (t : rest) = case t of
        TMutRef _ -> True
        TRef inner -> shared inner || go seen (inner : rest)
        TArrayOf inner _ -> go seen (inner : rest)
        TUninit inner -> go seen (inner : rest)
        TBlock inner -> if inSlots then go seen (inner : rest) else go seen rest
        -- (a list or a Box, by the program's storage, holds its element; when a declaration is present, its fields can
        -- carry loans independently of it)
        TNamed name args | Just element <- listElement storage t <|> boxContent storage t ->
            let key = instanceName name args
             in case Map.lookup key types <|> Map.lookup name types of
                    Just decl -> inDecl seen key decl (element : rest)
                    Nothing -> go seen (element : rest)
        TNamed name args | Map.member (instanceName name args) types -> declHolds seen (instanceName name args) rest
        TNamed name args -> declHolds seen name ([a | ArgType a <- args] ++ rest)
        TVariant name -> declHolds seen (takeWhile (/= ':') name) rest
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

-- The place a reference is to, as a place of the local its chain of borrows
-- starts from: an owner, or a reference the bridge cannot place
resolveRef :: Map.Map M.Local (M.Local, [M.RefStep]) -> M.Local -> (M.Local, [M.RefStep])
resolveRef borrows = go Set.empty
  where
    go seen l = case Map.lookup l borrows of
        Just (parent, steps) | not (Set.member l seen) -> let (top, above) = go (Set.insert l seen) parent in (top, above ++ steps)
        _ -> (l, [])

-- The references whose chain of borrows passes through a local, each with the
-- local its chain starts from and the steps from there
viewsThrough :: Aliasing -> M.Local -> [(M.Local, M.Local, [M.RefStep])]
viewsThrough alias root =
    [ (ref, top, steps)
    | ref <- Map.keys borrows
    , ref /= root
    , root `elem` ancestors Set.empty ref
    , let (top, steps) = resolveRef borrows ref
    ]
  where
    borrows = aliasBorrows alias
    ancestors seen l = case Map.lookup l borrows of
        Just (parent, _) | not (Set.member l seen) -> parent : ancestors (Set.insert l seen) parent
        _ -> []

-- Where a write through a local lands: the local its chain starts from, the
-- steps from there, and whether the bridge knows that place
writeTarget :: Aliasing -> M.Local -> (M.Local, [M.RefStep], Bool)
writeTarget alias root = let (top, steps) = resolveRef (aliasBorrows alias) root in (top, steps, not (Set.member top (aliasRefRoots alias)))

-- What else a new version of a local makes out of date: of a place a
-- reference escaped from, whatever holds a reference it cannot place; through
-- a reference it cannot place, also every place a reference escaped from
staleAfter :: Aliasing -> Bool -> M.Local -> [M.Local]
staleAfter alias placed top = Set.toList (Set.delete top reached)
  where
    reached
        | not placed = Set.union (aliasEscaped alias) (aliasUnplaced alias)
        | Set.member top (aliasEscaped alias) = aliasUnplaced alias
        | otherwise = Set.empty

writeReach :: Aliasing -> M.Local -> [M.Local]
writeReach alias root = let (top, _, placed) = writeTarget alias root in top : staleAfter alias placed top

-- The locals a statement may give a new value (the references bound to
-- places of them aside)
changedBy :: Aliasing -> M.Statement -> [M.Local]
changedBy alias st = case st of
    M.Assign d _ -> d : staleAfter alias True d
    M.Peek d _ -> [d]
    M.AssignRef root _ _ -> writeReach alias root
    _ -> []

-- The locals every path from the entry has assigned when a block starts (the
-- parameters at the entry; a call's destination once its block ends)
definitelyAssigned :: Aliasing -> M.Function -> Map.Map M.BlockId (Set.Set M.Local)
definitelyAssigned alias fn = go (Map.insert entry (Set.fromList (M.fnParams fn)) (Map.map (const everything) (M.fnBlocks fn))) (Map.size (M.fnBlocks fn) + 2)
  where
    entry = M.BlockId 0
    everything = Set.fromList (Map.keys (M.fnLocals fn))
    outOf ins bid blk =
        let start = Map.findWithDefault Set.empty bid ins
            assigned = Set.fromList ([d | M.Assign d _ <- M.blockStatements blk] ++ [fst (resolveRef (aliasBorrows alias) r) | M.AssignRef r _ _ <- M.blockStatements blk] ++ [d | M.Call _ _ d _ <- [M.blockTerminator blk]])
         in Set.union start assigned
    successors blk = case M.blockTerminator blk of
        M.Goto t -> [t]
        M.SwitchBool _ y n -> [y, n]
        M.Call _ _ _ t -> [t]
        _ -> []
    go ins 0 = ins
    go ins k =
        let outs = Map.mapWithKey (outOf ins) (M.fnBlocks fn)
            preds = Map.fromListWith (++) [(t, [src]) | (src, blk) <- Map.toList (M.fnBlocks fn), t <- successors blk]
            ins' = Map.mapWithKey (\bid old -> if bid == entry then old else case Map.lookup bid preds of
                Just ps -> foldr1 Set.intersection [Map.findWithDefault Set.empty p outs | p <- ps]
                Nothing -> old) ins
         in if ins' == ins then ins else go ins' (k - 1)

indirectCallee :: M.Terminator -> Maybe M.Local
indirectCallee (M.Call op _ _ _) = operandLocal op
indirectCallee _ = Nothing

data CallableConversion = ThinConversion Name Type | BoxedConversion Name Bool Type Type
    deriving (Eq, Ord)

conversionName :: CallableConversion -> Name
conversionName (ThinConversion name _) = name
conversionName (BoxedConversion name _ _ _) = name

fnConversions :: M.Function -> Either String [CallableConversion]
fnConversions fn = concat <$> traverse inBlock (Map.elems (M.fnBlocks fn))
  where
    inBlock blk = do
        let valueOperands = case M.blockTerminator blk of
                M.Call _ args _ _ -> args
                M.SwitchBool op _ _ -> [op]
                _ -> []
        rejectConstants valueOperands
        concat <$> traverse conversion (M.blockStatements blk)
    conversion (M.Assign dest (M.Use (M.Const (M.CFn name)))) = case localTypeOf fn dest of
        Just ty | isJust (fnValueType ty) -> Right [ThinConversion name ty]
        _ -> Left ("a function pointer without a function type in " ++ M.fnName fn)
    conversion (M.Assign dest (M.PackClosure (M.Move src) thunk)) = case (localTypeOf fn src, localTypeOf fn dest) of
        (Just capture, Just (TBoxedClosure mutable signature)) | src `notElem` (M.fnBorrowed fn ++ M.fnMutBorrowed fn) -> Right [BoxedConversion thunk mutable capture signature]
        _ -> Left ("an invalid boxed closure allocation in " ++ M.fnName fn)
    conversion (M.Assign _ M.PackClosure{}) = Left ("a boxed closure must move its capture in " ++ M.fnName fn)
    conversion (M.Assign dest (M.Use source)) | Just src <- operandLocal source,
        Just a <- localTypeOf fn src, Just b <- localTypeOf fn dest, a /= b,
        isJust (fnValueType a), isJust (fnValueType b) = Left ("a local function value retyped in " ++ M.fnName fn)
    conversion stmt = do
        rejectConstants $ case stmt of
            M.Assign _ rv -> M.operandsOfRvalue rv
            M.AssignRef _ path rv -> [i | M.RefIndex i <- path] ++ M.operandsOfRvalue rv
            M.Peek _ rv -> M.operandsOfRvalue rv
            _ -> []
        Right []
    rejectConstants ops
        | any containsPointer ops = Left ("a function pointer not materialized with its declared type in " ++ M.fnName fn)
        | otherwise = Right ()
    containsPointer (M.Const c) = pointer c
    containsPointer _ = False
    pointer M.CFn{} = True
    pointer (M.CData _ fields) = any (pointer . snd) fields
    pointer (M.CList xs) = any pointer xs
    pointer (M.CArray xs) = any pointer xs
    pointer _ = False

functionShape :: M.Function -> Maybe ([Type], Type)
functionShape fn = do
    args <- traverse parameter (M.fnParams fn)
    (,) args <$> M.fnReturns fn
  where
    parameter local = do
        ty <- localTypeOf fn local
        pure $ if local `elem` M.fnMutBorrowed fn then TMutRef ty else if local `elem` M.fnBorrowed fn then TRef ty else ty

-- Synthetic proof-only functions isolate the implication from facts at the
-- conversion site, and let the existing call and return checks prove it.
conversionWitness :: Storage -> Map.Map Name M.TypeDecl -> Map.Map Name M.Function -> Int -> CallableConversion -> Maybe M.Function
conversionWitness storage types functions index conversion = do
    let (name, target, receiver) = case conversion of
            ThinConversion n ty -> (n, ty, Nothing)
            BoxedConversion n mutable capture ty -> (n, ty, Just (mutable, capture))
    (args, result, contract, requires, ensures) <- fnValueSignature storage types target
    let self = M.Local (length args + 1)
        params = map M.Local [1 .. length args]
        receiverDecls = [(self, M.LocalDecl ty (Just "$capture")) | Just (_, ty) <- [receiver]]
        receiverParams = map fst receiverDecls
        mutations = [self | Just (True, _) <- [receiver]]
        argNames = fnParamNames contract
        env = Map.fromList [(n, M.Copy p) | (n, p) <- zip argNames params, not (null n)]
        spec = M.emptySpec{M.specEnv = env, M.specRequires = requires, M.specEnsures = ensures, M.specMutParams = ["$capture" | not (null mutations)]}
        dest = M.Local 0
        locs = Map.fromList ((dest, M.LocalDecl result Nothing) : [(p, M.LocalDecl (unref ty) (if null n then Nothing else Just n)) | (p, ty, n) <- zip3 params args argNames] ++ receiverDecls)
        callBlocks callee = Map.fromList [(M.BlockId 0, M.BasicBlock [] (M.Call callee (map M.Copy (receiverParams ++ params)) dest (M.BlockId 1))), (M.BlockId 1, M.BasicBlock [] M.Return)]
        borrowed = [p | (p, TRef _) <- zip params args]
        witness label locals parameters blocks = M.Function
            { M.fnName = "function conversion " ++ label ++ " #" ++ show index, M.fnParams = parameters, M.fnReturns = Just result
            , M.fnLocals = locals, M.fnBlocks = blocks, M.fnSizeParams = [], M.fnTypeParams = [], M.fnBorrowed = receiverParams ++ borrowed
            , M.fnMutBorrowed = mutations, M.fnFrom = [], M.fnSpec = spec }
    callee <- Map.lookup name functions
    guard (not ("extern " `isPrefixOf` name) && not (isStubName name) && not (mayDivergeFn callee))
    guard (null (M.fnSizeParams callee) && null (M.fnTypeParams callee) && null (M.fnFrom callee))
    let calleeSpec = M.fnSpec callee
        receiverNames = [n | Just (True, _) <- [receiver], p : _ <- [M.fnParams callee], Just n <- [Map.lookup p (M.fnLocals callee) >>= M.localName]]
        receiverTypes = [if mutable then TMutRef ty else TRef ty | Just (mutable, ty) <- [receiver]]
    guard (M.specMutParams calleeSpec == receiverNames && null (M.specWrites calleeSpec) && null (M.specFrom calleeSpec))
    guard (functionShape callee == Just (receiverTypes ++ args, result))
    guard (all (not . holdsRefStored storage types . snd) receiver)
    if "builtin::" `isPrefixOf` name
        then do
            guard (receiver == Nothing && M.fnParams callee == params && Map.keys (M.fnLocals callee) == Map.keys locs)
            pure (witness name locs params (M.fnBlocks callee))
        else pure (witness name locs (receiverParams ++ params) (callBlocks (M.Const (M.CFn name))))

-- This summary only restricts termination edges, never the contract of a call.
-- Count every write, even one on a different path or after the call.
localTerminationTargets :: Map.Map Name M.Function -> M.Function -> M.Local -> Maybe (Set.Set Name)
localTerminationTargets functions fn = \local -> do
    targets <- visit Set.empty Set.empty [local]
    guard (not (Set.null targets))
    pure targets
  where
    blocks = Map.elems (M.fnBlocks fn)
    statements = concatMap M.blockStatements blocks
    terms = map M.blockTerminator blocks
    definitions = Map.fromListWith (++) (concatMap assigned statements ++ [(d, [Nothing]) | M.Call _ _ d _ <- terms])
    assigned stmt = case stmt of
        M.Assign d (M.Use op) -> [(d, [Just op])]
        M.Assign d _ -> [(d, [Nothing])]
        M.Peek d _ -> [(d, [Nothing])]
        _ -> []
    escaped = Set.fromList (M.fnParams fn ++ concatMap addresses statements ++ concatMap lentForUpdate terms)
    addresses stmt = case stmt of
        M.Assign _ rv -> borrowRoot rv
        M.Peek _ rv -> borrowRoot rv
        M.AssignRef root _ rv -> root : borrowRoot rv
        _ -> []
    borrowRoot (M.Borrow root _ _) = [root]
    borrowRoot _ = []
    lentForUpdate (M.Call (M.Const (M.CFn name)) args _ _)
        | Just callee <- Map.lookup name functions = mapMaybe operandLocal [op | (p, op) <- zip (M.fnParams callee) args, p `elem` M.fnMutBorrowed callee]
    lentForUpdate (M.Call _ args _ _) = mapMaybe operandLocal args
    lentForUpdate _ = []
    visit _ targets [] = Just targets
    visit seen targets (l : todo)
        | Set.member l seen = visit seen targets todo
        | Set.member l escaped = Nothing
        | otherwise = do
            writes <- Map.lookup l definitions >>= sequence
            sources <- traverse source writes
            let names = [n | Left n <- sources]
                locals = [p | Right p <- sources]
            visit (Set.insert l seen) (Set.union (Set.fromList names) targets) (locals ++ todo)
    source (M.Const (M.CFn name)) = Just (Left name)
    source op = Right <$> operandLocal op

-- Contracts say nothing about the call chain. Reject cycles that could go
-- through a pointer; direct cycles still use their ordinary shrinks checks.
indirectCycle :: Map.Map Name M.Function -> M.Function -> [CallableConversion] -> Maybe Name
indirectCycle fs main conversions = find inIndirectCycle (Map.keys allFns)
  where
    allFns = Map.insert (M.fnName main) main fs
    addressTaken = Map.fromListWith Set.union
        [(shape, Set.singleton name) | ThinConversion name _ <- conversions, Just shape <- [Map.lookup name fs >>= functionShape]]
    boxedTaken = Map.fromListWith Set.union
        [((mutable, signature), Set.singleton name) | BoxedConversion name mutable _ signature <- conversions]
    indirectEdges fn = Set.unions
        [ targets local ty
        | blk <- Map.elems (M.fnBlocks fn), Just local <- [indirectCallee (M.blockTerminator blk)]
        , Just ty <- [localTypeOf fn local] ]
      where
        targets local ty = case boxedLoan ty of
            Just (mutable, signature) -> Map.findWithDefault Set.empty (mutable, signature) boxedTaken
            _ | Just (args, ret, _) <- fnValueType ty -> fromMaybe (Map.findWithDefault Set.empty (args, ret) addressTaken) (localTerminationTargets allFns fn local)
            _ -> Set.empty
    indirect = Map.map indirectEdges allFns
    edges name fn = callNamesOf fn ++ Set.toList (Map.findWithDefault Set.empty name indirect)
    components = stronglyConnComp [(name, name, edges name fn) | (name, fn) <- Map.toList allFns]
    cyclic = Set.fromList
        [ n | CyclicSCC names <- components, let inComponent = Set.fromList names, n <- names
        , not (Set.null (Map.findWithDefault Set.empty n indirect `Set.intersection` inComponent)) ]
    inIndirectCycle = (`Set.member` cyclic)

-- The callees of a function, by name.
callNamesOf :: M.Function -> [Name]
callNamesOf f = [n | blk <- Map.elems (M.fnBlocks f), M.Call (M.Const (M.CFn n)) _ _ _ <- [M.blockTerminator blk]]

-- Whether starting from `from` a call chain reaches `target`, in the call
-- graph over the program's functions plus the caller itself.
reachesName :: Map.Map Name M.Function -> M.Function -> Name -> Name -> Bool
reachesName functions caller from target = go Set.empty [from]
  where
    allFns = Map.insert (M.fnName caller) caller functions
    go _ [] = False
    go seen (x : xs)
        | x == target = True
        | Set.member x seen = go seen xs
        | otherwise = go (Set.insert x seen) (maybe [] callNamesOf (Map.lookup x allFns) ++ xs)

-- Direct-call strongly connected components over progFunctions: a call from a
-- declared function to another declared function can reach the caller iff both
-- belong to the same SCC.
directRecursion :: Map.Map Name M.Function -> Map.Map Name Int
directRecursion functions =
    Map.fromList
        [ (name, componentId)
        | (componentId, scc) <- zip [0 :: Int ..] (stronglyConnComp nodes)
        , name <- case scc of
            AcyclicSCC n -> [n]
            CyclicSCC ns -> ns
        ]
  where
    nodes = [(name, name, [callee | callee <- callNamesOf fn, Map.member callee functions]) | (name, fn) <- Map.toList functions]

block :: Aliasing -> Map.Map M.Local (Set.Set M.Local) -> Map.Map M.BlockId [Set.Set M.Local] -> Map.Map M.BlockId (Set.Set M.Local) -> Map.Map M.BlockId (Set.Set M.Local) -> [(Name, M.Local)] -> (Name -> Bool) -> Map.Map Name M.TypeDecl -> Map.Map Name [ValidationStatement] -> Map.Map Name M.Function -> Rules -> Maybe (Bool, MirValue) -> Bool -> M.Function -> Map.Map M.BlockId Int -> Map.Map M.BlockId (Set.Set M.BlockId) -> (M.BlockId, M.BasicBlock) -> Build -> Maybe (MirValue, Build)
block alias parentsOfLocals liveAfterStatements liveAtEnd defAssigned reassigned recurses types invariants functions rules termInfo allowCalls fn predecessors regions (blockId@(M.BlockId n), M.BasicBlock stmts end) b0' = do
    -- (the locals every path to a statement has assigned: a reference to an
    -- element is refreshed after a write of its root only where it exists)
    let b0 = b0'{buildDefined = Just (Map.findWithDefault Set.empty blockId defAssigned)}
        -- (whatever form an assignment has, the references into the local
        -- assigned are bound again; a call's destination likewise, at the call)
        addTracked (steps0, state0, c0, pe0) (index, s) = do
            -- (the locals a later statement, contract or invariant may still observe: what is not observed again
            -- gets no facts back when it is made arbitrary, and no holder check when what it holds changes)
            let liveNow = case drop index (Map.findWithDefault [] blockId liveAfterStatements) of
                    after : _ -> after
                    [] -> Map.findWithDefault Set.empty blockId liveAtEnd
            (st0, bb0, c, pe) <- add (steps0, state0{buildLive = Just liveNow}, c0, pe0) s
            let assignedLocal = case s of
                    M.Assign d _ -> Just d
                    M.Peek d _ -> Just d
                    _ -> Nothing
            (st, bb) <- case assignedLocal of
                Just d -> do
                    (after, bb1) <- afterChange (buildDefined bb0) True d bb0
                    pure (after : st0, bb1)
                Nothing -> pure (st0, bb0)
            let assigned = case s of
                    M.Assign d _ -> Set.singleton d
                    M.Peek d _ -> Set.singleton d
                    M.AssignRef r _ _ -> Set.singleton (fst (resolveRef (aliasBorrows alias) r))
                    _ -> Set.empty
            pure (st, bb{buildDefined = fmap (Set.union assigned) (buildDefined bb)}, c, pe)
    (chunks, b1d, conditions, _) <- foldM addTracked ([], b0, Map.empty, Map.empty) (zip [0 ..] stmts)
    let steps = concat (reverse chunks)
        endDefined = buildDefined b1d
    let b1 = b1d{buildDefined = Nothing, buildLive = Just (Map.findWithDefault Set.empty blockId liveAtEnd)}
    (extra, ending, b2) <- case (Map.lookup blockId (M.specLoops (M.fnSpec fn)), end) of
        (Just spec, M.SwitchBool (M.Copy local) yes no) -> do
            resolution <- case Map.lookup local conditions of
                Just (r0, a0, c0) -> Just (r0, a0, c0, Nothing, b1)
                Nothing -> case variantTestIn stmts local of
                    Just (source, variantName) -> do
                        (object, b2) <- operand source b1
                        let (familyId, b3) = namedFunction ("enum:" ++ takeWhile (/= ':') variantName) b2
                            (constructorId, b4) = namedFunction ("variant:" ++ variantName) b3
                        (trueRef, b5) <- operand (M.Const (M.CBool True)) b4
                        Just (Eq, localRef (localNumber local), trueRef, Just (object, familyId, constructorId), b5)
                    Nothing -> do
                        (trueRef, b2) <- operand (M.Const (M.CBool True)) b1
                        Just (Eq, localRef (localNumber local), trueRef, Nothing, b2)
            (extra, loopEnd, b') <- encodeLoop spec yes no local resolution
            pure (extra, loopEnd, b')
        (Just spec, M.SwitchBool (M.Const (M.CBool value)) yes no) -> do
            (boolRef, b2) <- operand (M.Const (M.CBool value)) b1
            (trueRef, b3) <- operand (M.Const (M.CBool True)) b2
            (extra, loopEnd, b') <- encodeLoop spec yes no (M.Local 0) (Eq, boolRef, trueRef, Nothing, b3)
            pure (extra, loopEnd, b')
        (Just spec, M.Call calleeOp args dest target) | allowCalls -> do
            next <- Map.lookup target (M.fnBlocks fn)
            (yes, no, compare) <- case (M.blockStatements next, M.blockTerminator next) of
                ([M.Assign condDest (M.BinaryOp (M.Compare r) a c)], M.SwitchBool (M.Copy condLocal) yes no)
                    | condDest == condLocal -> Just (yes, no, (r, a, c))
                -- (a condition the call returns itself: while f(...) enters the body when it is true, while !f(...)
                -- when it is false)
                ([], M.SwitchBool (M.Copy condLocal) yes no)
                    | condLocal == dest && yes == M.loopBody spec -> Just (yes, no, (Eq, M.Copy dest, M.Const (M.CBool True)))
                    | condLocal == dest && no == M.loopBody spec -> Just (no, yes, (Eq, M.Copy dest, M.Const (M.CBool False)))
                _ -> Nothing
            (callSteps, posts, heldPosts, b2) <- callProof calleeOp args dest b1
            if null posts && null heldPosts && null (callStale calleeOp args) then Just () else Nothing
            (left, b3) <- operand (let (_, a, _) = compare in a) b2
            (right, b4) <- operand (let (_, _, c) = compare in c) b3
            let (r, _, _) = compare
            (typeFacts, b4') <- typeSteps rules types invariants fn dest b4
            (destSteps, after) <- afterChange endDefined True dest b4'
            (loopExtra, loopEnd, b5) <- encodeLoop spec yes no (M.Local 0) (r, left, right, Nothing, after)
            Just (callSteps ++ typeFacts ++ destSteps ++ loopExtra, loopEnd, b5)
        (Just _, _) -> Nothing
        (Nothing, M.Return) -> do
            -- (a parameter the body reassigns is, in the output contract, the
            -- value the caller gave: the caller reads the contract so; a
            -- parameter lent for updating is its new version, and $old the
            -- one it was given)
            let entryValues = foldl (\e (name, local) -> Map.insert name (M.Copy (M.Local (-(2000000 + fromInteger (localNum local))))) e) (M.specEnv (M.fnSpec fn)) reassigned
                env = Map.insert "return" (M.Copy (M.Local 0)) (foldl (\e (name, local) -> Map.insert ("$old " ++ name) (M.Copy (M.Local (-(1000000 + fromInteger (localNum local))))) e) entryValues [(name, p) | p <- M.fnParams fn, Just d <- [Map.lookup p (M.fnLocals fn)], Just name <- [M.localName d], name `elem` M.specMutParams (M.fnSpec fn)])
            (postconditions, b') <- contractSteps rules False (Map.union env (buildExports b1)) (M.specEnsures (M.fnSpec fn)) b1
            -- (the program itself may end without a value: it then prints none)
            let resultCheck = case M.fnReturns fn of
                    Just _ | not (isProgramMain fn) -> [step "RequireDefined" [("value", localRef 0)]]
                    _ -> []
            Just (resultCheck ++ postconditions, record "ExecutionEnd::Done" [], b')
        (Nothing, M.Goto target) -> Just ([], jump target, b1)
        (Nothing, M.SwitchBool (M.Const (M.CBool choice)) yes no) -> Just ([], jump (if choice then yes else no), b1)
        (Nothing, M.SwitchBool (M.Copy local) yes no) | Just (source, variantName) <- variantTestIn stmts local -> do
            (object, b') <- operand source b1
            let family = takeWhile (/= ':') variantName
                (familyId, b2) = namedFunction ("enum:" ++ family) b'
                (constructorId, b3) = namedFunction ("variant:" ++ variantName) b2
                assume matches = step "AssumeVariant" [("object", object), ("family", MInt familyId), ("constructor", MInt constructorId), ("matches", MBool matches)]
                M.BlockId yesId = yes
                M.BlockId noId = no
                -- A value found to be a variant is that variant built from
                -- its own fields; one that the tests on this path have found
                -- to be none of the others is the variant that is left.
                variants = case Map.lookup family types of
                    Just (M.EnumDecl vs) -> [(if "::" `isInfixOf` vname then vname else family ++ "::" ++ vname, map fst fs) | (vname, fs) <- vs]
                    _ -> []
                excluded = variantName : (case variantTestAt stmts local of
                    Just (_, _, False) -> testedBefore source blockId
                    _ -> [])
                remaining = [v | v@(vname, _) <- variants, vname `notElem` excluded]
                (yesBuilt, b4) = constructedSteps object variantName (maybe [] id (lookup variantName variants)) b3
                (noExtra, b5) = case remaining of
                    [(lastName, lastFields)] ->
                        let (lastId, bx) = namedFunction ("variant:" ++ lastName) b4
                            (built, by) = constructedSteps object lastName lastFields bx
                         in (step "AssumeVariant" [("object", object), ("family", MInt familyId), ("constructor", MInt lastId), ("matches", MBool True)] : built, by)
                    _ -> ([], b4)
                ending = record "ExecutionEnd::Branch"
                    [("yes", MInt (toInteger yesId)), ("no", MInt (toInteger noId)), ("yesSteps", MList (assume True : yesBuilt)), ("noSteps", MList (assume False : noExtra))]
            Just ([step "RequireDefined" [("value", localRef (localNumber local))]], ending, b5)
        (Nothing, M.SwitchBool (M.Copy local) yes no) -> do
            let ref = localRef (localNumber local)
                required = step "RequireDefined" [("value", ref)]
            (trueRef, b2) <- operand (M.Const (M.CBool True)) b1
            (falseRef, b3) <- operand (M.Const (M.CBool False)) b2
            let M.BlockId yesId = yes
                M.BlockId noId = no
                ending = record "ExecutionEnd::BooleanBranch"
                    [("yes", MInt (toInteger yesId)), ("no", MInt (toInteger noId)), ("value", ref), ("trueValue", trueRef), ("falseValue", falseRef)]
            Just ([required], ending, b3)
        (Nothing, M.Call calleeOp args dest target) | allowCalls -> do
            (callSteps, posts, heldPosts, b') <- callProof calleeOp args dest b1
            let direct = case calleeOp of
                    M.Const (M.CFn name) -> Map.lookup name functions
                    _ -> Nothing
            guard (modelled alias)
            (mutSteps, b'') <- case direct of
                Just callee -> foldM (versionArg endDefined callee posts) ([], b') (zip (M.fnParams callee) args)
                _ -> pure ([], b')
            (heldWrites, written, bw) <- case direct of
                Just callee -> foldM (heldArg endDefined callee args) ([], [], b'') heldPosts
                _ -> pure ([], [], b'')
            -- (what the call may change through references held in what it is given becomes arbitrary, and a local
            -- given its type's facts back has to be one the change cannot break)
            let stale = filter (/= dest) (callStale calleeOp args)
            guard (all (\l -> l `elem` written || checkedWhenStale endDefined (Set.toList (aliasEscaped alias) ++ written) l) stale)
            (heldSteps, bh) <- havocAll endDefined (filter (`notElem` written) stale) bw
            (typeFacts, b''') <- typeSteps rules types invariants fn dest bh
            (destSteps, bd) <- afterChange endDefined True dest b'''
            -- (a result the may-places put at one known place of what it is from reads that place after the call)
            (fromSteps, bf) <- resultPlace endDefined dest bd
            Just (callSteps ++ mutSteps ++ heldWrites ++ heldSteps ++ typeFacts ++ destSteps ++ fromSteps, jump target, bf)
        _ -> Nothing
    let (literalSteps, b3) = literalFacts (steps ++ extra ++ [ending]) b2
    pure (record "ExecutionBlock" [("id", MInt (toInteger n)), ("steps", MList (literalSteps ++ steps ++ extra)), ("end", ending)], b3)
  where
    -- (an operation that writes or gives through a reference observes, whatever is live after it, that reference,
    -- every place it may be to, the holders of a reference into those, and the values whose invariants speak of any
    -- of them: its own invariant checks cannot be skipped because none of these is used again)
    requiring local b =
        let owners = case aliasCandidates alias of
                Just (targets, _) -> map fst (Map.findWithDefault [] local targets)
                Nothing -> []
            holders = [holder | ((holder, _), _) <- describedHolders Nothing (local : owners)]
            parentsOf l = Set.toList (Map.findWithDefault Set.empty l parentsOfLocals)
            required = Set.fromList (local : owners ++ holders ++ concatMap parentsOf (local : owners ++ holders))
         in b{buildLive = fmap (Set.union required) (buildLive b)}
    -- (a local observed again: one live here, or what a live reference or holder may be to)
    observed b l = case buildLive b of
        Nothing -> True
        Just live -> Set.member l (closeLive live)
    closeLive live = case aliasCandidates alias of
        Just (targets, members) ->
            let next = live `Set.union` Set.fromList ([owner | (ref, points) <- Map.toList targets, Set.member ref live, (owner, _) <- points] ++ [owner | ((holder, _), points) <- members, Set.member holder live, (owner, _) <- points] ++ [top | ref <- Set.toList live, let (top, _) = resolveRef (aliasBorrows alias) ref])
             in if next == live then live else closeLive next
        Nothing -> live `Set.union` Set.fromList [top | ref <- Set.toList live, let (top, _) = resolveRef (aliasBorrows alias) ref]
    callProof calleeOp args dest b = case calleeOp of
        M.Const (M.CFn name) -> case Map.lookup name functions of
            Just callee | not ("builtin::" `isPrefixOf` name) -> directCall types invariants rules fn callee args dest termInfo (recurses name) b
            _ -> do
                (cs, next) <- builtinCall (stripBuiltin name) args dest b
                pure (cs, [], [], next)
        M.Copy local -> do
            (cs, next) <- indirectCall types rules fn local args dest b
            pure (cs, [], [], next)
        _ -> Nothing
    -- The variants that the tests before this block, on the path that reaches
    -- it by their false edges, found the same value not to be, when that path
    -- is the only way into each block on it
    testedBefore _ here
        | Map.findWithDefault 0 here predecessors /= 1 = []
    testedBefore source here = case [ (b, (v, before))
                                    | (b, M.BasicBlock tested (M.SwitchBool (M.Copy l) _ n)) <- Map.toList (M.fnBlocks fn)
                                    , n == here
                                    , Just (src, v, before) <- [variantTestAt tested l]
                                    , src == source ] of
        [(b, (v, False))] -> v : testedBefore source b
        [(_, (v, True))] -> [v]
        _ -> case [b | (b, M.BasicBlock [] (M.Goto t)) <- Map.toList (M.fnBlocks fn), t == here] of
            -- (a block that only jumps on is passed through, as an `else` lowers to one)
            [b] | b /= here -> testedBefore source b
            _ -> []
    -- The value as its variant's constructor applied to its own fields
    constructedSteps object ctor fields bIn =
        let (constructor, b1) = namedFunction ("ctor:" ++ ctor) bIn
            readOne (acc, refs, bb) (index, field) =
                let (fieldId, bb1) = namedFunction ("field:" ++ field) bb
                    (i, bb2) = fresh bb1
                    l = negate i - 1
                    ref = record "ValueRef::Local" [("local", MInt l)]
                    bb3 = bb2{ctorFields = nub ((constructor, fieldId, index) : ctorFields bb2)}
                 in (acc ++ [step "ApplyFresh" [("local", MInt l), ("function", MInt fieldId), ("arguments", MList [object])]], refs ++ [ref], bb3)
            (reads, refs, b2) = foldl readOne ([], [], b1) (zip [0 ..] fields)
            (i, b3) = fresh b2
            l = negate i - 1
            built = record "ValueRef::Local" [("local", MInt l)]
         in (reads ++ [step "ApplyFresh" [("local", MInt l), ("function", MInt constructor), ("arguments", MList refs)], step "Assume" [("relation", MInt 0), ("left", object), ("right", built)]], b3)
    -- A loop is checked by its invariant: its region is walked once, and every
    -- edge back to the header has to re-establish the invariant and shrink the
    -- variant. A block that leaves the loop (a return, or an exit from inside
    -- the body) is not in the region and is walked as an exit, as the reference
    -- validator does.
    encodeLoop spec yes no dummyLocal (r, a, c, variantTestInfo, withCondition) = do
        let orChainOf seen b
                | Set.member b seen = Nothing
                | otherwise = case Map.lookup b (M.fnBlocks fn) of
                    Just (M.BasicBlock [M.Assign cond (M.BinaryOp (M.Compare r2) a2 c2)] (M.SwitchBool (M.Copy cond') y2 n2))
                        | cond == cond' && y2 == yes -> do
                            (exitB, rest) <- orChainOf (Set.insert b seen) n2
                            Just (exitB, (r2, a2, c2) : rest)
                    _ -> Just (b, [])
        (exitBlock, orTestsRaw) <- orChainOf Set.empty no
        if (testChainToBody spec no yes || not (null orTestsRaw)) && yes /= blockId && no /= blockId && no /= yes then Just () else Nothing
        let region = Map.findWithDefault (Set.singleton blockId) blockId regions
            assigned = nubOrd
                [ v
                | member <- Set.toList region
                , Just (M.BasicBlock blockStmts term) <- [Map.lookup member (M.fnBlocks fn)]
                , v <- concatMap (changedBy alias) [st | st <- blockStmts, isAssignment st] ++ (case term of M.Call _ _ d _ -> d : staleAfter alias True d; _ -> []) ++ Map.findWithDefault [] member (aliasCallChanges alias)
                ]
            isAssignment st = case st of
                M.Assign{} -> True
                M.Peek{} -> True
                M.AssignRef{} -> True
                _ -> False
            -- (a reference bound before the loop is to the same place in every iteration)
            loopDefined = Map.findWithDefault Set.empty blockId (definitelyAssigned alias fn)
            rebound = Map.elems (Map.fromList [(ref, view) | view@(ref, _, _) <- concatMap (viewsThrough alias) assigned, Set.member ref loopDefined])
            -- (a holder only made out of date keeps its shape from before the loop)
            direct = Set.fromList
                [ v
                | member <- Set.toList region
                , Just (M.BasicBlock blockStmts term) <- [Map.lookup member (M.fnBlocks fn)]
                , v <- [d | M.Assign d _ <- blockStmts] ++ [fst (resolveRef (aliasBorrows alias) r) | M.AssignRef r _ _ <- blockStmts] ++ (case term of M.Call calleeOp args d _ -> d : [fst (resolveRef (aliasBorrows alias) l) | (arg, isHeld) <- zip args (heldArgs calleeOp), not isHeld, Just l <- [operandLocal arg]]; _ -> [])
                ]
            -- (a value given for a held parameter changes only at its held field, which the call writes (heldArg))
            heldArgs calleeOp = case calleeOp of
                M.Const (M.CFn name) | Just callee <- Map.lookup name functions, Just held <- heldParams (buildStorage b0') types functions callee -> [p' `elem` map fst held | p' <- M.fnParams callee] ++ repeat False
                _ -> repeat False
            heldOnly = [l | l <- assigned, keepsShape l, not (Set.member l direct), Set.member l loopDefined]
            havocked = filter (`notElem` heldOnly) assigned
        (genVariant, withCondition') <- case M.loopTermination spec of
            Just (Counting expr) -> case expr of
                Var _ -> Just (Nothing, withCondition)
                F (Val (VFunct _ _ _ (BuiltinFunct Minus) _)) [upperExpr, Var _]
                    | all (upperStable (M.loopEnv spec) assigned) (expressionVars upperExpr) -> Just (Nothing, withCondition)
                _ -> do
                    (vSteps, vRef, b') <- exprOperand (M.loopEnv spec) expr withCondition
                    Just (Just (vSteps, vRef), b')
            _ -> Just (Nothing, withCondition)
        (mode, variant, variantLocal, upper) <- case M.loopTermination spec of
            Just (Counting (Var name)) -> case Map.lookup name (M.loopEnv spec) of
                Just op@(M.Copy v) -> Just (0, op, v, Val (VInt 0))
                _ -> Nothing
            Just (Counting (F (Val (VFunct _ _ _ (BuiltinFunct Minus) _)) [upperExpr, Var name])) -> do
                counter <- Map.lookup name (M.loopEnv spec)
                case counter of M.Copy v -> Just (1, counter, v, upperExpr); _ -> Nothing
            Just (Counting _) -> Just (0, M.Const (M.CInt 0), dummyLocal, Val (VInt 0))
            Just (Parts (Var name)) -> case Map.lookup name (M.loopEnv spec) of
                Just op@(M.Copy v) -> Just (3, op, v, Val (VInt 0))
                _ -> Nothing
            Just MayDiverge -> Just (2, M.Const (M.CInt 0), dummyLocal, Val (VInt 0))
            _ -> Nothing
        decl <- Map.lookup variantLocal (M.fnLocals fn)
        if mode >= 2 || M.localType decl == TInt || genVariant /= Nothing then Just () else Nothing
        if genVariant /= Nothing || all (upperStable (M.loopEnv spec) assigned) (expressionVars upper) then Just () else Nothing
        (variantRef, variantSteps, b1) <- case genVariant of
            Just (vSteps, vRef) -> Just (vRef, vSteps, withCondition')
            Nothing -> do
                (vRef, b') <- operand variant withCondition'
                Just (vRef, [], b')
        (upperSteps, upperRef, b2) <- exprOperand (M.loopEnv spec) upper b1
        (zeroRef, b3) <- operand (M.Const (M.CInt 0)) b2
        (heldSteps, withHeld) <- foldM (havocOne (Just loopDefined)) ([], b3) heldOnly
        (reboundSteps0, withViews) <- foldM bindView ([], withHeld) rebound
        let reboundSteps = heldSteps ++ reboundSteps0
        (typeChunks, withTypes) <- foldM (loopType fn) ([], withViews) assigned
        (checkChunks, assumptionChunks, b4) <- foldM (invariant (Map.union (M.loopEnv spec) (buildExports withTypes))) ([variantSteps], typeChunks, withTypes) (expandDefinitions (M.loopInvariant spec))
        let checks = concat (reverse checkChunks)
            assumptions = reboundSteps ++ concat (reverse assumptionChunks)
        (orTestValues, b5) <- foldM (\(acc, bb) (r2, a2, c2) -> do
            (lref, bb1) <- operand a2 bb
            (rref, bb2) <- operand c2 bb1
            let (k2, l2, r2') = normal r2 lref rref
            Just (acc ++ [record "LoopTest" [("relation", MInt k2), ("left", l2), ("right", r2')]], bb2)) ([], b4) orTestsRaw
        let (kind, left, right) = normal r a c
            M.BlockId exitId = exitBlock
            M.BlockId bodyId = yes
        let divergeGuard = if M.loopTermination spec == Just MayDiverge && not (mayDivergeFn fn) then [check 2 zeroRef zeroRef] else []
        pure (variantSteps ++ upperSteps ++ divergeGuard, record "ExecutionEnd::Loop" [("exit", MInt (toInteger exitId)), ("body", MInt (toInteger bodyId)),
             ("region", MList [MInt (toInteger number) | M.BlockId number <- Set.toList region]),
             ("checks", MList checks), ("assumptions", MList assumptions), ("havoc", MList (map (MInt . localNumber) havocked)),
             ("relation", MInt kind), ("left", left), ("right", right), ("variant", variantRef), ("variantMode", MInt (if genVariant /= Nothing then 0 else mode)),
             ("variantOther", upperRef), ("zero", zeroRef),
             ("variantObject", maybe (localRef (localNumber dummyLocal)) (\(object, _, _) -> object) variantTestInfo),
             ("variantFamily", MInt (maybe (-1) (\(_, familyId, _) -> familyId) variantTestInfo)),
             ("variantConstructor", MInt (maybe (-1) (\(_, _, constructorId) -> constructorId) variantTestInfo)),
             ("orTests", MList orTestValues)], b5)
    expressionVars expr = case expr of
        Var name -> [name]
        F (Var _) args -> concatMap expressionVars args
        F f args -> expressionVars f ++ concatMap expressionVars args
        _ -> []
    -- A condition of several tests (a && b, or a && (b || c)) reaches the
    -- body through test blocks: every path from them ends at the body or at
    -- the exit, and the region walks them as branches like any other.
    testChainToBody spec exit start = go Set.empty start
      where
        go seen b
            | b == M.loopBody spec = True
            | b == exit = True
            | Set.member b seen = False
            | otherwise = case Map.lookup b (M.fnBlocks fn) of
                Just (M.BasicBlock _ (M.SwitchBool _ next no')) -> go (Set.insert b seen) next && go (Set.insert b seen) no'
                Just (M.BasicBlock _ (M.Call _ _ _ target)) -> go (Set.insert b seen) target
                _ -> False
    upperStable env assigned name = case Map.lookup name env of
        Just (M.Copy v) -> v `notElem` assigned
        Just (M.Const _) -> True
        _ -> False
    expressionOperand env expr = case expr of
        Var name -> Map.lookup name env
        Val (VInt value) -> Just (M.Const (M.CInt value))
        _ -> Nothing
    -- (a forall's fact is made first, so the lambda it may make is known to
    -- the check of the same clause, which instantiates it)
    invariant env (checks, assumptions, b) (ProofAssert p) = case forallFactSteps env p b of
        Just (fsteps, bF0) -> do
            let (kept, bF) = registerForall env p bF0
            (prefix, checkStep0, b') <- proofCheck env p bF
            let checkStep = notedProof p checkStep0
            pure ((prefix ++ [checkStep]) : checks, (fsteps ++ kept) : assumptions, b')
        Nothing -> do
          let (kept, bK) = case p of
                Forall _ _ _ -> registerForall env p b
                _ -> ([], b)
          (prefix, checkStep0, b') <- proofCheck env p bK
          let checkStep = notedProof p checkStep0
          case () of
            _ -> case p of
            -- A forall in any other shape is checked, and assumed only at the
            -- indexes proofs read (registerForall): assuming one index of it
            -- as a whole could contradict the context when its guards cannot hold.
                Forall _ _ _ -> pure ((prefix ++ [checkStep]) : checks, kept : assumptions, b')
                _ -> do
                    assumption <- asAssumption checkStep
                    pure ((prefix ++ [checkStep]) : checks, (prefix ++ [assumption]) : assumptions, b')
    invariant _ _ _ = Nothing
    loopType current (chunks, b) local = do
        (more, b') <- typeSteps rules types invariants current local b
        pure (more : chunks, b')
    asAssumption (MData "ExecutionStep::Check" fields) = Just (MData "ExecutionStep::Assume" fields)
    asAssumption _ = Nothing
    add (chunks, b, conditions, penv) s = case s of
        M.Ghost env0 (M.GhostValidation (AssignProofVar var expr)) -> do
            let (moreChunks, b1) = defineLocal True env0 ([], b) (var, exprToProof expr)
                more = concat moreChunks
                indexEnv = Map.union env0 (buildExports b)
                (instances, b') = foldl (\(acc, bb) k -> let (more', bb') = indexInstances k bb in (acc ++ more', bb')) ([], b1) (nub (proofIndexes indexEnv (exprToProof expr)))
            if Map.member var (buildExports b') then Just () else Nothing
            pure ((more ++ instances) : chunks, b', conditions, penv)
        -- (a proof may name what a called function's contract defines; the
        -- program's own names come first)
        M.Ghost env0 (M.GhostValidation (ProofAssert proof)) -> do
            let env = Map.union env0 (buildExports b)
                (instances, bI) = foldl (\(acc, bb) k -> let (more, bb') = indexInstances k bb in (acc ++ more, bb')) ([], b) (nub (proofIndexes env proof))
            (prefix, checked0, b') <- proofCheck env (substituteProof penv proof) bI
            let checked = notedProof proof checked0
            pure ((instances ++ prefix ++ [checked]) : chunks, b', conditions, penv)
        M.Ghost env0 (M.GhostValidation (Rewrite rule)) -> do
            let env = Map.union env0 (buildExports b)
            (more, b') <- rewriteSteps rules env (substituteRule penv rule) b
            pure (more : chunks, b', conditions, penv)
        M.Ghost env0 (M.GhostValidation (Assume proof)) -> do
            let env = Map.union env0 (buildExports b)
            (more, b') <- contractSteps rules True env [ProofAssert (substituteProof penv proof)] b
            pure (more : chunks, b', conditions, penv)
        M.Assign dest (M.BinaryOp (M.Compare r) a c) -> do
            (left, b1) <- operand a b
            (right, b2) <- operand c b1
            let (x, b3) = fresh b2
                (y, b4) = fresh b3
                leftLocal = negate x - 1
                rightLocal = negate y - 1
                save i v = step "Assign" [("local", MInt i), ("value", v)]
            (more, b5) <- statement rules s b4
            (typeFacts, b6) <- typeSteps rules types invariants fn dest b5
            pure (([save leftLocal left, save rightLocal right] ++ more ++ typeFacts) : chunks, b6,
                  Map.insert dest (r, localRef leftLocal, localRef rightLocal) conditions, penv)
        M.Assign dest (M.Borrow root place _) -> do
            (rootRef, b1) <- operand (M.Copy root) b
            (pSteps, placeRef, b2) <- placeRefOf True rootRef place b1
            (typeFacts, b3) <- typeSteps rules types invariants fn dest b2
            pure ((pSteps ++ [step "Assign" [("local", MInt (localNumber dest)), ("value", placeRef)]] ++ typeFacts) : chunks, b3, Map.delete dest conditions, penv)
        -- (the root is bound again with the other references into the place written)
        M.AssignRef root place (M.Use value) -> do
            guard (modelled alias)
            (valueRef, b1) <- operand value b
            let (i, b2) = fresh b1
                tempLocal = negate i - 1
                tempRef = localRef tempLocal
                save = step "Assign" [("local", MInt tempLocal), ("value", valueRef)]
            (rootRef, _) <- operand (M.Copy root) b2
            (checkSteps0, _, b2c) <- placeRefOf True rootRef place b2
            (writeSteps, b7) <- writeVia (buildDefined b) root place tempRef (requiring root b2c)
            pure (([save] ++ checkSteps0 ++ writeSteps) : chunks, b7, conditions, penv)
        M.AssignRef _ _ _ -> Nothing
        M.Assign dest (M.MakeData name fields) -> do
            let base = baseNameOf name
                clauses = Map.findWithDefault [] base invariants
            (checks, b1) <- contractSteps rules False (Map.fromList fields) clauses b
            (more, b2) <- statement rules s b1
            (typeFacts, b3) <- typeSteps rules types invariants fn dest b2
            pure ((checks ++ more ++ typeFacts) : chunks, b3, Map.delete dest conditions, penv)
        -- Array::fromList(l) is l read as an array: the type's size is
        -- checked against the list's before it is assumed of the array.
        M.Assign dest (M.ListOp M.FromList [_]) -> do
            decl <- Map.lookup dest (M.fnLocals fn)
            (more, b1) <- statement rules s b
            let destRef = localRef (localNumber dest)
                (si, b2) = fresh b1
                sizeLocal = negate si - 1
                sizeOf' = step "ApplyFresh" [("local", MInt sizeLocal), ("function", MInt (-13)), ("arguments", MList [destRef])]
            (sizeCheck, b3) <- case M.localType decl of
                TArrayOf _ (SizeConst n) -> do
                    (expected, bx) <- operand (M.Const (M.CInt n)) b2
                    Just ([sizeOf', check 0 (localRef sizeLocal) expected], bx)
                TArrayOf _ (SizeParam name) -> case [p | p <- drop (length (M.fnParams fn) - length (M.fnSizeParams fn)) (M.fnParams fn), Just d <- [Map.lookup p (M.fnLocals fn)], M.localName d == Just name] of
                    p : _ -> do
                        (expected, bx) <- operand (M.Copy p) b2
                        Just ([sizeOf', check 0 (localRef sizeLocal) expected], bx)
                    [] -> Nothing
                -- (an array whose size is not in its type: nothing to check)
                _ -> Just ([], b2)
            (typeFacts, b4) <- typeSteps rules types invariants fn dest b3
            pure ((more ++ sizeCheck ++ typeFacts) : chunks, b4, Map.delete dest conditions, penv)
        M.Assign dest (M.ListOp M.NewArray [lengthValue, _]) -> do
            decl <- Map.lookup dest (M.fnLocals fn)
            case M.localType decl of
                TArrayOf _ (SizeParam name) ->
                    case [p | p <- drop (length (M.fnParams fn) - length (M.fnSizeParams fn)) (M.fnParams fn), Just d <- [Map.lookup p (M.fnLocals fn)], M.localName d == Just name] of
                        p : _ | lengthValue == M.Copy p -> Just ()
                        _ -> Nothing
                _ -> Just ()
            (more, b1) <- statement rules s b
            (typeFacts, b2) <- typeSteps rules types invariants fn dest b1
            pure ((more ++ typeFacts) : chunks, b2, Map.delete dest conditions, penv)
        M.Assign dest _ -> do
            (more, b') <- statement rules s b
            (typeFacts, b'') <- typeSteps rules types invariants fn dest b'
            guard (modelled alias)
            pure ((more ++ typeFacts) : chunks, b'', Map.delete dest conditions, penv)
        _ -> do
            (more, b') <- statement rules s b
            pure (more : chunks, b', conditions, penv)

    localNumber (M.Local i) = toInteger i
    localRef i = record "ValueRef::Local" [("local", MInt i)]
    -- The term for the value at a place, from a reference to its root. Making
    -- a borrow checks the index steps; reading a place back after its root
    -- changed does not (the reference validator checks a place only where
    -- the borrow is made and where it is written through).
    placeRefOf checked ref steps b0 = case steps of
        [] -> Just ([], ref, b0)
        M.RefField _ field : rest -> do
            let (function, b1) = namedFunction ("field:" ++ field) b0
                (i, b2) = fresh b1
                local = negate i - 1
                ref' = localRef local
            (more, ref'', b3) <- placeRefOf checked ref' rest b2
            pure ([step "ApplyFresh" [("local", MInt local), ("function", MInt function), ("arguments", MList [ref])]] ++ more, ref'', b3)
        M.RefIndex index : rest -> do
            (indexRef, b1) <- operand index b0
            let (i, b2) = fresh b1
                local = negate i - 1
                ref' = localRef local
            (first, b3) <- if checked then getSteps local ref indexRef b2 else pure ([step "ApplyFresh" [("local", MInt local), ("function", MInt (-14)), ("arguments", MList [ref, indexRef])]], b2)
            (more, ref'', b4) <- placeRefOf checked ref' rest b3
            pure (first ++ more, ref'', b4)
    -- A root whose place at the steps is given a new value: the new root,
    -- built from the old one with that place replaced.
    updateRefOf rootRef steps valueRef b0 = case steps of
        [] -> Just ([], valueRef, b0)
        M.RefField ctor field : rest -> do
            (s1, innerRef, b1) <- placeRefOf False rootRef [M.RefField ctor field] b0
            (s2, newInner, b2) <- updateRefOf innerRef rest valueRef b1
            fields <- case Map.lookup ctor types of
                Just (M.StructDecl fs) -> Just (map fst fs)
                Just (M.EnumDecl variants) -> case [fs | (vname, fs) <- variants, vname == ctor || dropWhile (== ':') (snd (break (== ':') ctor)) == vname || ctor == vname] of
                    fs : _ -> Just (map fst fs)
                    [] -> Nothing
                Nothing -> case [map fst fs | (ename, M.EnumDecl variants) <- Map.toList types, (vname, fs) <- variants, ename ++ "::" ++ vname == ctor] of
                    fs : _ -> Just fs
                    -- (a variant named as its family's, the way fieldsOf finds it)
                    [] -> map fst . snd <$> fieldsOf types (TVariant ctor)
            (s3, argRefs, b3) <- foldM (fieldArg rootRef newInner field) ([], [], b2) fields
            let (constructor, b4) = namedFunction ("ctor:" ++ ctor) b3
                (i, b5) = fresh b4
                local = negate i - 1
                newRef = localRef local
                create = step "ApplyFresh" [("local", MInt local), ("function", MInt constructor), ("arguments", MList argRefs)]
            (projections, b6) <- foldM (projectNew newRef) ([], b5) (zip fields argRefs)
            (checks, b7) <- invariantChecks ctor newRef argRefs fields b6
            pure (s1 ++ s2 ++ s3 ++ [create] ++ projections ++ checks, newRef, b7)
        M.RefIndex index : rest -> do
            (indexRef, b1) <- operand index b0
            (s1, elemRef, b2) <- placeRefOf False rootRef [M.RefIndex index] b1
            (s2, newInner, b3) <- updateRefOf elemRef rest valueRef b2
            let (i, b4) = fresh b3
                local = negate i - 1
                newRef = localRef local
            (s3, b5) <- setSteps local rootRef indexRef newInner b4
            pure (s1 ++ s2 ++ s3, newRef, b5)
      where
        fieldArg rootRef newInner wanted (steps', refs, b) f
            | f == wanted = pure (steps', refs ++ [newInner], b)
            | otherwise = do
                let (function, b1) = namedFunction ("field:" ++ f) b
                    (i, b2) = fresh b1
                    local = negate i - 1
                    ref = localRef local
                pure (steps' ++ [step "ApplyFresh" [("local", MInt local), ("function", MInt function), ("arguments", MList [rootRef])]], refs ++ [ref], b2)
        projectNew newRef (steps', b) (f, argRef) = do
            let (function, b1) = namedFunction ("field:" ++ f) b
                (i, b2) = fresh b1
                local = negate i - 1
                ref = localRef local
            pure (steps' ++ [step "ApplyFresh" [("local", MInt local), ("function", MInt function), ("arguments", MList [newRef])], step "Assume" [("relation", MInt 0), ("left", ref), ("right", argRef)]], b2)
        invariantChecks ctor newRef argRefs fields b = do
            let base = baseNameOf ctor
                clauses = Map.findWithDefault [] base invariants
            if null clauses then pure ([], b) else do
                env <- case traverse refOperand (zip fields argRefs) of Just pairs -> Just (Map.fromList pairs); Nothing -> Nothing
                (checks, b') <- contractSteps rules False env clauses b
                pure (checks, b')
          where
            refOperand (f, MData "ValueRef::Local" fields') = case lookup "local" fields' of Just (MInt n) -> Just (f, M.Copy (M.Local (fromInteger n))); _ -> Nothing
            refOperand _ = Nothing
    -- After a call, what an update argument is to gets the version the
    -- callee's contract gave it.
    versionArg defined callee posts (steps, b) (param, arg) = case [name | p <- [param], Just d <- [Map.lookup p (M.fnLocals callee)], Just name <- [M.localName d]] of
        [name] -> case lookup name posts of
            Nothing -> pure (steps, b)
            Just postRef -> do
                local <- operandLocal arg
                (writeSteps, b2) <- writeVia defined local [] postRef (requiring local b)
                pure (steps ++ writeSteps, b2)
        _ -> pure (steps, b)
    -- After a call, the place a held parameter's update reference is to (a field of a value given to it) has the
    -- value the callee's contract gives it there: a write of each place the may-places say that field may be to,
    -- which have to be known
    heldArg defined callee args (steps, checkedOwners, b) (name, path, value, holderPost) = do
        param <- lookup name [(n, p') | p' <- M.fnParams callee, Just d <- [Map.lookup p' (M.fnLocals callee)], Just n <- [M.localName d]]
        holder <- lookup param (zip (M.fnParams callee) args) >>= operandLocal
        (_, members) <- aliasCandidates alias
        points <- mapM (\(owner, p') -> (,) owner <$> p') (memberLookup (holder, path) members)
        let bIn = requiring holder b
        (writeSteps, owners, b1) <- case points of
            [(owner, p')] -> do
                (ownerRef, _) <- operand (M.Copy owner) bIn
                (updSteps, newOwnerRef, bu) <- updateRefOf ownerRef p' value bIn
                (typeFacts, bt0) <- typeSteps rules types invariants fn owner bu
                (forget, bt) <- forgetElements defined holder p' owner bt0
                (afterSteps, ba) <- afterChangeChecked [] defined True owner bt
                (refresh, br) <- refreshViews defined owner ba
                pure (updSteps ++ [step "Assign" [("local", MInt (localNumber owner)), ("value", newOwnerRef)]] ++ typeFacts ++ forget ++ afterSteps ++ refresh, [owner], br)
            _ : _ : _ -> do
                (alternatives, checked, bc) <- alternativeWrites False points [] value bIn
                (havocked, bh) <- havocAll defined (nub (map fst points)) bc
                (afterSteps, ba) <- foldM (\(acc, current) owner -> do
                    (more, next) <- afterChangeChecked checked defined True owner current
                    pure (acc ++ more, next)) ([], bh) (nub (map fst points))
                pure (alternatives ++ havocked ++ afterSteps, checked, ba)
            [] -> Nothing
        -- (the holder given is the holder the callee's contract describes after the call)
        pure (steps ++ writeSteps ++ [step "Assign" [("local", MInt (localNumber holder)), ("value", holderPost)]], checkedOwners ++ owners ++ [holder], b1)
    -- A write of a value, already saved, through a reference at a place of what it is to: a write of the one known
    -- place the may-places put it at, of each of several known places (checked from the same state), or, otherwise,
    -- of the place its chain of borrows starts from. The references into what changed are bound again and what the
    -- change makes out of date becomes arbitrary (afterChange).
    writeVia defined root place valueRef b0 = case completeTargets root of
        -- (a reference the may-places put at one known place: the write is one of that place; the references whose
        -- chain of borrows passes through it are bound again there, afterChange)
        Just [(owner, path)] | not (any isIndex (path ++ place) && Map.notMember root (aliasBorrows alias)) -> do
            (ownerRef, _) <- operand (M.Copy owner) b0
            (updSteps, newOwnerRef, b4) <- updateRefOf ownerRef (path ++ place) valueRef b0
            (typeFacts, b5) <- typeSteps rules types invariants fn owner b4
            (afterSteps, b6) <- afterChangeChecked [] defined True owner b5
            (refresh, b7) <- refreshViews defined owner b6
            pure (updSteps ++ [step "Assign" [("local", MInt (localNumber owner)), ("value", newOwnerRef)]] ++ typeFacts ++ afterSteps ++ refresh, b7)
        -- (otherwise the write is through the reference, of the place its chain of borrows starts from; the places it
        -- may be to are checked as written, one at an index included, and then made arbitrary, as master's bridge
        -- keeps of a list only its size when an element of it may change)
        known -> do
            let (top, above, placed) = writeTarget alias root
            (topRef, _) <- operand (M.Copy top) b0
            (alternatives, checkedLocals, b3) <- case known of
                Just points@(_ : _ : _) -> alternativeWrites False points place valueRef b0
                Just points@[_] -> alternativeWrites True points place valueRef b0
                _ -> Just ([], [], b0)
            (updSteps, newTopRef, b4) <- updateRefOf topRef (above ++ place) valueRef b3
            (typeFacts, b5) <- typeSteps rules types invariants fn top b4
            (afterSteps, b6) <- afterChangeChecked checkedLocals defined placed top b5
            (rootFacts, b7) <- if root == top then Just ([], b6) else typeSteps rules types invariants fn root b6
            pure (alternatives ++ updSteps ++ [step "Assign" [("local", MInt (localNumber top)), ("value", newTopRef)]] ++ typeFacts ++ afterSteps ++ rootFacts, b7)
    -- After a local gets a new version, the references into it are bound
    -- again, and what that version makes out of date becomes arbitrary.
    -- (`defined` is what every path has assigned here: a reference bound
    -- before its borrow would read locals not assigned yet)
    afterChange = afterChangeChecked []
    afterChangeChecked checked defined placed root b0 = do
        let stale = staleAfter alias placed root
            -- (what the change may reach: the local given a new version, and, through a reference the bridge cannot
            -- place, every place it may be to)
            reach = nub (root : if placed then [] else case completeTargets root of
                Just points -> map fst points
                Nothing -> Set.toList (aliasEscaped alias))
            -- (a local in reach, or one whose invariants speak of what one in reach holds, changed itself)
            affected = nub (reach ++ concatMap (\l -> Set.toList (Map.findWithDefault Set.empty l parentsOfLocals)) reach)
            rebuilt = [holder | ((holder, _), _) <- describedHolders defined reach, holder `notElem` checked, holder `notElem` affected]
        guard (all (\l -> l `elem` checked || l `elem` rebuilt || not (observed b0 l) || checkedWhenStale defined affected l) stale)
        (rebound, b1) <- rebindThrough defined root b0
        (havocked, b2) <- havocAll defined stale b1
        (held, b3) <- foldM (\(acc, current) owner -> do
            (more, next) <- holderUpdates checked defined [owner] owner (localValue owner) current
            pure (acc ++ more, next)) ([], b2) reach
        pure (rebound ++ havocked ++ held, b3)
    -- (a local made arbitrary gets its type's facts back, its invariants included: that is sound only for a value the
    -- change cannot reach, a value whose type has no invariant, or a holder checked again from what it holds a
    -- reference to (holderUpdates))
    checkedWhenStale defined roots l = not (maybe False (Set.member l) defined) || invariantFree Set.empty (localTypeOf l) || (l `notElem` roots && not (mayHoldInto roots l))
    mayHoldInto roots l = case aliasCandidates alias of
        Just (targets, members) ->
            let points = Map.findWithDefault [] l targets ++ concat [ps | ((holder, _), ps) <- members, holder == l]
                described = Map.member l targets || any (\((holder, _), _) -> holder == l) members
             in not described || any (\(owner, _) -> owner `elem` roots) points
        Nothing -> True
    -- The places a reference may be to, when the may-places know all of them and the path to each
    completeTargets ref = case aliasCandidates alias of
        Just (targets, _) -> case Map.findWithDefault [] ref targets of
            points@(_ : _) -> mapM (\(owner, path) -> (,) owner <$> path) points
            [] -> Nothing
        Nothing -> Nothing
    -- The holders the may-places describe as holding a reference into one of these locals
    describedHolders defined roots = case aliasCandidates alias of
        Just (_, members) -> [entry | entry@((holder, _), points) <- members, holder `notElem` roots, maybe True (Set.member holder) defined, any ((`elem` roots) . fst) points]
        Nothing -> []
    -- Each holder of a reference into the local is rebuilt around the local's value and its type's invariants are
    -- checked of the rebuilt holder, and so on for the holders of a reference into it. A holder that may hold one of
    -- several places, or one at a path not known, is rebuilt with an arbitrary value there only when that value's type
    -- has no invariant to assume; otherwise the change is not modelled.
    holderUpdates checked defined seen root newRoot b0 = foldM (\(steps, current) ((holder, path), points) -> do
        leaves <- localReferenceLeaves (buildStorage b0') types fn holder
        refTy <- case leaves of [(_, ty)] -> Just ty; _ -> Nothing
        (reads, pointee, afterRead) <- case points of
            [(owner, Just aliasPath)] | owner == root -> placeRefOf True newRoot aliasPath current
            _ -> freshOf refTy current
        (rebuild, newHolder, afterCheck) <- updateRefOf (localValue holder) path pointee afterRead
        (deeper, afterDeeper) <- holderUpdates checked defined (holder : seen) holder newHolder afterCheck
        -- (and the references whose chain of borrows passes through the rebuilt holder read it again)
        (views, afterViews) <- rebindThrough defined holder afterDeeper
        pure (steps ++ reads ++ rebuild ++ [step "Assign" [("local", MInt (localNum holder)), ("value", newHolder)]] ++ deeper ++ views, afterViews)) ([], b0)
            [entry | entry@((holder, _), _) <- describedHolders defined [root], holder `notElem` checked, holder `notElem` seen, observed b0 holder]
    -- (an arbitrary value of what a reference of the type is to: only of a type with no invariant)
    freshOf refTy b = do
        guard (invariantFree Set.empty (unref refTy))
        let (local, value, b1) = temporary b
            fake = fn{M.fnLocals = Map.insert local (M.LocalDecl (unref refTy) Nothing) (M.fnLocals fn)}
        (facts, b2) <- typeSteps rules types invariants fake local b1
        pure (step "Havoc" [("local", MInt (localNum local))] : facts, value, b2)
    -- What a call may change through what it is given (master's heldStale: a value given that holds an update
    -- reference; a type parameter is taken, as in master's generic validation, to hold none)
    callStale calleeOp args = heldStale functions alias calleeOp args
    resultPlace defined dest b0 = case (Map.member dest (aliasBorrows alias), completeTargets dest) of
        (False, Just [(owner, path)]) | maybe False (Set.member owner) defined -> do
            (more, placeRef, b1) <- placeRefOf True (localValue owner) path b0
            (descendants, b2) <- rebindThrough defined dest b1
            pure (more ++ [step "Assign" [("local", MInt (localNum dest)), ("value", placeRef)]] ++ descendants, b2)
        _ -> Just ([], b0)
    -- After a place a reference the bridge cannot place is to gets a new value through it, the references the
    -- may-places put at one known place of that owner read it again, and those whose chain of borrows passes through
    -- one of them are bound again from it (the others were made arbitrary, staleAfter)
    refreshViews defined owner b0 = case aliasCandidates alias of
        Just (targets, _) -> foldM (\(steps, current) (ref, path) -> do
            (more, placeRef, next) <- placeRefOf False (localValue owner) path current
            -- (and the references whose chain of borrows passes through it)
            (descendants, after) <- rebindThrough defined ref next
            pure (steps ++ more ++ [step "Assign" [("local", MInt (localNum ref)), ("value", placeRef)]] ++ descendants, after)) ([], b0)
                [(ref, path) | (ref, [(o, Just path)]) <- Map.toList targets, o == owner, ref /= owner, Map.notMember ref (aliasBorrows alias), maybe False (Set.member ref) defined]
        Nothing -> Just ([], b0)
    -- (a write at an index of a place the chain of borrows does not reach keeps, as master's bridge does, only the
    -- shape of what was lent: the other elements' values are not known afterwards; the write itself was checked)
    forgetElements defined root path owner b0
        | any isIndex path && Map.notMember root (aliasBorrows alias) = havocOne defined ([], b0) owner
        | otherwise = Just ([], b0)
    -- A write through a reference that may be to any of several known places is checked as a write of each, all
    -- from the state before it: the invariants of the types on the way and of the holders of a reference into each
    -- (and theirs). Only the checks are kept; the write itself is the one through the reference, whose places are
    -- then made arbitrary with their type's facts, which these checks justify (afterChange).
    -- (a place at an index among several is not checked here: such a write is not modelled)
    alternativeWrites indexed points place valueRef b0 = do
            guard (indexed || all (not . any isIndex . (++ place) . snd) points)
            (checks, after) <- foldM (\(acc, current) (owner, path) -> do
                (ownerRef, _) <- operand (M.Copy owner) current
                (more, hypothetical, next) <- updateRefOf ownerRef (path ++ place) valueRef current
                (holderChecks, done) <- holderUpdates [] (buildDefined current) [owner] owner hypothetical next
                pure (acc ++ more ++ [s' | s' <- holderChecks, not (assignsLocal s')], done)) ([], b0) points
            let owners = nub (map fst points)
            pure (checks, owners ++ transitiveHolders (buildDefined b0) owners, after)
    transitiveHolders defined roots = go [] roots
      where
        go seen [] = seen
        go seen (r : rest) = let hs = [h | ((h, _), _) <- describedHolders defined [r], h `notElem` seen, h `notElem` roots] in go (seen ++ hs) (rest ++ hs)
    isIndex step' = case step' of
        M.RefIndex _ -> True
        _ -> False
    -- (an assignment of one of the function's own locals; the checks' fresh locals keep theirs)
    assignsLocal v = case v of
        MData "ExecutionStep::Assign" fields | Just (MInt n) <- lookup "local" fields -> n >= 0
        _ -> False
    -- (whether no value of the type, through value fields and elements, has an invariant of its own: a type's own clauses,
    -- List and Box included, are checked before its parts, and what its references are to is part of it; a type this
    -- cannot tell answers no; an instance met again on the way has been examined already)
    invariantFree startSeen startTy = go startSeen [startTy]
      where
        go _ [] = True
        go seen (ty : rest) = case ty of
            TInt -> go seen rest
            TByte -> go seen rest
            TBool -> go seen rest
            TWord _ _ -> go seen rest
            TRef inner -> go seen (inner : rest)
            TMutRef inner -> go seen (inner : rest)
            TFn _ _ -> go seen rest
            TArrayOf element _ -> go seen (element : rest)
            TUninit element -> go seen (element : rest)
            _ | Set.member ty seen -> go seen rest
            TNamed base _ | not (null (Map.findWithDefault [] base invariants) && null (Map.findWithDefault [] (baseNameOf base) invariants)) -> False
            (listElement (buildStorage b0') -> Just element) -> go (Set.insert ty seen) (element : rest)
            (boxContent (buildStorage b0') -> Just element) -> go (Set.insert ty seen) (element : rest)
            TNamed base args | Just (M.EnumDecl variants) <- Map.lookup (instanceName base args) types <|> Map.lookup base types ->
                go (Set.insert ty seen) ([snd f | (_, fs) <- variants, f <- fs] ++ rest)
            TNamed _ _ -> case fieldsOf types ty of
                Just (_, fs) -> go (Set.insert ty seen) (map snd fs ++ rest)
                Nothing -> False
            -- (a variant has its family's clauses and its own fields)
            TVariant name | let family = takeWhile (/= ':') name, null (Map.findWithDefault [] family invariants) && null (Map.findWithDefault [] (baseNameOf family) invariants) -> case fieldsOf types ty of
                Just (_, fs) -> go (Set.insert ty seen) (map snd fs ++ rest)
                Nothing -> False
            _ -> False
    rebindThrough defined root b0 = foldM bindView ([], b0) [view | view@(ref, _, _) <- viewsThrough alias root, maybe True (Set.member ref) defined]
    bindView (steps, b) (ref, top, placeSteps) = do
        (more, placeRef, b') <- placeRefOf False (localRef (localNumber top)) placeSteps b
        pure (steps ++ more ++ [step "Assign" [("local", MInt (localNumber ref)), ("value", placeRef)]], b')
    -- (only a local every path has assigned: a havoc would define one)
    havocAll defined locals b0 = foldM (havocOne defined) ([], b0) [l | l <- locals, maybe False (Set.member l) defined]
    havocOne defined (steps, b) l = do
        let (i, b1) = fresh b
            oldLocal = negate i - 1
            save = step "Assign" [("local", MInt oldLocal), ("value", localRef (localNumber l))]
        (kept, b2) <- if keepsShape l then shapeKept l (localRef oldLocal) b1 else Just ([], b1)
        (facts, b3) <- if observed b l then typeSteps rules types invariants fn l b2 else Just ([], b2)
        (rebound, b4) <- rebindThrough defined l b3
        pure (steps ++ [save, step "Havoc" [("local", MInt (localNumber l))]] ++ kept ++ facts ++ rebound, b4)
    localTypeOf l = maybe TInt M.localType (Map.lookup l (M.fnLocals fn))
    -- (a write through a reference held in a value, or lent to a part of it,
    -- changes that part, not the value's size or its other fields; a value
    -- lent whole may have changed whole)
    keepsShape l = not (Set.member l (aliasRefRoots alias)) && all (not . null) lentPaths
      where
        lentPaths = Map.findWithDefault [] l (aliasEscapedPaths alias)
    shapeKept l old b = keptAlong (localTypeOf l) (Map.findWithDefault [] l (aliasEscapedPaths alias)) old (localRef (localNumber l)) b
    -- (each part is kept unless a lent path ends at it; a struct field off
    -- every lent path, holding no reference, is kept whole)
    keptAlong t paths old new b
        | any null paths = Just ([], b)
        | otherwise = case t of
            TArrayOf _ _ -> equalUnder (-13) old new b
            list | Just _ <- listElement (buildStorage b) list -> equalUnder (-13) old new b
            TNamed name _ | Just (M.StructDecl fields) <- Map.lookup name types -> foldM keepField ([], b) [(f, ft) | (f, ft) <- fields, not (holdsRef (buildStorage b) types ft)]
            _ -> Just ([], b)
      where
        keepField (acc, bb) (f, ft) = do
            let (fid, bb1) = namedFunction ("field:" ++ f) bb
                below = [rest | M.RefField _ g : rest <- paths, g == f]
            (more, bb2) <- if null below
                then equalUnder fid old new bb1
                else do
                    let (i, bx1) = fresh bb1
                        (j, bx2) = fresh bx1
                        was = negate i - 1
                        now = negate j - 1
                        project local value = step "ApplyFresh" [("local", MInt local), ("function", MInt fid), ("arguments", MList [value])]
                    (inner, bx3) <- keptAlong ft below (localRef was) (localRef now) bx2
                    pure (if null inner then [] else project was old : project now new : inner, bx3)
            pure (acc ++ more, bb2)
    equalUnder function old new bb =
        let (i, bb1) = fresh bb
            (j, bb2) = fresh bb1
            was = negate i - 1
            now = negate j - 1
         in Just ([ step "ApplyFresh" [("local", MInt was), ("function", MInt function), ("arguments", MList [old])]
                  , step "ApplyFresh" [("local", MInt now), ("function", MInt function), ("arguments", MList [new])]
                  , step "Assume" [("relation", MInt 0), ("left", localRef was), ("right", localRef now)] ], bb2)
    jump (M.BlockId target) = record "ExecutionEnd::Jump" [("target", MInt (toInteger target))]
    -- The test a branch on a Boolean local is, when its own block made it:
    -- the block's last assignment of the local is `is` of a local that no
    -- statement of the block assigns or writes through (a test made before,
    -- or of a value changed since, is only the Boolean it gave)
    variantTestIn :: [M.Statement] -> M.Local -> Maybe (M.Operand, Name)
    variantTestIn stmts local = fmap (\(src, name, _) -> (src, name)) (variantTestAt stmts local)
    -- The same, and whether the block gave the tested value another value
    -- before it tested it (what tests before the block found is then of
    -- another value)
    variantTestAt :: [M.Statement] -> M.Local -> Maybe (M.Operand, Name, Bool)
    variantTestAt stmts local = case [k | (k, M.Assign dest _) <- zip [0 :: Int ..] stmts, dest == local] of
        [] -> Nothing
        assignedAt -> case stmts !! last assignedAt of
            M.Assign _ (M.IsVariant src@(M.Copy object) name)
                | null [() | (k, M.Assign d _) <- indexed, d == object, k > last assignedAt]
                , null [() | M.AssignRef _ _ _ <- stmts] -> Just (src, name, not (null [() | (k, M.Assign d _) <- indexed, d == object, k < last assignedAt]))
            _ -> Nothing
      where
        indexed = zip [0 :: Int ..] stmts
    normal r a b = case r of
                Eq -> (0, a, b)
                NotEq -> (1, a, b)
                Lt -> (2, a, b)
                LtEq -> (3, a, b)
                Gt -> (2, b, a)
                GtEq -> (3, b, a)

-- How many edges of a function's graph enter each block, the function's own
-- entry among them
predecessorEdges :: M.Function -> Map.Map M.BlockId Int
predecessorEdges fn = Map.fromListWith (+) ((M.BlockId 0, 1) : [(target, 1) | blk <- Map.elems (M.fnBlocks fn), target <- M.successors (M.blockTerminator blk)])

-- The blocks of each loop: its header and every block that can get back to it
-- without passing the header. A block that leaves the loop (a return, or an
-- exit from inside the body) is not in the region, so the checker walks it as
-- an exit from the loop, as the reference validator does.
loopRegions :: M.Function -> Map.Map M.BlockId (Set.Set M.BlockId)
loopRegions fn = Map.mapWithKey regionOf (M.specLoops (M.fnSpec fn))
  where
    blocks = M.fnBlocks fn
    succs b = maybe [] (M.successors . M.blockTerminator) (Map.lookup b blocks)
    (_, _, _, backEdges) = dfs (Set.empty, [], Set.empty, []) (M.BlockId 0)
    dfs (seen, acc, active, edges) b
        | Set.member b seen = (seen, acc, active, edges)
        | otherwise =
            let visit (s0, a0, act0, e0) next
                    | Set.member next act0 = (s0, a0, act0, (b, next) : e0)
                    | otherwise = dfs (s0, a0, act0, e0) next
                (s1, a1, _, e1) = foldl visit (Set.insert b seen, acc, Set.insert b active, edges) (succs b)
             in (s1, b : a1, active, e1)
    preds = Map.fromListWith (++) [(target, [from]) | from <- Map.keys blocks, target <- succs from]
    backSources = Map.fromListWith (++) [(target, [from]) | (from, target) <- backEdges]
    regionOf header _ = go (Set.singleton header) (Map.findWithDefault [] header backSources)
    go seen [] = seen
    go seen (b : rest)
        | Set.member b seen = go seen rest
        | otherwise = go (Set.insert b seen) (Map.findWithDefault [] b preds ++ rest)

-- What a block knows of the list and array literals it names: each is an
-- application of its constructor to its elements, with its size and its
-- elements as reads of it. A function's state starts without them (a
-- function with many literals, the ones of the strings it compares, would
-- otherwise carry all of them into every proof), and each block that
-- names a literal, or a literal inside one, applies them first.
literalFacts :: [MirValue] -> Build -> ([MirValue], Build)
literalFacts values b0 =
    let (newestFirst, b) = foldl addApp ([], b0) (concatMap appsOf (closure Set.empty (concatMap termsIn values)))
     in (reverse newestFirst, b)
  where
    owner app = case app of
        MData _ fields -> case (lookup "id" fields, lookup "function" fields, lookup "arguments" fields) of
            (Just (MInt i), Just (MInt f), Just (MList args))
                | f == -12 || f == -15 -> Just (i, app, [a | MInt a <- args])
                | (MInt a : _) <- args -> Just (a, app, [])
            _ -> Nothing
        _ -> Nothing
    owned = Map.fromListWith (flip (++)) [(o, [(app, inner)]) | Just (o, app, inner) <- map owner (reverse (literalApps b0))]
    appsOf o = map fst (Map.findWithDefault [] o owned)
    closure _ [] = []
    closure seen (t : rest)
        | Set.member t seen || not (Map.member t owned) = closure seen rest
        | otherwise = t : closure (Set.insert t seen) (concatMap snd (Map.findWithDefault [] t owned) ++ rest)
    termsIn v = case v of
        MData "ValueRef::Term" [("term", MInt t)] -> [t]
        MData _ fields -> concatMap (termsIn . snd) fields
        MList items -> concatMap termsIn items
        _ -> []
    addApp (acc, b) app = case app of
        MData _ fields | Just (MInt i) <- lookup "id" fields, Just f <- lookup "function" fields, Just (MList args) <- lookup "arguments" fields ->
            let refs = [record "ValueRef::Term" [("term", a)] | a <- args]
             in (step "Literal" [("result", MInt i), ("function", f), ("arguments", MList refs)] : acc, b)
        _ -> (acc, b)

contextOf :: Build -> MirValue
contextOf b = record "ValidatorContext" [("equalities", MList []), ("applications", MList (literalApps b)), ("constants", MList (literalTerms b)), ("orders", MList []), ("different", MList []), ("variants", MList []), ("fieldFunctions", MList [MInt i | (name, i) <- namedFunctions b, "field:" `isPrefixOf` name]), ("constructorFunctions", MList [MInt i | (name, i) <- namedFunctions b, "ctor:" `isPrefixOf` name]), ("constructorFields", MList [record "ConstructorField" [("constructor", MInt c), ("field", MInt f), ("index", MInt i)] | (c, f, i) <- ctorFields b]), ("differences", MList [])]

-- A proof rule is checked once, generically: its input clauses are assumed
-- over fresh parameter terms, then its body and output clauses are checked.
-- An axiom has no body and is taken on trust, as `tersus assumptions` says.
encodeRule :: Rules -> (Variable, Rule) -> Maybe (MirValue, MirValue, Integer)
encodeRule rules (_, (params, ins, outs, Just body)) = do
    let indexed = zip params [0 ..]
        env0 = Map.fromList [(param, M.Copy (M.Local i)) | (param, i) <- indexed]
        alloc (bindings, b) (_, i) = let (term, b') = fresh b in (bindings ++ [record "LocalBinding" [("local", MInt (toInteger i)), ("term", MInt term)]], b')
        (paramBindings, b0) = foldl alloc ([], emptyBuild) indexed
    (inSteps, b1, env1, next1) <- genericClauses rules True env0 ins b0 (length params)
    (bodySteps, b2, env2, next2) <- genericClauses rules False env1 body b1 next1
    (outSteps, b3, _, _) <- genericClauses rules False env2 outs b2 next2
    let block' = record "ExecutionBlock" [("id", MInt 0), ("steps", MList (inSteps ++ bodySteps ++ outSteps)), ("end", record "ExecutionEnd::Done" [])]
        initial = record "ExecutionState" [("context", contextOf b3), ("locals", MList paramBindings), ("templates", MList []), ("floor", MInt 0)]
    pure (MList [block'], initial, 0)
encodeRule _ _ = Nothing

genericClauses :: Rules -> Bool -> M.Env -> [ValidationStatement] -> Build -> Int -> Maybe ([MirValue], Build, M.Env, Int)
genericClauses rules assumeMode env0 clauses b0 next0 = do
    (chunks, b, env, next) <- foldM go ([], b0, env0, next0) clauses
    pure (concat (reverse chunks), b, env, next)
  where
    go (chunks, b, env, next) (ProofAssert proof) = do
        (more, b') <- contractSteps rules assumeMode env [ProofAssert proof] b
        pure (more : chunks, b', env, next)
    go (chunks, b, env, next) (AssignProofVar var expr) = do
        (prefix, ref, b') <- proofOperand env (exprToProof expr) b
        let assign = step "Assign" [("local", MInt (toInteger next)), ("value", ref)]
        pure ((prefix ++ [assign]) : chunks, b', Map.insert var (M.Copy (M.Local next)) env, next + 1)
    go (chunks, b, env, next) (Rewrite rule) = do
        (more, b') <- rewriteSteps rules env rule b
        pure (more : chunks, b', env, next)
    go (chunks, b, env, next) (Assume proof) = do
        (more, b') <- contractSteps rules True env [ProofAssert proof] b
        pure (more : chunks, b', env, next)

encodeFunction :: Bool -> Storage -> Map.Map Name M.TypeDecl -> Map.Map Name [ValidationStatement] -> Map.Map Name M.Function -> Map.Map Name Int -> (Set.Set Name, Set.Set Name) -> Rules -> Bool -> M.Function -> Maybe (MirValue, MirValue, Integer)
encodeFunction physical storage types invariants functions recursionComponents (worldReaders, inputReaders) rules allowCalls fn
    | any (\(M.Local n) -> n < 0) (Map.keys (M.fnLocals fn)) = Nothing
    | length (M.fnParams fn) /= length (nub (M.fnParams fn)) = Nothing
    | M.Local 0 `elem` M.fnParams fn = Nothing
    | length (M.fnSizeParams fn) > length (M.fnParams fn) = Nothing
    | length (M.fnSizeParams fn) /= length (nub (M.fnSizeParams fn)) = Nothing
    | any ambiguousSizeName (M.fnSizeParams fn) = Nothing
    | any parameterAssigned sizeParams = Nothing
    | any wrongSizeName (zip sizeParams (M.fnSizeParams fn)) = Nothing
    | Map.member (M.BlockId (-1)) (M.fnBlocks fn) = Nothing
    -- (the native library works on the structs a list and a Box are made of:
    -- an operation of the logical list or Box, which those structs stand for
    -- in every other program, is not one it may use)
    | physical && any logicalContainerUse (concatMap M.blockStatements (Map.elems (M.fnBlocks fn))) = Nothing
    | otherwise = do
        let (params, start) = foldl addParam ([], emptyBuild{buildPhysical = physical, buildStorage = storage, buildCopy = isCopyName (M.fnName fn), buildGeneric = Map.member genericKey (M.specEnv (M.fnSpec fn)), buildFunctions = functions, buildRules = rules, buildReaders = worldReaders, buildInputReaders = inputReaders}) (M.fnParams fn)
        (paramFacts, withTypes) <- foldM addType ([], start) (M.fnParams fn)
        (sizeFacts, withSizes) <- sizeParameterSteps True fn (M.fnParams fn) withTypes
        (requires0, withRequires0) <- contractSteps rules True (M.specEnv spec) (M.specRequires spec) withSizes
        -- (what the input contract defines is the caller's value at entry,
        -- which the output contract may name)
        let (entryChunks, withRequires) = foldl (defineLocal False (M.specEnv spec)) ([], withRequires0) (contractDefinitions (M.specRequires spec))
            requires = requires0 ++ concat (reverse entryChunks)
        let callerComponent = case Map.lookup (M.fnName fn) functions of
                Just declared | declared == fn -> Map.lookup (M.fnName fn) recursionComponents
                _ -> Nothing
            recurses callee = case callerComponent of
                Just cid -> Map.lookup callee recursionComponents == Just cid
                Nothing -> reachesName functions fn callee (M.fnName fn)
            recursive = any recurses (callNamesOf fn)
        (variantSteps, termInfo, withVariant) <- case M.specTermination spec of
            Just (Counting expr) -> do
                (steps, variantRef, b1) <- exprOperand (M.specEnv spec) expr withRequires
                (zero, b2) <- operand (M.Const (M.CInt 0)) b1
                pure (steps ++ [check 3 zero variantRef], if recursive then Just (False, variantRef) else Nothing, b2)
            Just (Parts expr) | recursive -> do
                (steps, variantRef, b1) <- exprOperand (M.specEnv spec) expr withRequires
                pure (steps, Just (True, variantRef), b1)
            _ -> pure ([], Nothing, withRequires)
        let predecessors = predecessorEdges fn
            regions = loopRegions fn
            alias = aliasingOf storage types functions fn
            parentsOfLocals = invariantParents storage alias types invariants functions fn
            (liveAfterStatements, liveAtEnd) = validationLiveness storage types functions fn
            defAssigned = definitelyAssigned alias fn
            reassigned = reassignedParamsWith alias storage types functions fn
            addBlock (blocks, b) entry = do
                (v, b') <- block alias parentsOfLocals liveAfterStatements liveAtEnd defAssigned reassigned recurses types invariants functions rules termInfo allowCalls fn predecessors regions entry b
                pure (v : blocks, b')
        (blocksNewestFirst, b) <- foldM addBlock ([], withVariant) (Map.toList (M.fnBlocks fn))
        let blocks = reverse blocksNewestFirst
        let (entryLiterals, b') = literalFacts (paramFacts ++ sizeFacts ++ requires ++ variantSteps) b
            context = contextOf b'{literalApps = []}
            oldSteps = [step "Assign" [("local", MInt (-(1000000 + localNum p))), ("value", record "ValueRef::Local" [("local", MInt (localNum p))])] | p <- M.fnParams fn, Just d <- [Map.lookup p (M.fnLocals fn)], Just name <- [M.localName d], name `elem` M.specMutParams spec]
            entrySteps = [step "Assign" [("local", MInt (-(2000000 + localNum p))), ("value", record "ValueRef::Local" [("local", MInt (localNum p))])] | (_, p) <- reassigned]
            entry = record "ExecutionBlock" [("id", MInt (-1)), ("steps", MList (entryLiterals ++ paramFacts ++ sizeFacts ++ requires ++ variantSteps ++ oldSteps ++ entrySteps)), ("end", record "ExecutionEnd::Jump" [("target", MInt 0)])]
        -- (a floor of 0 claims nothing: validateExecution lowers it to the least id the state mentions)
        pure (MList (entry : blocks), record "ExecutionState" [("context", context), ("locals", localsMap params), ("templates", MList []), ("floor", MInt 0)], -1)
  where
    logicalContainerUse st = case st of
        M.Assign _ rv -> logicalRvalue rv
        M.Peek _ rv -> logicalRvalue rv
        M.AssignRef _ _ rv -> logicalRvalue rv
        _ -> False
    logicalRvalue rv = case rv of
        M.ListOp op args -> op `elem` [M.Length, M.First, M.Last, M.Get, M.Push, M.Pop, M.Set, M.NewArray, M.NewBoxed, M.NewEmptyBoxed, M.FromList] || any containerConstant args
        M.MakeList _ -> True
        M.MakeBox _ -> True
        M.Unbox _ -> True
        M.Unsize _ -> True
        M.Use o -> containerConstant o
        M.ReadField o owner _ -> throughContainer o owner
        M.IsVariant o owner -> throughContainer o owner
        M.AsVariant o owner -> throughContainer o owner
        _ -> False
    containerConstant (M.Const c) = case c of
        M.CList _ -> True
        M.CArray _ -> True
        _ -> False
    containerConstant _ = False
    -- (a field or a variant of what a Box holds, read through the Box)
    throughContainer (M.Copy l) owner = case M.localType <$> Map.lookup l (M.fnLocals fn) of
        Just (TNamed base _) | base `elem` [storageList storage, storageBox storage] -> baseNameOf owner /= base
        _ -> False
    throughContainer (M.Move l) owner = throughContainer (M.Copy l) owner
    throughContainer _ _ = False
    spec = M.fnSpec fn
    sizeParams = drop (length (M.fnParams fn) - length (M.fnSizeParams fn)) (M.fnParams fn)
    parameterAssigned local = any (writes local) (concatMap M.blockStatements (Map.elems (M.fnBlocks fn))) || any (terminatorWrites local . M.blockTerminator) (Map.elems (M.fnBlocks fn))
    writes local (M.Assign dest _) = local == dest
    writes local (M.Peek dest _) = local == dest
    writes local (M.Drop dest) = local == dest
    writes _ _ = False
    terminatorWrites local (M.Call _ _ dest _) = local == dest
    terminatorWrites _ _ = False
    wrongSizeName (local, name) = (M.localName =<< Map.lookup local (M.fnLocals fn)) /= Just name
    ambiguousSizeName name = length [p | p <- M.fnParams fn, Just d <- [Map.lookup p (M.fnLocals fn)], M.localName d == Just name] /= 1
    addParam (params, b) (M.Local local) =
        let (term, b') = fresh b
         in (params ++ [(toInteger local, term)], b')
    -- A HashMap value with every entry in its single bucket: lookups hash to bucket 0 of one,
    -- and the first insert past four entries spreads it into the usual shape.
    localsMap bindings =
        record "HashMap"
            [ ("buckets", MList [MList [record "Entry" [("key", MInt local), ("value", MInt term)] | (local, term) <- bindings]])
            , ("count", MInt (toInteger (length bindings)))
            ]
    addType (steps, b) local = do
        (more, b') <- typeSteps rules types invariants fn local b
        pure (steps ++ more, b')

-- An obligation keeps the words of the contract it checks, as a note the
-- validator never sees: encode takes the notes off, and a failure is told in
-- them (obligationNote finds the note of a function's block and step)
withNote :: String -> MirValue -> MirValue
withNote text (MData name fields) = MData name (fields ++ [("note", MFn text)])
withNote _ v = v

notedProof :: VariableProof -> MirValue -> MirValue
notedProof proof = withNote (renderVarProof proof)

renote :: String -> MirValue -> MirValue
renote text (MData name fields) | isJust (lookup "note" fields) = withNote text (MData name (filter ((/= "note") . fst) fields))
renote _ v = v

withoutNotes :: MirValue -> MirValue
withoutNotes v = case v of
    MData name fields -> MData name [(k, withoutNotes x) | (k, x) <- fields, k /= "note"]
    MList items -> MList (map withoutNotes items)
    _ -> v

encode :: M.Program -> Either String [(Name, (MirValue, MirValue, Integer))]
encode = encodeAs False

-- The native storage library (lib/std/lists/lists.tersus and lib/std/box/box.tersus, linked):
-- a List and a Box are the structs they are made of, with their invariants,
-- and its functions, all generic, are checked as written, for any type
-- (nothing is known of a value of a type parameter, so what is proved holds
-- for every type)
encodeLibrary :: M.Program -> Either String [(Name, (MirValue, MirValue, Integer))]
encodeLibrary = encodeAs True

encodeAs :: Bool -> M.Program -> Either String [(Name, (MirValue, MirValue, Integer))]
encodeAs physical program = fmap (map withoutFunctionNotes) (encodeNoted physical program)

encodePrepared :: Bool -> M.Program -> Either String [(Name, (MirValue, MirValue, Integer))]
encodePrepared physical program = fmap (map withoutFunctionNotes) (encodeMono physical program)

-- Whole-program structural checks run once up front while each function's encoding stays lazy so
-- ValidatorNative.validationRefusals can encode, serialize, and check functions in parallel across cores.
encodePreparedTasks :: Bool -> M.Program -> Either String [(Name, Int, Either String (MirValue, MirValue, Integer))]
encodePreparedTasks physical program = do
    (functions, invariants, types, rules', effects, checkedFns, witnesses) <- prepareMono physical program
    let recursionComponents = directRecursion functions
        encodeOne fn = case encodeFunction physical (M.progStorage program) types invariants functions recursionComponents effects rules' True fn of
            Nothing -> Left ("an operation in " ++ M.fnName fn)
            Just (blocks, state, entry) -> Right (withoutNotes blocks, state, entry)
        fnTasks = [(M.fnName fn, Map.size (M.fnBlocks fn), encodeOne fn) | fn <- checkedFns]
        witnessTasks = [(M.fnName fn, Map.size (M.fnBlocks fn), encodeOne fn) | fn <- witnesses]
        ruleTasks = [("rule " ++ name, 1, Right (withoutNotes blocks, state, entry)) | entry@(name, _) <- Map.toList rules', Just (blocks, state, entry) <- [encodeRule rules' entry]]
        mainFn = M.progMain program
        mainTask = (M.fnName mainFn, Map.size (M.fnBlocks mainFn), encodeOne mainFn)
    -- Force shared whole-program structures before parallel workers touch them.
    seq (Map.size functions + Map.size invariants + Map.size types + Map.size rules' + Map.size recursionComponents + Set.size (fst effects) + Set.size (snd effects))
        (Right (fnTasks ++ witnessTasks ++ ruleTasks ++ [mainTask]))

withoutFunctionNotes :: (Name, (MirValue, MirValue, Integer)) -> (Name, (MirValue, MirValue, Integer))
withoutFunctionNotes (name, (blocks, state, entry)) = (name, (withoutNotes blocks, state, entry))

viewFor :: Bool -> M.Program -> M.Program
viewFor physical program = if physical then program else sourceContainerView program

obligationNote :: Bool -> M.Program -> Name -> Int -> Int -> Maybe String
obligationNote physical program = noteFrom (encodeNoted physical program)

obligationNotePrepared :: Bool -> M.Program -> Name -> Int -> Int -> Maybe String
obligationNotePrepared physical program = noteFrom (encodeMono physical program)

noteFrom :: Either String [(Name, (MirValue, MirValue, Integer))] -> Name -> Int -> Int -> Maybe String
noteFrom encoded name blockId stepIndex = do
    functions <- either (const Nothing) Just encoded
    (blocks, _, _) <- lookup name functions
    blockList <- listItems blocks
    MData _ fields <- find (\b -> case b of MData _ fs -> lookup "id" fs == Just (MInt (toInteger blockId)); _ -> False) blockList
    steps <- listItems =<< lookup "steps" fields
    -- (a loop's header reports a failed check of its invariant or its measure by the check's place in the loop's checks)
    case lookup "end" fields of
        Just (MData "ExecutionEnd::Loop" loopFields) | Just (MList checks) <- lookup "checks" loopFields, stepIndex >= 0, stepIndex < length checks ->
            Just (case checks !! stepIndex of
                MData _ checkFields | Just (MFn text) <- lookup "note" checkFields -> "the invariant " ++ text ++ " of the loop at block " ++ show blockId
                _ -> "that the measure of the loop at block " ++ show blockId ++ " (its shrinks) is not negative and smaller after each iteration")
        _ -> do
            if stepIndex >= 0 && stepIndex < length steps then Just () else Nothing
            MData _ stepFields <- Just (steps !! stepIndex)
            MFn text <- lookup "note" stepFields
            pure text
  where
    listItems (MList items) = Just items
    listItems _ = Nothing

encodeNoted :: Bool -> M.Program -> Either String [(Name, (MirValue, MirValue, Integer))]
-- Generic functions are checked as the copies a call decides (MirMono
-- makes them for native code after validation there; the validator
-- written in Tersus is given the same copies, so a call of a generic
-- function names the copy of it the call decides).
encodeNoted physical raw = do
    view <- validationView physical raw
    encodeMono physical (retainValidationTemplates view (monomorphizeForValidation view))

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
    -- A contract can name a generic function nothing calls (a method
    -- the contract measures by, like size): monomorphisation keeps
    -- only the copies a call decides, so the templates stay beside
    -- them as the contracts' sources (they are not checked as
    -- functions, only where a call decides their types).
    -- A function generic only in sizes is checked as written, as the
    -- reference checks it (its sizes are values), whether or not a call
    -- makes a copy of it.
retainValidationTemplates original mono = mono
    { M.progFunctions = Map.union (M.progFunctions mono) (Map.filter genericForValidation (M.progFunctions original))
    , M.progTypes = Map.union (M.progTypes mono) (M.progTypes original)
    , M.progCaptureStorage = M.progCaptureStorage original
    }

encodeMono :: Bool -> M.Program -> Either String [(Name, (MirValue, MirValue, Integer))]
encodeMono physical program = do
    (functions, invariants, types, rules', effects, checkedFns, witnesses) <- prepareMono physical program
    let recursionComponents = directRecursion functions
        encodeOne fn = maybe (Left ("an operation in " ++ M.fnName fn)) (\v -> Right (M.fnName fn, v)) (encodeFunction physical (M.progStorage program) types invariants functions recursionComponents effects rules' True fn)
    checked <- traverse encodeOne checkedFns
    checkedConversions <- traverse encodeOne witnesses
    main <- encodeOne (M.progMain program)
    let ruleEntries = [("rule " ++ name, v) | entry@(name, _) <- Map.toList rules', Just v <- [encodeRule rules' entry]]
    pure (checked ++ checkedConversions ++ ruleEntries ++ [main])

prepareMono :: Bool -> M.Program -> Either String (Map.Map Name M.Function, Map.Map Name [ValidationStatement], Map.Map Name M.TypeDecl, Rules, (Set.Set Name, Set.Set Name), [M.Function], [M.Function])
prepareMono physical program
    | Just fn <- find unsupportedFunction allFunctions = Left ("a type of a local, the result or a reference result of " ++ M.fnName fn)
    | Just (name, _) <- find (unsupportedDecl . snd) (Map.toList (M.progTypes program)) = Left ("a field type of " ++ name)
    | Just (whereUsed, _) <- find (not . validAnnotation . snd) declaredTypes = Left ("an invalid function type contract in " ++ whereUsed)
    | not (null (M.fnParams (M.progMain program))) = Left "a main function with parameters"
    | not (null (M.specRequires mainSpec) && null (M.specEnsures mainSpec)) = Left "a contract on the program itself"
    -- (two modules may each define a function of one source name: their
    -- definitions are told apart by their full names, the targets; a name
    -- defined again in one module is the target with a #n after it)
    | length redefinable /= length (nub redefinable) = Left "two functions with one name"
    | any (\name -> Map.member name (fst stdLibValCtx)) names = Left "a function named like a builtin"
    | length targets /= length (nub targets) = Left "two definitions of one function"
    | any (\name -> name `notElem` targets && not (isInstanceName name)) [name | name <- Map.keys (M.progFunctions program), not ("builtin::" `isPrefixOf` name)] = Left "a function with no definition"
    | any (\(_, called) -> Map.notMember called (M.progFunctions program)) functionCalls = Left "a definition of a function that is not there"
    | any (\(name, fn) -> name /= M.fnName fn) (Map.toList (M.progFunctions program)) = Left "a function filed under another name"
    | otherwise = do
        let functions = M.progFunctions program
            invariants = M.progInvariants program
            types = M.progTypes program
        rules' <- maybe (Left "an axiom or proof rule") Right (collectRules program)
        let effects = (M.readersOfInput program, inputReadersOf functions)
        conversions <- fmap (Set.toAscList . Set.fromList . concat) (traverse fnConversions allFunctions)
        case indirectCycle functions (M.progMain program) conversions of
            Just name -> Left ("potential recursion through a function value in " ++ name)
            Nothing -> Right ()
        witnesses <- traverse (\(index, coercion) -> case coercion of
            BoxedConversion name _ _ _ | Just fn <- Map.lookup name functions, mayDivergeFn fn ->
                Left "a boxed closure cannot use a potentially diverging callable"
            _ -> maybe (Left ("an unsupported function conversion: " ++ show (conversionName coercion))) Right
                (conversionWitness (M.progStorage program) types functions index coercion)) (zip [1 ..] conversions)
        -- Bounded bodies and their check functions are validated generically, not again in every copy.
        let checkedFns = [fn | fn <- Map.elems functions, not (externFunction fn), not ("builtin::" `isPrefixOf` M.fnName fn), validated fn]
        pure (functions, invariants, types, rules', effects, checkedFns, witnesses)
  where
    allFunctions = M.progMain program : Map.elems (M.progFunctions program)
    declaredTypes = [(M.fnName f, ty) | f <- allFunctions, ty <- map M.localType (Map.elems (M.fnLocals f)) ++ maybe [] pure (M.fnReturns f)]
        ++ [(name, ty) | (name, decl) <- Map.toList (M.progTypes program), ty <- case decl of
                M.StructDecl fields -> map snd fields
                M.EnumDecl variants -> map snd (concatMap snd variants)]
    validAnnotation ty = case ty of
        TFnContract args result c -> isJust (fnContractSpec (M.progStorage program) args result c) && all validAnnotation (result : args)
        TFn args result -> all validAnnotation (result : args)
        TBoxedClosure _ signature -> isJust (fnValueSignature (M.progStorage program) (M.progTypes program) signature) && validAnnotation signature
        TNamed _ args -> all validAnnotation [t | ArgType t <- args]
        TArrayOf t _ -> validAnnotation t
        TForall _ _ t -> validAnnotation t
        TRef t -> validAnnotation t
        TMutRef t -> validAnnotation t
        TBlock t -> validAnnotation t
        TAddr t -> validAnnotation t
        TUninit t -> validAnnotation t
        _ -> True
    externFunction fn = "extern " `isPrefixOf` M.fnName fn
    -- (a function with bounds is checked once, generically, and its copies are not; a trait's stub is the trait's contract,
    -- which the trait's impls are checked against, and is not checked itself)
    validated fn
        | isStubName (M.fnName fn) = False
        | Map.member coveredKey (M.specEnv (M.fnSpec fn)) = False
        | otherwise = physical || null (M.fnTypeParams fn) || isJust (parseImplCheckName (M.fnName fn)) || Map.member genericKey (M.specEnv (M.fnSpec fn))
    unsupportedFunction fn = any (unsupportedType . M.localType) (Map.elems (M.fnLocals fn)) || maybe False unsupportedType (M.fnReturns fn)
    unsupportedDecl (M.StructDecl fields) = any (unsupportedType . snd) fields
    unsupportedDecl (M.EnumDecl variants) = any (any (unsupportedType . snd) . snd) variants
    storage = M.progStorage program
    unsupportedType t = case t of
        TWord{} -> False
        TAddr{} -> False
        TBlock{} -> False
        TArrayOf element _ -> unsupportedType element
        TNamed _ args | Just element <- listElement storage t <|> boxContent storage t, length args == 1 -> unsupportedType element
        TFn args result -> any unsupportedType args || unsupportedType result
        TForall _ _ element -> unsupportedType element
        TUninit element -> unsupportedType element
        _ -> False
    isEnum M.EnumDecl{} = True
    isEnum _ = False
    mainSpec = M.fnSpec (M.progMain program)
    definitions = [(isMain, blockId, name, source, top) | (isMain, fn) <- (True, M.progMain program) : [(False, f) | f <- Map.elems (M.progFunctions program)],
        (blockId, block') <- Map.toList (M.fnBlocks fn), M.Ghost _ (M.GhostFunction name source top) <- M.blockStatements block']
    names = [source | (_, _, _, source, _) <- definitions]
    redefinable = [takeWhile (/= '#') name | (_, _, name, _, _) <- definitions]
    targets = [name | (_, _, name, _, _) <- definitions]
    -- The copies monomorphisation made (MirMono's instance names): they
    -- have no definition marker of their own, and are defined by the
    -- template's.
    instanceNames = [name | name <- Map.keys (M.progFunctions program), isInstanceName name]
    instanceBases = mapMaybe instanceBase instanceNames
    instanceBase name = case [take i name | (i, '<') <- zip [0 ..] name, balancedSuffix (drop i name)] of
        base : _ -> Just base
        [] -> Nothing
    isInstanceName name = or [balancedSuffix (drop i name) | (i, '<') <- zip [0 ..] name]
    balancedSuffix suffix = go suffix (0 :: Int)
      where
        go [] depth = depth == 0
        go ('<' : rest) depth = go rest (depth + 1)
        go ('>' : rest) depth = depth > 0 && go rest (depth - 1)
        go (_ : rest) depth = go rest depth
    definitionOrder = Map.fromList (zip targets [0 :: Int ..])
    functionCalls = [(name, called) | (name, fn) <- Map.toList (M.progFunctions program),
        block' <- Map.elems (M.fnBlocks fn), M.Call (M.Const (M.CFn called)) _ _ _ <- [M.blockTerminator block']]
    invalidCall (caller, called) = case (Map.lookup caller definitionOrder, Map.lookup called definitionOrder) of
        (Just callerIndex, Just calledIndex) -> calledIndex >= callerIndex
        _ -> True

-- The function a field read is: a Box has the value of what it holds, so
-- its own storage (its address and its block) is a function of its own, and
-- a field of the payload with the same name says nothing of it
fieldKey :: Build -> Maybe Name -> Variable -> String
fieldKey b (Just owner) field
    | not (buildPhysical b), baseNameOf owner == storageBox (buildStorage b) && field `elem` ["addr", "blk"] = "field:Box." ++ field
fieldKey _ _ field = "field:" ++ field

-- The bridge models source containers; their canonical native layouts are not proof facts.
sourceContainerView :: M.Program -> M.Program
sourceContainerView program = program
    { M.progTypes = Map.filterWithKey keep (M.progTypes program)
    , M.progGenerics = Map.filterWithKey keep (M.progGenerics program)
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

-- The data for the native validator names the HashMap of an entry state's locals as its driver reads it (localsMap); the
-- interpreted validator holds a value of std's HashMap itself
checkerNames :: MirValue -> MirValue
checkerNames (MData "ExecutionState" fields) = MData "ExecutionState" [(f, if f == "locals" then checkerLocals v else v) | (f, v) <- fields]
  where
    checkerLocals (MData "HashMap" [("buckets", MList buckets), count]) =
        MData (stdName "map" "HashMap") [("buckets", MList (map checkerBucket buckets)), count]
    checkerLocals other = other
    checkerBucket (MList entries) = MList (map checkerEntry entries)
    checkerBucket other = other
    checkerEntry (MData "Entry" entry) = MData (stdName "map" "Entry") entry
    checkerEntry other = other
checkerNames other = other

-- The first argument is the validated lib/validation/validation.tersus program. The
-- verdict says whether every obligation was proved, which one was not, or
-- what part of the MIR is outside this bridge's current subset (including
-- most loop shapes and function calls).
validateMirSubset :: M.Program -> M.Program -> Result Verdict String
validateMirSubset checker program = verifyProgram program `bindResult` \_ -> case encode program of
    Left what -> Ok (Unmodeled what)
    Right functions -> checkFunctions functions
  where
    checkFunctions [] = Ok Proved
    checkFunctions ((name, (blocks, initial, entry)) : rest) = runNamedFunction checker "validateExecution" [blocks, MInt entry, checkerNames initial] `bindResult` \result -> case result of
        Just (MData "ExecutionFlowResult" fields) -> case (lookup "status" fields, lookup "block" fields, lookup "step" fields) of
            (Just (MInt 0), _, _) -> checkFunctions rest
            (Just (MInt 1), Just (MInt b), Just (MInt i)) -> Ok (Unproved (name ++ ", block " ++ show b ++ ", step " ++ show i))
            (Just (MInt 2), Just (MInt b), _) -> Ok (Unmodeled ("an operation in " ++ name ++ ", block " ++ show b))
            (Just (MInt 3), _, _) -> Ok (Unmodeled ("the control flow of " ++ name))
            (Just (MInt _), Just (MInt b), _) -> Ok (Unmodeled ("a loop of " ++ name ++ " at block " ++ show b))
            _ -> Error "Tersus validator returned an invalid status"
        _ -> Error "Tersus validator returned an invalid result"

-- What the validator said of a program: every obligation proved, one not proved (where), or a part of the program the
-- bridge or the validator does not model (what)
data Verdict = Proved | Unproved String | Unmodeled String

-- A verdict as a yes, a no, or no answer
verdictProved :: Verdict -> Maybe Bool
verdictProved verdict = case verdict of
    Proved -> Just True
    Unproved _ -> Just False
    Unmodeled _ -> Nothing

-- The validator written in Tersus, lowered once without passing through any
-- validator (it is the bootstrap: the Tersus validator's own test in
-- TestPipeline checks that it accepts its own MIR). Every program that is
-- validated is validated by this program and nothing else.
checkerProgram :: Result M.Program String
checkerProgram = toolProgram validationEntry `bindResult` eraseGhosts

-- Validate a program with the Tersus validator. A program the bridge does not
-- model is refused, not waved through: there is no other validator to fall
-- back to.
validateByTersus :: M.Program -> Result () String
validateByTersus program = checkerProgram `bindResult` \checker -> validateMirSubset checker program `bindResult` \verdict -> case verdict of
    Proved -> Ok ()
    Unproved place -> Error ("Could not prove: an obligation could not be proved by the Tersus validator (in " ++ place ++ ")")
    Unmodeled what -> Error ("the program uses a feature the Tersus validator does not model yet: " ++ what)
