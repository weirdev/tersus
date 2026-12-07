{-# LANGUAGE PatternSynonyms #-}

module MirMonoOracle
    ( monomorphize
    , monomorphizeForValidation
    , namedTypesByName
    , instantiate
    , redirect
    ) where

import Data.List (intercalate)
import Data.Maybe (fromMaybe)
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)

import Mir
import Pretty (renderType)
import qualified Syntax as S
import Types (Arg (..), BuiltinFunct (Cast, Ctor, Is, Project), Name, OwnershipFacts (..), Size (..), Type (..), Variable, boxedTypeKey, containsBoxedClosure, instanceName, mentionsParameter, substitute)

-- A function with type parameters (`fn first<T>(a: &List<T>) -> T`) is made the same way, a copy for each list of types. A call does not
-- say them: they are what the types of the arguments and of the local that gets the result make the types of the parameters and of the
-- result (`first` of a `List<Int>` that gives an `Int` is `first<Int>`), and one that nothing decides is an `Int`.
--
-- A function with size parameters (`fn dot<n>(a: Array<Int, n>, ...)`) is validated once, with each size a parameter it can reason
-- about, and its callers give the sizes as its last arguments. Native code holds an array inline, so it needs the size of every
-- array when it is made: this makes a copy of the function for each list of sizes it is called with (`dot<3>`), with the size
-- parameters replaced by the constants. A call gives a constant, or a size parameter of the function that calls, which the copy of
-- that one has replaced, so the copies there are to make are those that the program reaches, and there are finitely many (a size is
-- never worked out from others). A program with no function of the kind is returned as it is.
-- The copies a call decides, with contracts and ghost statements kept for validation.
monomorphize :: Program -> Program
monomorphize = monoWith unspecifiedFunction completeErasedInstances

monomorphizeForValidation :: Program -> Program
monomorphizeForValidation = monoWith id completeInstances

unspecifiedFunction :: Function -> Function
unspecifiedFunction f = f{fnSpec = emptySpec, fnBlocks = Map.map (\(BasicBlock stmts term) -> BasicBlock [s | s <- stmts, not (isGhost s)] term) (fnBlocks f)}
  where
    isGhost s = case s of
        Ghost _ _ -> True
        _ -> False

-- (native code is given its structs without their permissions, which the
-- validator reads)
monoWith :: (Function -> Function) -> (Program -> Program) -> Program -> Program
monoWith finish completeTypes program
    | not (any generic (Map.elems (progFunctions program))) = program
    | otherwise =
        withInstances
            program
                { progFunctions = Map.fromList [(fnName f, f) | f <- map finish (plain' ++ Map.elems instances)]
                , progMain = finish main'
                , progOwnership = ownership
                }
  where
    -- (the structs with sizes that the copies mention are declared, and those that only a function with sizes mentioned, whose sizes
    -- were names, are not there any more; the validator is given every instance its proofs may name)
    withInstances p =
        let complete = completeTypes p
         in complete{progTypes = Map.filterWithKey (\name _ -> not (symbolic name)) (progTypes complete)}
    symbolic name = maybe False mentionsParameter (Map.lookup name namedTypes)
    -- (once: it is made of every local of every function, and every type name and drop asks it)
    namedTypes = namedTypesByName program
    -- (what the validator was told names functions that are not there any more; nothing after it needs it)
    unspecified f = f{fnSpec = emptySpec, fnBlocks = Map.map (\(BasicBlock stmts term) -> BasicBlock [s | s <- stmts, not (isGhost s)] term) (fnBlocks f)}
    isGhost s = case s of
        Ghost _ _ -> True
        _ -> False
    generic f = not (null (fnSizeParams f) && null (fnTypeParams f))
    (main', mainNeeds) = redirect program (progMain program)
    redirected = [redirect program f | f <- Map.elems (progFunctions program), not (generic f)]
    plain' = map fst redirected
    -- (the drop, clone and deref of a struct with types or sizes are the copies of its checked ones for each instance of the
    -- struct that the program has: native code calls a drop where a value of that instance is freed, which no call in the
    -- program says; the instance's facts then name the copies. Without checked facts, an unchecked Drop is named for the base.)
    (instances, roleKeys) = case progOwnership program of
        Just _ -> withRoles (build program (mainNeeds ++ concatMap snd redirected) Map.empty) Map.empty (4 :: Int)
        Nothing -> (Map.mapWithKey dropName (withDrops (build program (mainNeeds ++ concatMap snd redirected) Map.empty) (4 :: Int)), Map.empty)
    withDrops done k =
        let p = withInstances program{progFunctions = Map.fromList [(fnName f, f) | f <- plain' ++ Map.elems done], progMain = main'}
            keys = [key | n <- Map.keys (progTypes p), not (symbolic n), Just key <- [dropKey n], Map.notMember key done]
         in if null keys || k <= 0 then done else withDrops (build program keys done) (k - 1)
    dropKey n = do
        base <- Just (takeWhile (/= '<') n)
        let name = "<" ++ base ++ " as Drop>::drop"
        f <- Map.lookup name (progFunctions program)
        self <- case fnParams f of
            p : _ -> Just p
            [] -> Nothing
        selfTy <- localType <$> Map.lookup self (fnLocals f)
        let bindings = match selfTy (Map.findWithDefault (TNamed n []) n namedTypes)
        tys <- mapM (`lookup` bindings) (fnTypeParams f)
        Just (name, tys, [])
    dropName (name, _, _) f
        | isDropName name, self : _ <- fnParams f, Just (TNamed base args) <- localType <$> Map.lookup self (fnLocals f) = f{fnName = "<" ++ instanceName base args ++ " as Drop>::drop"}
        | otherwise = f
    isDropName name = let suffix = " as Drop>::drop" in reverse suffix == take (length suffix) (reverse name)
    withRoles done owners k =
        let p = withInstances program{progFunctions = Map.fromList [(fnName f, f) | f <- plain' ++ Map.elems done], progMain = main'}
            held = namedTypesByName p
            found = [((n, role), key) | n <- Map.keys (progTypes p), not (symbolic n), (role, (get, _)) <- zip [0 :: Int ..] roles, Map.notMember (n, role) owners, Just key <- [roleKey held get n]]
            owners' = foldr (uncurry Map.insert) owners found
            keys = [key | (_, key) <- found, Map.notMember key done]
         in if null found || k <= 0 then (done, owners') else withRoles (build program keys done) owners' (k - 1)
    roles =
        [ (ownershipDrop, \v f -> f{ownershipDrop = v})
        , (ownershipClone, \v f -> f{ownershipClone = v})
        , (ownershipDeref, \v f -> f{ownershipDeref = v})
        ]
    -- (an instance a copy made in an earlier round holds has its type there, not in the program)
    roleKey held get n = do
        (_, name) <- factsOf program n >>= get
        f <- Map.lookup name (progFunctions program)
        if not (generic f) then Nothing else Just ()
        self <- case fnParams f of
            p : _ -> Just p
            [] -> Nothing
        selfTy <- localType <$> Map.lookup self (fnLocals f)
        let owner = Map.findWithDefault (Map.findWithDefault (TNamed n []) n namedTypes) n held
        tys <- mapM (`lookup` match selfTy owner) (fnTypeParams f)
        sizes <- mapM (`lookup` matchSizes selfTy owner) (fnSizeParams f)
        Just (name, tys, sizes)
    ownership = fmap (\facts -> Map.foldrWithKey retarget facts roleKeys) (progOwnership program)
    retarget (n, role) (name, tys, sizes) =
        let (get, set) = roles !! role
         in Map.adjust (\f -> set (fmap (\(provider, _) -> (provider, fnInstanceName name tys sizes)) (get f)) f) n

-- The copies to make, with those that the copies need
-- (the types and the sizes that a copy is for)
type Key = (Name, [Type], [Integer])

build :: Program -> [Key] -> Map Key Function -> Map Key Function
build _ [] done = done
build program (key@(name, tys, sizes) : rest) done
    | Map.member key done = build program rest done
    | otherwise = case Map.lookup name (progFunctions program) of
        Nothing -> build program rest done
        Just generic ->
            let (copy, needs) = redirect program (instantiate generic tys sizes)
             in build program (rest ++ needs) (Map.insert key copy done)

fnInstanceName :: Name -> [Type] -> [Integer] -> Name
fnInstanceName name tys sizes = name ++ "<" ++ intercalate ", " (map argumentName tys ++ map show sizes) ++ ">"

  where
    argumentName ty | containsBoxedClosure ty = boxedTypeKey ty
                    | otherwise = renderType ty

-- The function with its type and size parameters replaced by the types and the sizes
instantiate :: Function -> [Type] -> [Integer] -> Function
instantiate fn tys sizes =
    fn
        { fnName = fnInstanceName (fnName fn) tys sizes
        , fnParams = keptParams
        , fnReturns = fmap typesWithVariants (fnReturns fn)
        , fnLocals = Map.map (\d -> d{localType = typesWithVariants (localType d)}) (Map.filterWithKey (\l _ -> l `notElem` sizeLocals) (fnLocals fn))
        , fnBlocks = Map.map block (fnBlocks fn)
        , fnSizeParams = []
        , fnTypeParams = []
        , fnBorrowed = [l | l <- fnBorrowed fn, l `notElem` sizeLocals]
        , fnMutBorrowed = [l | l <- fnMutBorrowed fn, l `notElem` sizeLocals]
        , fnFrom = [l | l <- fnFrom fn, l `notElem` sizeLocals]
        , fnSpec = spec (fnSpec fn)
        }
  where
    count = length (fnSizeParams fn)
    keptParams = take (length (fnParams fn) - count) (fnParams fn)
    sizeLocals = drop (length keptParams) (fnParams fn)
    values = Map.fromList (zip sizeLocals sizes)
    pairs = zip (fnSizeParams fn) (map SizeConst sizes)
    types = substitute pairs (zip (fnTypeParams fn) tys)
    typesWithVariants = renameVariantType . types
    renameVariantType ty = case ty of
        TVariant v -> TVariant (named v)
        TArrayOf u s -> TArrayOf (renameVariantType u) s
        TAddr u -> TAddr (renameVariantType u)
        TBlock u -> TBlock (renameVariantType u)
        TUninit u -> TUninit (renameVariantType u)
        TRef u -> TRef (renameVariantType u)
        TMutRef u -> TMutRef (renameVariantType u)
        TNamed b a -> TNamed b [case x of ArgType u -> ArgType (renameVariantType u); _ -> x | x <- a]
        TFn as r -> TFn (map renameVariantType as) (renameVariantType r)
        TFnContract as r c -> TFnContract (map renameVariantType as) (renameVariantType r) c
        TBoxedClosure n sig -> TBoxedClosure n (renameVariantType sig)
        TForall ss ts u -> TForall ss ts (renameVariantType u)
        _ -> ty
    -- (the name of a struct or enum variant with parameters names them, from the types this function has)
    named name = case Map.lookup name renames of
        Just target -> target
        Nothing -> case lastColons name of
            Just i -> case Map.lookup (take i name) renames of
                Just owner' -> owner' ++ drop i name
                Nothing -> name
            Nothing -> name
      where
        lastColons = walk (0 :: Int) (0 :: Int) Nothing
        walk _ _ acc [] = acc
        walk d i acc ('<' : rest) = walk (d + 1) (i + 1) acc rest
        walk d i acc ('>' : rest) = walk (max 0 (d - 1)) (i + 1) acc rest
        walk 0 i _ (':' : ':' : rest) = walk 0 (i + 2) (Just i) rest
        walk d i acc (_ : rest) = walk d (i + 1) acc rest
        renames = Map.fromList [(instanceName b a, case types (TNamed b a) of TNamed b' a' -> instanceName b' a'; _ -> instanceName b a) | ty <- map localType (Map.elems (fnLocals fn)) ++ maybe [] (: []) (fnReturns fn), (b, a) <- namedSubs ty]
        namedSubs ty = case ty of
            TNamed b a -> (b, a) : concat [namedSubs u | ArgType u <- a]
            TArrayOf u _ -> namedSubs u
            TAddr u -> namedSubs u
            TBlock u -> namedSubs u
            TUninit u -> namedSubs u
            TRef u -> namedSubs u
            TMutRef u -> namedSubs u
            TFn as r -> concatMap namedSubs (r : as)
            TFnContract as r _ -> concatMap namedSubs (r : as)
            TBoxedClosure _ sig -> namedSubs sig
            TForall _ _ u -> namedSubs u
            _ -> []
    constant c = case c of
        CData name fields -> CData (named name) [(f, constant v) | (f, v) <- fields]
        CList cs -> CList (map constant cs)
        CArray cs -> CArray (map constant cs)
        _ -> c
    operand o = case o of
        Copy l | Just c <- Map.lookup l values -> Const (CInt c)
        Move l | Just c <- Map.lookup l values -> Const (CInt c)
        Const c -> Const (constant c)
        _ -> o
    env = Map.map operand
    block (BasicBlock stmts term) = BasicBlock (map statement stmts) (terminator term)
    renameBuiltin b = case b of
        Is n -> Is (named n)
        Cast n -> Cast (named n)
        Project n f -> Project (named n) f
        Ctor n args fs -> Ctor (named n) args fs
        _ -> b
    renameValue v = case v of
        S.VFunct ps ins outs (S.BuiltinFunct b) ex -> S.VFunct ps (map renameVal ins) (map renameVal outs) (S.BuiltinFunct (renameBuiltin b)) ex
        _ -> v
    renameProof p = case p of
        S.CTerm v -> S.CTerm (renameValue v)
        S.FApp f xs -> S.FApp (renameProof f) (map renameProof xs)
        S.Forall n gs b -> S.Forall n (map renameProof gs) (renameProof b)
        _ -> p
    renameExpr e = case e of
        S.Val v -> S.Val (renameValue v)
        S.F f xs -> S.F (renameExpr f) (map renameExpr xs)
        _ -> e
    renameRule r = case r of
        S.UserRewrite n xs -> S.UserRewrite n (map renameProof xs)
        _ -> r
    renameVal v = case v of
        S.ProofAssert p -> S.ProofAssert (renameProof p)
        S.Assume p -> S.Assume (renameProof p)
        S.AssignProofVar n e -> S.AssignProofVar n (renameExpr e)
        S.Rewrite r -> S.Rewrite (renameRule r)
        _ -> v
    renameTerm t = case t of
        S.Shrinks e -> S.Shrinks (renameExpr e)
        S.Counting e -> S.Counting (renameExpr e)
        S.Parts e -> S.Parts (renameExpr e)
        _ -> t
    renameGhost g = case g of
        GhostValidation v -> GhostValidation (renameVal v)
        _ -> g
    statement s = case s of
        Assign l rv -> Assign l (rvalue rv)
        Peek l rv -> Peek l (rvalue rv)
        AssignRef root steps rv -> AssignRef root (map refStep steps) (rvalue rv)
        Ghost e g -> Ghost (env e) (renameGhost g)
        Drop _ -> s
    terminator t = case t of
        SwitchBool o yes no -> SwitchBool (operand o) yes no
        Call callee args dest next -> Call (operand callee) (map operand args) dest next
        _ -> t
    rvalue rv = case rv of
        Use o -> Use (operand o)
        BinaryOp op a b -> BinaryOp op (operand a) (operand b)
        ListOp op os -> ListOp op (map operand os)
        MakeList os -> MakeList (map operand os)
        MakeBox o -> MakeBox (operand o)
        PackClosure o thunk -> case operand (Const (CFn thunk)) of
            Const (CFn name) -> PackClosure (operand o) name
            _ -> PackClosure (operand o) thunk
        Unbox o -> Unbox (operand o)
        Unsize o -> Unsize (operand o)
        MakeData name fields -> MakeData (named name) [(f, operand o) | (f, o) <- fields]
        ReadField o name field -> ReadField (operand o) (named name) field
        IsVariant o name -> IsVariant (operand o) (named name)
        AsVariant o name -> AsVariant (operand o) (named name)
        CopyOf o -> CopyOf (operand o)
        Borrow root steps mutable -> Borrow root (map refStep steps) mutable
        Deref o -> Deref (operand o)
        TakeField l name field -> TakeField l (named name) field
    refStep (RefField n f) = RefField (named n) f
    refStep (RefIndex o) = RefIndex (operand o)
    spec s = s
        { specEnv = env (specEnv s)
        , specRequires = map renameVal (specRequires s)
        , specEnsures = map renameVal (specEnsures s)
        , specTermination = fmap renameTerm (specTermination s)
        , specLoops = Map.map (\l -> l{loopEnv = env (loopEnv l), loopInvariant = map renameVal (loopInvariant l), loopTermination = fmap renameTerm (loopTermination l)}) (specLoops s)
        }

-- The function with each call of a function with size parameters made a call of the copy for its sizes, and the copies that need
-- making. The sizes are the last arguments of the call, which are constants here.
redirect :: Program -> Function -> (Function, [Key])
redirect program fn = (fn{fnBlocks = Map.fromList (map fst blocks)}, concatMap snd blocks)
  where
    blocks = [((b, BasicBlock stmts term'), needs) | (b, BasicBlock stmts term) <- Map.toList (fnBlocks fn), let (term', needs) = call term]
    call term = case term of
        Call (Const (CFn callee)) args dest next
            | Just target <- Map.lookup callee (progFunctions program)
            , not (null (fnSizeParams target) && null (fnTypeParams target))
            , let (explicit, given) = splitAt (length args - length (fnSizeParams target)) args
            , Just sizes <- mapM constantSize given
            , let tys = typeArguments fn target explicit dest ->
                (Call (Const (CFn (fnInstanceName callee tys sizes))) explicit dest next, [(callee, tys, sizes)])
        _ -> (term, [])
    constantSize o = case o of
        Const (CInt c) -> Just c
        _ -> Nothing

-- The types that a call gives the type parameters of the function it calls: those that make the types of the parameters the types
-- of the arguments, and the type of the result the type of the local that gets it
typeArguments :: Function -> Function -> [Operand] -> Local -> [Type]
typeArguments caller target args dest = [fromMaybe TInt (lookup t found) | t <- fnTypeParams target]
  where
    found =
        concat [match p a | (param, arg) <- zip (fnParams target) args, Just p <- [declared param], Just a <- [argumentType arg]]
            ++ concat [match r d | Just r <- [fnReturns target], Just d <- [localType <$> Map.lookup dest (fnLocals caller)]]
    declared l = localType <$> Map.lookup l (fnLocals target)
    argumentType o = case o of
        Copy l -> localType <$> Map.lookup l (fnLocals caller)
        Move l -> localType <$> Map.lookup l (fnLocals caller)
        Const c -> constantType c
    firstKnown cs = case [t | c <- cs, Just t <- [constantType c]] of
        t : _ -> t
        [] -> TInt
    constantType c = case c of
        CInt _ -> Just TInt
        CBool _ -> Just TBool
        -- (an empty array has the shape, and the element type that nothing decides is an Int, as it is everywhere)
        CArray cs -> Just (TArrayOf (firstKnown cs) (SizeConst (toInteger (length cs))))
        CData name _ -> Just (TNamed name [])
        _ -> Nothing

-- What the type parameters of a type are, given the type it stands for
match :: Type -> Type -> [(Variable, Type)]
match pat actual = case (pat, actual) of
    (TParam name, a) -> [(name, a)]
    (TAddr p, TAddr a) -> match p a
    (TUninit p, TUninit a) -> match p a
    (TBlock p, TBlock a) -> match p a
    (TRef p, a) -> match p a
    (p, TRef a) -> match p a
    (TMutRef p, a) -> match p a
    (p, TMutRef a) -> match p a
    (TArrayOf p _, TArrayOf a _) -> match p a
    (TNamed bp ps, TNamed ba as)
        | bp == ba, length ps == length as -> concat (zipWith matchArg ps as)
    (TFn ps p, TFn as a) -> concat (zipWith match (p : ps) (a : as))
    (TBoxedClosure pm p, TBoxedClosure am a) | pm == am -> match p a
    (TFnContract ps p pc, TFnContract as a ac) | pc == ac -> concat (zipWith match (p : ps) (a : as))
    _ -> []

-- What the type parameters are, given what an instance of a struct is given
-- The sizes a type with size parameters is given in an actual type
matchSizes :: Type -> Type -> [(Variable, Integer)]
matchSizes pat actual = case (pat, actual) of
    (TRef p, a) -> matchSizes p a
    (p, TRef a) -> matchSizes p a
    (TMutRef p, a) -> matchSizes p a
    (p, TMutRef a) -> matchSizes p a
    (TArrayOf p (SizeParam n), TArrayOf a (SizeConst k)) -> (n, k) : matchSizes p a
    (TArrayOf p _, TArrayOf a _) -> matchSizes p a
    (TNamed bp ps, TNamed ba as)
        | bp == ba, length ps == length as -> concat (zipWith argSizes ps as)
    _ -> []
  where
    argSizes (ArgSize (SizeParam n)) (ArgSize (SizeConst k)) = [(n, k)]
    argSizes (ArgType p) (ArgType a) = matchSizes p a
    argSizes _ _ = []

matchArg :: Arg -> Arg -> [(Variable, Type)]
matchArg (ArgType p) (ArgType a) = match p a
matchArg _ _ = []

-- The named types a program's functions and types mention, by rendered name
namedTypesByName :: Program -> Map Name Type
namedTypesByName program = Map.fromList [(instanceName b a, TNamed b a) | ty <- allTypes, (b, a) <- subs ty]
  where
    allTypes = [localType d | f <- progMain program : Map.elems (progFunctions program), d <- Map.elems (fnLocals f)] ++ [ty | f <- progMain program : Map.elems (progFunctions program), Just ty <- [fnReturns f]] ++ [ty | StructDecl fields <- Map.elems (progTypes program), (_, ty) <- fields] ++ [ty | EnumDecl variants <- Map.elems (progTypes program), (_, fields) <- variants, (_, ty) <- fields] ++ [ty | (_, fields) <- Map.elems (progGenerics program), (_, ty) <- fields] ++ [ty | (_, variants) <- Map.elems (progGenericEnums program), (_, fields) <- variants, (_, ty) <- fields]
    subs ty = case ty of
        TNamed b a -> (b, a) : concat [subs u | ArgType u <- a]
        TArrayOf u _ -> subs u
        TAddr u -> subs u
        TBlock u -> subs u
        TUninit u -> subs u
        TRef u -> subs u
        TMutRef u -> subs u
        TFn as r -> concatMap subs (r : as)
        TFnContract as r _ -> concatMap subs (r : as)
        TBoxedClosure _ sig -> subs sig
        TForall _ _ u -> subs u
        _ -> []
