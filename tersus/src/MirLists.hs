{-# LANGUAGE ViewPatterns #-}

module MirLists
    ( lowerLists
    , lowerListsWith
    , lowerListsUsing
    , ListLoweringPlan (..)
    , planListLowering
    , finishListLowering
    , hasLists
    , ownerSourceId
    ) where

import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import System.IO.Unsafe (unsafePerformIO)

import Link (linkWithLibraries, linkWithLibrariesUsing)
import LibPackage (coreBoxStorageHelpers, coreListStorageHelpers, coreStorageHelpers, libModuleId)
import Mir
import MirPass (lowerListsRequest, programData, runLowerListsPassWith)
import PackageData (ModuleId (..))
import Seed (cachedSeed)
import Types (Arg (..), Name, Storage (..), Type (..), boxContent, listElement)
import Utils (Result (..), bindResult, mapResult)

-- Native List and Box lowering: `lib/mir/lists/` (`pass lower-lists` in the pinned emitter)
-- rewrites declarations, signatures, and bodies from logical `List<T>` / `Box<T>` operations to
-- calls on the validated `std$core$storage` helpers. This module retains only the fast `hasLists`
-- check, storage-unit selection (`planListLowering`), and post-rewrite linking (`finishListLowering`).

hasLists :: Program -> Bool
hasLists = not . null . storageModules

storageModules :: Program -> [String]
storageModules program =
    [name | name <- ["lists", "box"], name `elem` concatMap storageTypes (programTypes program) || name == "lists" && any hasListConstant functions]
  where
    functions = progMain program : Map.elems (progFunctions program)
    st = progStorage program
    storageTypes ty = case ty of
        (listElement st -> Just t) -> "lists" : storageTypes t
        (boxContent st -> Just (TArrayOf t _)) -> "lists" : storageTypes t
        (boxContent st -> Just t) -> "box" : storageTypes t
        TArrayOf t _ -> storageTypes t
        TAddr t -> storageTypes t
        TUninit t -> storageTypes t
        TRef t -> storageTypes t
        TMutRef t -> storageTypes t
        TFn args ret -> concatMap storageTypes (ret : args)
        TNamed _ args -> concat [storageTypes t | ArgType t <- args]
        _ -> []
    hasListConstant fn = or [constantList c | BasicBlock stmts term <- Map.elems (fnBlocks fn), c <- concatMap statementConstants stmts ++ terminatorConstants term]
    constantList c = case c of
        CList _ -> True
        CData _ fs -> any (constantList . snd) fs
        CArray cs -> any constantList cs
        _ -> False

programTypes :: Program -> [Type]
programTypes program =
    concat [localType d : [] | fn <- progMain program : Map.elems (progFunctions program), d <- Map.elems (fnLocals fn)]
        ++ [t | fn <- progMain program : Map.elems (progFunctions program), Just t <- [fnReturns fn]]
        ++ [t | StructDecl fields <- Map.elems (progTypes program), (_, t) <- fields]
        ++ [t | EnumDecl variants <- Map.elems (progTypes program), (_, fields) <- variants, (_, t) <- fields]
        ++ [t | (_, fields) <- Map.elems (progGenerics program), (_, t) <- fields]
        ++ [t | (_, variants) <- Map.elems (progGenericEnums program), (_, fields) <- variants, (_, t) <- fields]

statementConstants :: Statement -> [Constant]
statementConstants s = case s of
    Assign _ rv -> rvalueOperands rv
    Peek _ rv -> rvalueOperands rv
    _ -> []
  where
    rvalueOperands rv = [c | Const c <- operandsOf rv]

terminatorConstants :: Terminator -> [Constant]
terminatorConstants t = case t of
    SwitchBool o _ _ -> [c | Const c <- [o]]
    Call callee args _ _ -> [c | Const c <- callee : args]
    _ -> []

operandsOf :: Rvalue -> [Operand]
operandsOf rv = case rv of
    Use o -> [o]
    BinaryOp _ a b -> [a, b]
    ListOp _ os -> os
    MakeList os -> os
    MakeBox o -> [o]
    PackClosure o thunk -> [o, Const (CFn thunk)]
    Unbox o -> [o]
    Unsize o -> [o]
    MakeData _ fs -> map snd fs
    ReadField o _ _ -> [o]
    IsVariant o _ -> [o]
    AsVariant o _ -> [o]
    CopyOf o -> [o]
    TakeField{} -> []
    Borrow _ steps _ -> [o | RefIndex o <- steps]
    Deref o -> [o]

-- The unit of core's List and Box drops as the native storage program has them before the erasure, which the erased
-- ones are told to be by (lowerLists)
ownerSourceId :: ModuleId
ownerSourceId = ModuleId "native" (Just "storage-drops")

lowerLists :: Result [(ModuleId, Program)] String -> Program -> Result Program String
lowerLists = lowerListsWith linkWithLibraries

{-# NOINLINE lowerListsWith #-}
lowerListsWith :: ([(ModuleId, Program)] -> [(ModuleId, Program)] -> Result Program String) -> Result [(ModuleId, Program)] String -> Program -> Result Program String
lowerListsWith = lowerListsWithTool cachedSeed

lowerListsUsing :: IO (Result FilePath String) -> Result [(ModuleId, Program)] String -> Program -> Result Program String
lowerListsUsing tool = lowerListsWithTool tool (linkWithLibrariesUsing tool)

{-# NOINLINE lowerListsWithTool #-}
lowerListsWithTool :: IO (Result FilePath String) -> ([(ModuleId, Program)] -> [(ModuleId, Program)] -> Result Program String) -> Result [(ModuleId, Program)] String -> Program -> Result Program String
lowerListsWithTool tool linker library program =
    planListLowering library program `bindResult` \plan -> case plan of
        Nothing -> Ok program
        Just (ListLoweringPlan selected replaced) ->
            programData program `bindResult` \wire ->
                unsafePerformIO (runLowerListsPassWith tool (lowerListsRequest wire)) `bindResult` \nativeProg ->
                    let nativeUnit = nativeProg
                            { progFunctions = Map.withoutKeys (progFunctions nativeProg) replaced
                            , progCaptureStorage = progCaptureStorage program
                            }
                     in finishListLowering linker selected nativeUnit

data ListLoweringPlan = ListLoweringPlan
    { listStorageUnits :: [(ModuleId, Program)]
    , listReplacedOwners :: Set.Set Name
    }

planListLowering :: Result [(ModuleId, Program)] String -> Program -> Result (Maybe ListLoweringPlan) String
planListLowering library program
    | not (hasLists program) = Ok Nothing
    | otherwise = mapResult (\units -> Just (ListLoweringPlan (selected units) (ownedNames units))) library
  where
    ownerId = libModuleId "core"
    sources units = Map.unions [progFunctions unit | (modu, unit) <- units, modu == ownerSourceId]
    same units name erasedFn = case (Map.lookup name (progFunctions program), Map.lookup name (sources units)) of
        (Just own, Just original) -> body own == body original || body own == body erasedFn
        _ -> False
    body f = (fnParams f, fnReturns f, fnTypeParams f, fnSizeParams f, fnLocals f, fnBlocks f)
    wanted = storageModules program
    wantedHelpers =
        (if "lists" `elem` wanted then coreListStorageHelpers else Set.empty)
            <> (if "box" `elem` wanted then coreBoxStorageHelpers else Set.empty)
    st = progStorage program
    unusedTypes = Set.fromList [ty | (modu, ty) <- [("lists", storageList st), ("box", storageBox st)], modu `notElem` wanted]
    ownedNames units = Set.unions
        [ Set.fromList [name | (name, fn) <- Map.toList (progFunctions unit), Set.notMember name coreStorageHelpers, same units name fn]
        | (modu, unit) <- units
        , modu == ownerId
        ]
    selectCore units (modu, unit) =
        ( modu
        , unit
            { progTypes = Map.withoutKeys (progTypes unit) unusedTypes
            , progGenerics = Map.withoutKeys (progGenerics unit) unusedTypes
            , progGenericEnums = Map.withoutKeys (progGenericEnums unit) unusedTypes
            , progInvariants = Map.withoutKeys (progInvariants unit) unusedTypes
            , progFunctions = Map.filterWithKey (\n f -> Set.member n wantedHelpers || (Set.notMember n coreStorageHelpers && same units n f)) (progFunctions unit)
            }
        )
    selected units = [selectCore units pair | pair@(modu, _) <- units, modu == ownerId]

finishListLowering :: ([(ModuleId, Program)] -> [(ModuleId, Program)] -> Result Program String) -> [(ModuleId, Program)] -> Program -> Result Program String
finishListLowering linker selected lowered =
    mapResult completeErasedInstances (linker selected [(ModuleId "native" Nothing, completeErasedInstances lowered)])
