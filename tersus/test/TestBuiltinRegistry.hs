module TestBuiltinRegistry (testBuiltinRegistry) where

import Data.List (sort)
import qualified Data.Map as Map

import BuiltinRegistry
import StdLib (builtinFunct)
import StdLibDefs (stdLibCtx)
import Types
import Syntax
import TestHarness

-- One representative of every BuiltinFunct constructor. A new constructor needs a representative
-- here, a BuiltinKind and exactly one registry entry, or these tests fail.
representatives :: [BuiltinFunct]
representatives =
    [ Size, First, Last, Get, Push, Pop, Set, Plus, Minus, Times, Div, Mod
    , NewArray, ArrayFrom, ArrayFromList, NewBoxedArray, NewEmptyArray
    , WriteByte, WriteError, ReadByte, ArgCount, ArgByte, PathByte, FileLoad, FileByte, StoreByte, FileStore
    , BytesFrom, Unsize, NewBox, UnBox, CloneOf
    , BorrowOf, BorrowMutOf, DerefOf, OldOf
    , AddrNull, AddrOffset, AddrCast, AddrToInt, AddrFromInt, AddrAlloc, AddrGet, AddrWrite, AddrTake
    , AddrDropValue, AddrDropRange, AddrResize, AddrFree, AllocPair, TakePair, ResizePair, SplitPair
    , BlockNew, BlockTaken, BlockResized, BlockSplitLo, BlockSplitHi, BlockJoin, BlockAssume, BlockAssumeShared, BlockCast
    , BlockBase, BlockCap, BlockFilled, BlockContents, BlockOrigin, BlockStart, BlockExtent, BlockCount
    , UninitEmpty, UninitNew, UninitGet, UninitTake, UninitDiscard, UninitFilled, UninitAt
    , ToWord True 8, FromWord True 8, Replace, Rel Eq, And, Or, Not, Within
    , BitAnd, BitOr, BitXor, Shl, Lshr
    , Syscall0, Syscall1, Syscall2, Syscall3, Syscall4, Syscall5, Syscall6
    , RuntimeState, RawLoadInt, RawStoreInt, RawLoadByte, RawStoreByte
    , Ctor "Thing" [] ["x"], Field Nothing "x", Is "Thing", Project "Thing" "x", Cast "Thing"
    ]

testBuiltinRegistry :: Test
testBuiltinRegistry =
    TestList
        "testBuiltinRegistry"
        [ testCase "every constructor has exactly one registry entry" $
            testAssertEq (sort (map builtinKind representatives)) allBuiltinKinds
        , testCase "the registry has exactly one entry per kind" $
            testAssertEq (sort (map entryKind builtinRegistry)) allBuiltinKinds
        , testCase "every registry instance belongs to its entry" $
            testAssertTrue
                (all (\entry -> all (\b -> builtinKind b == entryKind entry) (entryInstances entry)) builtinRegistry)
        , testCase "every builtin value carries its own constructor" $
            testAssertTrue (all carries representatives)
        , testCase "parsed contracts give the registry parameter names" $
            testAssertTrue (all parsedParams representatives)
        , testCase "the standard context is the registry StdName bindings" $
            testAssertEq (Map.keys stdLibCtx) (sort (map fst stdBindings))
        , testCase "the standard context values are the registry builtins" $
            testAssertTrue (all (\(name, b) -> Map.lookup name stdLibCtx == Just (builtinFunct b)) stdBindings)
        , testCase "only the declaration-builtins have a dynamic signature" $
            testAssertEq
                (sort [builtinKind b | b <- representatives, signatureScheme b == SigDynamic])
                (sort [KCtor, KField, KIs, KProject, KCast])
        , testCase "readsWorld agrees with the registry" $
            testAssertTrue (all (\b -> readsWorld b == entryReadsWorld (entryFor b)) representatives)
        , testCase "ghostBuiltin agrees with the registry" $
            testAssertTrue (all (\b -> ghostBuiltin b == entryGhost (entryFor b)) representatives)
        , testCase "migrated byte/word APIs have no stdlib catalogue, StdName, or PointerName entries (REQ-005 deletion audit)" $
            testAssertTrue
                ( all (\n -> lookup n stdBindings == Nothing) ["toByte", "toInt"]
                    && all (\n -> lookup n builtinDecls == Nothing) ["toByte", "toInt"]
                    && all (\n -> pointerBuiltinByName n == Nothing) ["I8::from", "I16::from", "I32::from", "U16::from", "U32::from", "Byte::from"]
                )
        , testCase "machine intrinsics have real typed signatures, no stdlib placeholders, and no StdName bindings (REQ-006)" $
            testAssertTrue
                ( not (null machineIntrinsics)
                    && all (\e -> all (\(ns, _, _) -> ns /= StdName) (entrySurface e)) machineIntrinsics
                    && all (\e -> all (\b -> case contractSpec b of ParsedContract _ -> False; _ -> True) (entryInstances e)) machineIntrinsics
                    && all (\e -> all (\b -> signatureScheme b /= SigDynamic) (entryInstances e)) machineIntrinsics
                )
        , testCase "narrow/widen machine intrinsics cover all six word types via IntrinsicName" $
            let expectedNarrow =
                    [ ("intrinsic::narrowU8", ToWord False 8)
                    , ("intrinsic::narrowI8", ToWord True 8)
                    , ("intrinsic::narrowI16", ToWord True 16)
                    , ("intrinsic::narrowI32", ToWord True 32)
                    , ("intrinsic::narrowU16", ToWord False 16)
                    , ("intrinsic::narrowU32", ToWord False 32)
                    ]
                expectedWiden =
                    [ ("intrinsic::widenU8", FromWord False 8)
                    , ("intrinsic::widenI8", FromWord True 8)
                    , ("intrinsic::widenI16", FromWord True 16)
                    , ("intrinsic::widenI32", FromWord True 32)
                    , ("intrinsic::widenU16", FromWord False 16)
                    , ("intrinsic::widenU32", FromWord False 32)
                    ]
             in testAssertTrue
                    ( all (\(n, b) -> intrinsicBuiltinByName n == Just b && entryRole (entryFor b) == MachineIntrinsic && entryEffect (entryFor b) == EffectPure) (expectedNarrow ++ expectedWiden)
                        && entryInstances (entryFor (ToWord False 8)) == map snd expectedNarrow
                        && entryInstances (entryFor (FromWord False 8)) == map snd expectedWiden
                    )
        , testCase "Phase 6 machine and kernel ABI intrinsics are typed MachineIntrinsics with explicit effects" $
            let pureBits =
                    [ ("intrinsic::bitAnd", BitAnd)
                    , ("intrinsic::bitOr", BitOr)
                    , ("intrinsic::bitXor", BitXor)
                    , ("intrinsic::shl", Shl)
                    , ("intrinsic::lshr", Lshr)
                    ]
                worldSys =
                    [ ("intrinsic::syscall0", Syscall0)
                    , ("intrinsic::syscall1", Syscall1)
                    , ("intrinsic::syscall2", Syscall2)
                    , ("intrinsic::syscall3", Syscall3)
                    , ("intrinsic::syscall4", Syscall4)
                    , ("intrinsic::syscall5", Syscall5)
                    , ("intrinsic::syscall6", Syscall6)
                    , ("intrinsic::runtimeState", RuntimeState)
                    , ("intrinsic::rawLoadInt", RawLoadInt)
                    , ("intrinsic::rawStoreInt", RawStoreInt)
                    , ("intrinsic::rawLoadByte", RawLoadByte)
                    , ("intrinsic::rawStoreByte", RawStoreByte)
                    ]
             in testAssertTrue
                    ( all (\(n, b) -> intrinsicBuiltinByName n == Just b && entryRole (entryFor b) == MachineIntrinsic && entryEffect (entryFor b) == EffectPure) pureBits
                        && all (\(n, b) -> intrinsicBuiltinByName n == Just b && entryRole (entryFor b) == MachineIntrinsic && entryEffect (entryFor b) == EffectReadsWorld) worldSys
                    )
        ]
  where
    carries b = case builtinFunct b of
        VFunct _ _ _ (BuiltinFunct b') _ -> b' == b
        _ -> False
    parsedParams b = case contractSpec b of
        ParsedContract _ -> case builtinFunct b of
            VFunct paramNames _ _ _ _ -> paramNames == entryParams (entryFor b) b
            _ -> False
        _ -> True
