module Freestanding
    ( NativeTarget (..)
    , hostTarget
    , requireFreestandingTarget
    , freestandingRuntimeIr
    , freestandingRuntimeIrWith
    , buildFreestanding
    , buildFreestandingFor
    , runFreestanding
    , auditFreestandingBinary
    ) where

import Data.List (isInfixOf, isPrefixOf)

import Bootstrap (cachedEmitter)
import Compile (lowerSourceNoPrelude)
import MirHousekeeping (emitFusedWith)
import Native
    ( NativeTarget (..)
    , auditFreestandingBinary
    , buildFreestanding
    , buildFreestandingFor
    , hostTarget
    , requireFreestandingTarget
    , runFreestanding
    )
import Pipeline (prepareForNative)
import Utils (Result (..), bindResult)

-- Driver referencing every runtime entry point in std::sys::runtime so MIR pruning retains the
-- complete pure-Tersus runtime core without List, Box, or String.
runtimeDriverSource :: String
runtimeDriverSource =
    unlines
        [ "import std::sys::io { rtInitArgs };"
        , "import std::sys::runtime {"
        , "    rtEntryStart, rtSetCheckedMode, rtEntryFinishNoExit, rtEntryFinish, rtSymOverflow,"
        , "    rtSymWriteByte, rtSymWriteError, rtSymReadByte,"
        , "    rtSymArgCount, rtSymArgByte,"
        , "    rtSymPathByte, rtSymFileLoad, rtSymFileByte, rtSymStoreByte, rtSymFileStore,"
        , "    rtSymBoxNew, rtSymBoxFree,"
        , "    rtSymAddrAlloc, rtSymAddrResize, rtSymAddrFree,"
        , "    rtSymMemCopy, rtSymMemSet"
        , "};"
        , "x = 0;"
        , "if x = 1 { d = rtEntryStart(0, 0); };"
        , "if x = 2 { d = rtSetCheckedMode(0); };"
        , "if x = 3 { d = rtEntryFinishNoExit(); };"
        , "if x = 4 { d = rtEntryFinish(0); };"
        , "if x = 5 { d = rtInitArgs(0, 0); };"
        , "if x = 6 { d = rtSymOverflow(); };"
        , "if x = 7 { d = rtSymWriteByte(0); };"
        , "if x = 8 { d = rtSymWriteError(0); };"
        , "if x = 9 { d = rtSymReadByte(); };"
        , "if x = 10 { d = rtSymArgCount(); };"
        , "if x = 11 { d = rtSymArgByte(0, 0); };"
        , "if x = 12 { d = rtSymPathByte(0); };"
        , "if x = 13 { d = rtSymFileLoad(); };"
        , "if x = 14 { d = rtSymFileByte(0); };"
        , "if x = 15 { d = rtSymStoreByte(0); };"
        , "if x = 16 { d = rtSymFileStore(); };"
        , "if x = 17 { d = rtSymBoxNew(1); };"
        , "if x = 18 { d = rtSymBoxFree(0); };"
        , "if x = 19 { d = rtSymAddrAlloc(1, 1); };"
        , "if x = 20 { d = rtSymAddrResize(0, 1, 1); };"
        , "if x = 21 { d = rtSymAddrFree(0); };"
        , "if x = 22 { d = rtSymMemCopy(0, 0, 0); };"
        , "if x = 23 { d = rtSymMemSet(0, 0, 0); };"
        , "return 0;"
        ]

-- Emit the unified pure-Tersus runtime core LLVM IR (shared by fast, checked, and extern-FFI
-- entry shims). Used by runtime-seed and testFreestanding to verify byte-for-byte fixpoint.
freestandingRuntimeIr :: IO (Result String String)
freestandingRuntimeIr = freestandingRuntimeIrWith cachedEmitter

freestandingRuntimeIrWith :: IO (Result FilePath String) -> IO (Result String String)
freestandingRuntimeIrWith getEmitter = case lowerSourceNoPrelude True True runtimeDriverSource `bindResult` prepareForNative of
    Error e -> pure (Error ("Freestanding runtime lowering failed: " ++ e))
    Ok lowered -> do
        emitted <- emitFusedWith getEmitter lowered
        pure $ case emitted of
            Error e -> Error ("Freestanding runtime emission failed: " ++ e)
            Ok ir -> Ok (assembleRuntimeCoreIr ir)

assembleRuntimeCoreIr :: String -> String
assembleRuntimeCoreIr emittedIr =
    let bodyLines = dropDeclarationsAndEntry (lines emittedIr)
        internalized = map internalizeDefine bodyLines
     in unlines (internalized ++ [""] ++ runtimeAbiLines)

dropDeclarationsAndEntry :: [String] -> [String]
dropDeclarationsAndEntry = go False
  where
    go _ [] = []
    go True (l : ls)
        | l == "}" = go False ls
        | otherwise = go True ls
    go False (l : ls)
        | "define i32 @main(" `isPrefixOf` l || "define i64 @tersus_main(" `isPrefixOf` l || "define void @tersus_main(" `isPrefixOf` l =
            go True ls
        | "declare " `isPrefixOf` l && "@tersus_" `isInfixOf` l =
            go False ls
        | otherwise = l : go False ls

internalizeDefine :: String -> String
internalizeDefine line
    | "define internal " `isPrefixOf` line = line
    | "define " `isPrefixOf` line = "define internal " ++ drop 7 line
    | otherwise = line

runtimeAbiLines :: [String]
runtimeAbiLines =
    [ "declare i32 @main(i32, ptr)"
    , ""
    , "define void @tersus_freestanding_start(i64 %sp, i64 %checked) noreturn {"
    , "entry:"
    , "    %d0 = call i64 @\"fn.std$sys$runtime$rtEntryStart\"(i64 %sp, i64 %checked)"
    , "    %rc32 = call i32 @main(i32 0, ptr null)"
    , "    %rc = sext i32 %rc32 to i64"
    , "    %d1 = call i64 @\"fn.std$sys$runtime$rtEntryFinish\"(i64 %rc)"
    , "    unreachable"
    , "}"
    , ""
    , "define void @tersus_hosted_ctor(i64 %checked) {"
    , "entry:"
    , "    %d = call i64 @\"fn.std$sys$runtime$rtSetCheckedMode\"(i64 %checked)"
    , "    ret void"
    , "}"
    , ""
    , "define void @tersus_hosted_dtor() {"
    , "entry:"
    , "    %d = call i64 @\"fn.std$sys$runtime$rtEntryFinishNoExit\"()"
    , "    ret void"
    , "}"
    , ""
    , "define void @tersus_init(i32 %argc, ptr %argv) {"
    , "entry:"
    , "    %has_argv = icmp ne ptr %argv, null"
    , "    br i1 %has_argv, label %init, label %done"
    , "init:"
    , "    %c = sext i32 %argc to i64"
    , "    %a = ptrtoint ptr %argv to i64"
    , "    %d = call i64 @\"fn.std$sys$io$rtInitArgs\"(i64 %c, i64 %a)"
    , "    br label %done"
    , "done:"
    , "    ret void"
    , "}"
    , ""
    , "define void @tersus_overflow() noreturn {"
    , "entry:"
    , "    %d = call i64 @\"fn.std$sys$runtime$rtSymOverflow\"()"
    , "    unreachable"
    , "}"
    , ""
    , "define i64 @tersus_writeByte(i64 %b) {"
    , "    %r = call i64 @\"fn.std$sys$runtime$rtSymWriteByte\"(i64 %b)"
    , "    ret i64 %r"
    , "}"
    , ""
    , "define i64 @tersus_writeError(i64 %b) {"
    , "    %r = call i64 @\"fn.std$sys$runtime$rtSymWriteError\"(i64 %b)"
    , "    ret i64 %r"
    , "}"
    , ""
    , "define i64 @tersus_readByte() {"
    , "    %r = call i64 @\"fn.std$sys$runtime$rtSymReadByte\"()"
    , "    ret i64 %r"
    , "}"
    , ""
    , "define i64 @tersus_argCount() {"
    , "    %r = call i64 @\"fn.std$sys$runtime$rtSymArgCount\"()"
    , "    ret i64 %r"
    , "}"
    , ""
    , "define i64 @tersus_argByte(i64 %i, i64 %j) {"
    , "    %r = call i64 @\"fn.std$sys$runtime$rtSymArgByte\"(i64 %i, i64 %j)"
    , "    ret i64 %r"
    , "}"
    , ""
    , "define i64 @tersus_pathByte(i64 %b) {"
    , "    %r = call i64 @\"fn.std$sys$runtime$rtSymPathByte\"(i64 %b)"
    , "    ret i64 %r"
    , "}"
    , ""
    , "define i64 @tersus_fileLoad() {"
    , "    %r = call i64 @\"fn.std$sys$runtime$rtSymFileLoad\"()"
    , "    ret i64 %r"
    , "}"
    , ""
    , "define i64 @tersus_fileByte(i64 %i) {"
    , "    %r = call i64 @\"fn.std$sys$runtime$rtSymFileByte\"(i64 %i)"
    , "    ret i64 %r"
    , "}"
    , ""
    , "define i64 @tersus_storeByte(i64 %b) {"
    , "    %r = call i64 @\"fn.std$sys$runtime$rtSymStoreByte\"(i64 %b)"
    , "    ret i64 %r"
    , "}"
    , ""
    , "define i64 @tersus_fileStore() {"
    , "    %r = call i64 @\"fn.std$sys$runtime$rtSymFileStore\"()"
    , "    ret i64 %r"
    , "}"
    , ""
    , "define ptr @tersus_box_new(i64 %bytes) {"
    , "    %a = call i64 @\"fn.std$sys$runtime$rtSymBoxNew\"(i64 %bytes)"
    , "    %p = inttoptr i64 %a to ptr"
    , "    ret ptr %p"
    , "}"
    , ""
    , "define void @tersus_box_free(ptr %p) {"
    , "    %a = ptrtoint ptr %p to i64"
    , "    %d = call i64 @\"fn.std$sys$runtime$rtSymBoxFree\"(i64 %a)"
    , "    ret void"
    , "}"
    , ""
    , "define i64 @tersus_addr_alloc(i64 %count, i64 %bytes) {"
    , "    %r = call i64 @\"fn.std$sys$runtime$rtSymAddrAlloc\"(i64 %count, i64 %bytes)"
    , "    ret i64 %r"
    , "}"
    , ""
    , "define i64 @tersus_addr_resize(i64 %addr, i64 %count, i64 %bytes) {"
    , "    %r = call i64 @\"fn.std$sys$runtime$rtSymAddrResize\"(i64 %addr, i64 %count, i64 %bytes)"
    , "    ret i64 %r"
    , "}"
    , ""
    , "define void @tersus_addr_free(i64 %addr) {"
    , "    %d = call i64 @\"fn.std$sys$runtime$rtSymAddrFree\"(i64 %addr)"
    , "    ret void"
    , "}"
    , ""
    , "define ptr @tersus_memcopy_impl(ptr %dst, ptr %src, i64 %n) nobuiltin {"
    , "    %da = ptrtoint ptr %dst to i64"
    , "    %sa = ptrtoint ptr %src to i64"
    , "    %d = call i64 @\"fn.std$sys$runtime$rtSymMemCopy\"(i64 %da, i64 %sa, i64 %n)"
    , "    ret ptr %dst"
    , "}"
    , ""
    , "define ptr @tersus_memset_impl(ptr %dst, i32 %c, i64 %n) nobuiltin {"
    , "    %da = ptrtoint ptr %dst to i64"
    , "    %ci = sext i32 %c to i64"
    , "    %d = call i64 @\"fn.std$sys$runtime$rtSymMemSet\"(i64 %da, i64 %ci, i64 %n)"
    , "    ret ptr %dst"
    , "}"
    ]
