module RuntimeSource (lowerRuntimeRaw, lowerRuntimeRawWith) where

import Compile (lowerSourceUsing)
import ElaboratorTool (Loader, bootstrapLoader)
import LibPackage (LibPackage, libPackage)
import Mir (Program)
import Utils (Result)

-- The production loader needs the checked validator this program helps certify.
lowerRuntimeRaw :: Result Program String
lowerRuntimeRaw = lowerRuntimeRawWith bootstrapLoader libPackage

lowerRuntimeRawWith :: Loader -> Result LibPackage String -> Result Program String
lowerRuntimeRawWith loader libraries = lowerSourceUsing loader libraries True True runtimeDriverSource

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
