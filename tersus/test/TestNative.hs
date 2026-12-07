module TestNative
    ( testNative
    , testNativeErgonomics
    , nativeExamples
    , validatedPrograms
    , unvalidatedPrograms
    , ownRoleEntry
    , ownRoleFiles
    , ownRolePrograms
    , freshClone
    , referenceWritePrograms
    , lentPartPrograms
    , nativeMirCase
    , clangAvailable
    , runExecutableBytes
    , sameAsMir
    ) where

import Control.Concurrent (forkIO)
import Control.Concurrent.MVar (MVar, modifyMVar, newMVar, withMVar)
import Control.Exception (IOException, finally, try)
import Data.Char (isAscii)
import Data.List (isInfixOf)
import qualified Data.Map.Strict as Map
import System.Directory (createDirectoryIfMissing, doesDirectoryExist, doesFileExist, getTemporaryDirectory, listDirectory, removeDirectoryRecursive, removeFile)
import GHC.IO.Encoding (char8, getFileSystemEncoding, setFileSystemEncoding)
import System.Exit (ExitCode (..))
import System.FilePath ((</>))
import System.IO (IOMode (..), hClose, hGetContents, hPutStr, hSetEncoding, withBinaryFile)
import CacheLock (openTempFileCloexec)
import System.IO.Unsafe (unsafePerformIO)
import System.Process (CreateProcess (..), StdStream (..), proc, waitForProcess)

import Bootstrap (cachedSourceEmitter, emitWith, llvmOfOwned, tersusLlvm)
import Cli
import qualified Mir as M
import MirEval (MirValue (MInt), renderMirValue, runProgram)
import qualified Compile
import MirHousekeeping (insertOwnership, ownedWith, verifyProgram)
import MirData (writeProgram)
import Types (Type (..))
import Native (auditFreestandingBinary, buildExecutableFast, readProcessOutput, runExecutable, spawnShared, withPipeReader)
import TestParserFragments (parseStatementBlock)
import Modules (LoadResult (..))
import Pipeline
import TestErgonomics (ergonomicsPrograms, ergonomicsFunctionPrograms)
import TestHarness
import TestCopies (boxedClonePrograms, boxedArrayClonePrograms)
import Utils

-- Native code: the LLVM IR of a program, and the executable clang builds from it. The executable has to do what the
-- executor of the MIR does, so each program here is built, run, and compared with `tersus eval`: the same output, the same
-- error and the same exit status. The builds need clang, and pass without it.

testNativeErgonomics :: Test
testNativeErgonomics = TestList "testNativeErgonomics"
    ([TestCase name (sameAsMir name source) | (name, source) <- ergonomicsPrograms]
    ++ [TestCase name (sameAsUnvalidated name source) | (name, source) <- ergonomicsFunctionPrograms])

testNative :: Test
testNative =
    TestParallel
        "testNative"
        [ testNativeIr
        , TestParallel "examples" [testNativeProgram path | path <- nativeExamples]
        , TestParallel "arithmetic" [TestCase name (sameAsMir name source) | (name, source) <- arithmeticPrograms]
        , TestParallel "lists" [TestCase name (sameAsMir name source) | (name, source) <- listPrograms]
        , TestParallel "strings" [TestCase name (sameAsMir name source) | (name, source) <- stringPrograms]
        , TestParallel "bytes" [TestCase name (sameAsMir name source) | (name, source) <- bytePrograms]
        , TestParallel "files" ([TestCase name (sameAsMirFiles name files source) | (name, files, source) <- filePrograms] ++ [testUnwritableFile])
        , TestParallel "arguments" [TestCase name (sameAsMirWorld name (noWorld{worldArgs = map encodeUtf8 args}) source) | (name, args, source) <- argumentPrograms]
        , TestParallel "error" [TestCase name (sameAsMir name source) | (name, source) <- errorPrograms]
        , TestParallel "output" [TestCase name (sameAsMir name source) | (name, source) <- outputPrograms]
        , TestParallel "input" [TestCase name (sameAsMirWithInput name input source) | (name, input, source) <- inputPrograms]
        , TestParallel "arrays" [TestCase name (sameAsMir name source) | (name, source) <- arrayPrograms]
        , TestParallel "native storage" [TestCase name (sameAsMir name source) | (name, source) <- nativeStoragePrograms]
        , TestParallel "own roles" [TestCase name (sameAsMirPackage name files) | (name, files) <- ownRolePrograms]
        , TestParallel "Uninit" [TestCase name (sameAsMir name source) | (name, source) <- uninitPrograms]
        , TestParallel "constant lists" [TestCase name (sameAsMir name source) | (name, source) <- constantListPrograms]
        , TestParallel "data" [TestCase name (sameAsMir name source) | (name, source) <- dataPrograms]
        , TestParallel "a list written in Tersus" [TestCase name (sameAsMir name (vecLibrary ++ body)) | (name, body) <- vecPrograms]
        , TestParallel "methods of generic structs" [TestCase name (sameAsMir name source) | (name, source) <- genericImplPrograms]
        , TestParallel "function values" [TestCase name (sameAsMir name source) | (name, source) <- functionPrograms]
        , TestCase "typed MIR moves and drops a nested boxed capture exactly once" boxedClosureMir
        , TestParallel "boxed closures" [TestCase name (sameAsMir name source) | (name, source) <- boxedStoragePrograms]
        , TestCase "custom Clone of a callback wrapper across replacement" (boxedWrapperClone False)
        , TestCase "member Clone of a callback wrapper through a generated helper" (boxedWrapperClone True)
        , TestCase "implicit Clone of a callback wrapper refuses an owning receiver" (boxedWrapperCloneRefused False "Self" "self")
        , TestCase "member Clone of a callback wrapper refuses an owning receiver" (boxedWrapperCloneRefused True "Self" "self")
        , TestCase "implicit Clone of a callback wrapper refuses an exclusive receiver" (boxedWrapperCloneRefused False "&mut Self" "make((*self).seed)")
        , TestCase "explicit by-value Clone of a callback wrapper remains a move" $ do
            available <- clangAvailable
            if not available then pure Nothing else do
                compiled <- programFromFiles ownRoleEntry
                    [ ("app/package.tersus", "noPrelude = true;\n")
                    , (ownRoleEntry, boxedWrapperSource "Self" "self" ++ "saved = make(42).clone(); a = &saved.run; return a(saved.seed);")
                    ]
                case compiled of
                    Error e -> pure (Just e)
                    Ok program -> case ownedOfProgram program of
                        Error e -> pure (Just e)
                        Ok owned -> case testAssertEq (runProgram program) (Ok (Just (MInt 42))) of
                            Just failure -> pure (Just failure)
                            Nothing -> llvmOfOwned owned >>= \ir -> case ir of
                                Error e -> pure (Just e)
                                Ok text -> buildAndRunWith True "" [] "boxed_wrapper_byval_clone" "boxed_wrapper_byval_clone" text (ExitSuccess, "42\n", "")
        , testCase "boxed closure still has no direct Clone" $
            testAssertErrorContains "Clone::clone is called on a Closure<fn() -> Int>, which has no functions"
                (compileSource "let f: Closure<fn() -> Int> = move fn() -> Int => 42; g = clone(f); return g();")
        , testCase "boxed closure still has no derived Clone" $
            testAssertErrorContains "Clone::clone is called on a Closure<fn() -> Int>, which has no functions"
                (compileSource "struct Wrapper { run: Closure<fn() -> Int> }; impl Clone for Wrapper { }; return 0;")
        , TestParallel "function values (reference effects)" [TestCase name (sameAsUnvalidated name source) | (name, source) <- ergonomicsFunctionPrograms]
        , TestParallel "references given two places" [TestCase name (sameValueUnvalidated name source value) | (name, source, value) <- twoPlacePrograms]
        , TestParallel "ergonomics" [TestCase name (sameAsMir name source) | (name, source) <- ergonomicsPrograms]
        , TestParallel "control flow" [TestCase name (sameAsMir name source) | (name, source) <- controlPrograms]
        , TestParallel "references" [TestCase name (sameAsMir name source) | (name, source) <- referencePrograms]
        , TestParallel "boxed Clone" [TestCase name (sameAsMir name source) | (name, source, _, _) <- boxedClonePrograms]
        , TestParallel "sized boxed-array Clone" [TestCase name (sameAsMir name source) | (name, source, _) <- boxedArrayClonePrograms]
        , TestList "build" [testBuildKeepsFiles, testEveryExampleIsBuilt, testRunExecutable]
        , TestList "memory" memoryTests
        , TestParallel "stops" [TestCase name (sameAsMir name source) | (name, source) <- stopPrograms]
        , TestParallel "layout" [TestCase name (sameAsMir name source) | (name, source) <- layoutPrograms]
        , TestParallel "layout and C" [TestCase name (nativeOnly i name source expected) | (i, (name, source, expected)) <- zip [1 :: Int ..] cPrograms]
        ]

boxedClosureMir :: IO TestResult
boxedClosureMir = case (verifyProgram fixture, runProgram fixture) of
    (Error e, _) -> pure (Just e)
    (_, Error e) -> pure (Just e)
    (Ok (), Ok value) | value /= Just (MInt 42) -> pure (testAssertEq value (Just (MInt 42)))
    _ -> do
        clang <- clangAvailable
        if not clang then pure Nothing else do
            tool <- cachedSourceEmitter
            case tool of
                Error e -> pure (Just e)
                Ok emitter -> do
                    owned <- ownedWith emitter fixture
                    case owned `bindResult` (\program -> verifyProgram program `bindResult` \_ -> Ok program) of
                        Error e -> pure (Just e)
                        Ok program -> do
                            ir <- emitWith emitter (writeProgram program)
                            case ir of
                                Error e -> pure (Just e)
                                Ok text -> buildAndRunWith True "" [] "boxed_closure_mir" "boxed closure MIR" text (ExitSuccess, "42\n", "")
  where
    closure = TBoxedClosure False (TFn [TInt] TInt)
    capture = TNamed "Capture" []
    l = M.Local
    b = M.BlockId
    copy = M.Copy . l
    move = M.Move . l
    int = M.Const . M.CInt
    fn name tys args borrowed blocks = M.Function name (map l args) (Just TInt)
        (Map.fromList [(l i, M.LocalDecl ty Nothing) | (i, ty) <- (0, TInt) : tys])
        (Map.fromList [(b i, M.BasicBlock body end) | (i, body, end) <- blocks]) [] [] (map l borrowed) [] [] M.emptySpec
    nested = fn "nested" [(1, TInt), (2, TInt)] [1, 2] [1]
        [(0, [M.Assign (l 0) (M.BinaryOp M.Add (copy 1) (copy 2))], M.Return)]
    thunk = fn "thunk" [(1, capture), (2, TInt), (3, TInt)] [1, 2] [1]
        [(0, [M.Assign (l 3) (M.ReadField (copy 1) "Capture" "offset"), M.Assign (l 0) (M.BinaryOp M.Add (copy 2) (copy 3))], M.Return)]
    entry = fn "main" [(1, TInt), (2, closure), (3, TRef closure), (4, capture), (5, closure), (6, closure)] [] []
        [(0, [ M.Assign (l 1) (M.Use (int 0))
             , M.Assign (l 2) (M.PackClosure (move 1) "nested")
             , M.Assign (l 4) (M.MakeData "Capture" [("nested", move 2), ("offset", int 40)])
             , M.Assign (l 5) (M.PackClosure (move 4) "thunk")
             , M.Assign (l 6) (M.Use (move 5))
             , M.Assign (l 3) (M.Borrow (l 6) [] False)
             ], M.Call (copy 3) [int 2] (l 0) (b 1))
        ,(1, [], M.Return)]
    fixture = M.Program (Map.singleton "Capture" (M.StructDecl [("nested", closure), ("offset", TInt)]))
        (Map.fromList [("thunk", thunk), ("nested", nested)]) entry Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing

boxedStoragePrograms :: [(String, String)]
boxedStoragePrograms =
    [ ("boxed capture drops owned List and Box across reassignment and discard", "struct Payload { value: Int };\nfn fromList(xs: List<Int>) -> Closure<fn() -> Int> {\n    return move fn() -> Int => size(xs);\n};\nfn fromBox(x: Box<Payload>) -> Closure<fn() -> Int> {\n    return move fn() -> Int => x.value;\n};\nasserted = fromList([1, 2]);\nn = asserted();\nasserted = fromList([3, 4, 5]);\nunused = fromBox(Box::new(Payload { value: 1000 }));\nlast = fromBox(Box::new(Payload { value: 37 }));\nreturn n + asserted() + last();\n")
    , ("List and Box replacements drop boxed elements", "fn make(n: Int) -> Closure<fn() -> Int> { return move fn() -> Int => n; };\nlet callbacks: List<Closure<fn() -> Int>> = [make(1), make(21)];\ncallbacks = set(callbacks, 0, make(20));\nboxed = Box::new(make(9));\nboxed = Box::new(make(1));\nlast = &*boxed;\na = &get(callbacks, 0);\nb = &get(callbacks, 1);\nreturn a() + b() + last();\n")
    , ("boxed capture destroys its inline array of boxed owners", "fn make(n: Int) -> Closure<fn() -> Int> { return move fn() -> Int => n; };\nfn closeArray(values: Array<Closure<fn() -> Int>, 2>) -> Closure<fn() -> Int> {\n    return move fn() -> Int => size(values);\n};\nlet arr: Array<Closure<fn() -> Int>, 2> = Array::fromList([make(40), make(2)]);\nouter = closeArray(arr);\nreturn outer() + 40;\n")
    , ("boxed call lends an owning List on later and last use", "fn amount(xs: &List<Int>) -> Int { return size(xs); };\nlet f: Closure<fn(&List<Int>) -> Int> = amount;\nxs = [1, 2];\na = f(xs);\nb = size(xs);\nc = f(xs);\nreturn 36 + a + b + c;\n")
    , ("a boxed element view can end before its owner is replaced", "fn make(n: Int) -> Closure<fn() -> Int> { return move fn() -> Int => n; };\nlet xs: List<Closure<fn() -> Int>> = [make(40)];\npart = get(xs, 0);\na = part();\nxs = set(xs, 0, make(2));\npart2 = &get(xs, 0);\nreturn a + part2();\n")
    , ("boxed calls preserve distinct concrete generic instances", "fn echo<T>(x: T) -> T { return x; };\nstruct Wrapper<T> { item: T };\nfn one() -> Int [{ }] [{ affirm return = 1; }] { return 1; };\nfn two() -> Int [{ }] [{ affirm return = 2; }] { return 2; };\nlet f: Closure<fn() -> Int [{ }] [{ affirm return = 1; }]> = one;\nlet g: Closure<fn() -> Int [{ }] [{ affirm return = 2; }]> = two;\na = echo(Wrapper { item: f });\nb = echo(Wrapper { item: g });\naRef = &a.item;\nbRef = &b.item;\nx = aRef();\ny = bRef();\naffirm x = 1;\naffirm y = 2;\nreturn x * 40 + y;\n")
    , ("main displays and drops its opaque boxed closure", "fn make() -> Closure<fn() -> Int> {\n    xs = [21, 21];\n    return move fn() -> Int => size(xs);\n};\nreturn make();\n")
    , ("same-ABI boxed contracts get distinct printers", "struct Callbacks {\n    first: Closure<fn() -> Int [{ }] [{ affirm return = 1; }]>,\n    second: Closure<fn() -> Int [{ }] [{ affirm return = 2; }]>\n};\nfn one() -> Int [{ }] [{ affirm return = 1; }] { return 1; };\nfn two() -> Int [{ }] [{ affirm return = 2; }] { return 2; };\nreturn Callbacks { first: one, second: two };\n")
    , ("an effectful disjoint argument reborrows a named mutable boxed receiver", "fn tick(x: &mut Int) -> Int writes(x) { *x = *x + 1; return *x; };\nfn twice(f: &mut ClosureMut<fn(Int) -> Int>) -> Int { x = 0; a = f(tick(&mut x)); b = f(tick(&mut x)); return a * 10 + b; };\nn = 0;\nlet cb: ClosureMut<fn(Int) -> Int> = move fn(x: Int) -> Int { n = n + x; return n; };\nreturn twice(&mut cb) + 29;\n")
    ]

boxedWrapperClone :: Bool -> IO TestResult
boxedWrapperClone nested = do
    available <- clangAvailable
    if not available then pure Nothing else do
        prepared <- boxedWrapperCopy nested "&Self" "make(self.seed)"
        case prepared of
            Error e -> pure (Just e)
            Ok (program, owned) -> case testAssertEq (runProgram program) (Ok (Just (MInt 42))) of
                Just failure -> pure (Just failure)
                Nothing -> do
                    ir <- llvmOfOwned owned
                    case ir of
                        Error e -> pure (Just e)
                        Ok text -> buildAndRunWith True "" [] file file text (ExitSuccess, "42\n", "")
  where
    file = if nested then "boxed_wrapper_clone_nested" else "boxed_wrapper_clone"

boxedWrapperCloneRefused :: Bool -> String -> String -> IO TestResult
boxedWrapperCloneRefused nested receiver result = do
    available <- clangAvailable
    if not available then pure Nothing else do
        prepared <- boxedWrapperCopy nested receiver result
        case prepared of
            Error e -> pure (Just e)
            Ok (_, owned) -> testAssertErrorContains "an implicit Clone of a boxed-closure holder needs a matching shared receiver" <$> llvmOfOwned owned

boxedWrapperCopy :: Bool -> String -> String -> IO (Result (M.Program, M.Program) String)
boxedWrapperCopy nested receiver result = do
    compiled <- programFromFiles ownRoleEntry
        [ ("app/package.tersus", "noPrelude = true;\nClone = own::Clone;\n")
        , ("app/own/own.tersus", "trait Clone { fn clone(self: " ++ receiver ++ ") -> Self; };\n")
        , (ownRoleEntry, "import app::own { Clone };\n" ++ boxedWrapperBody receiver result ++ replacement)
        ]
    pure $ compiled `bindResult` \program -> ownedOfProgram program `bindResult` \owned ->
        if insertedCopy owned then Ok (program, owned) else Error ("ownership did not insert a copy of " ++ owner)
  where
    owner = if nested then "Shelf" else "Callback"
    insertedCopy program = or
        [ M.localType decl == TNamed owner []
        | f <- M.progMain program : Map.elems (M.progFunctions program), block <- Map.elems (M.fnBlocks f)
        , M.Assign d (M.CopyOf _) <- M.blockStatements block, Just decl <- [Map.lookup d (M.fnLocals f)]
        ]
    replacement = if nested then unlines
        [ "struct Slot { item: Shelf, tag: Int };"
        , "fn keep(slot: &Slot) -> Int { return slot.tag; };"
        , "fn replace(slot: Slot, next: Slot) -> Int {"
        , "    saved = slot.item;"
        , "    t = keep(&slot);"
        , "    slot = next;"
        , "    a = &saved.item.run; b = &slot.item.item.run;"
        , "    return t + a(saved.item.seed) + b(slot.item.item.seed);"
        , "};"
        , "return replace(Slot { item: Shelf { item: make(40) }, tag: 0 }, Slot { item: Shelf { item: make(2) }, tag: 0 });"
        ] else unlines
        [ "struct Slot { item: Callback, tag: Int };"
        , "fn keep(slot: &Slot) -> Int { return slot.tag; };"
        , "fn replace(slot: Slot, next: Slot) -> Int {"
        , "    saved = slot.item;"
        , "    t = keep(&slot);"
        , "    slot = next;"
        , "    a = &saved.run; b = &slot.item.run;"
        , "    return t + a(saved.seed) + b(slot.item.seed);"
        , "};"
        , "return replace(Slot { item: make(40), tag: 0 }, Slot { item: make(2), tag: 0 });"
        ]

boxedWrapperBody :: String -> String -> String
boxedWrapperBody receiver result = unlines
    [ "struct Callback { seed: Int, run: Closure<fn(Int) -> Int> };"
    , "fn identity(x: Int) -> Int { return x; };"
    , "fn make(seed: Int) -> Callback { let run: Closure<fn(Int) -> Int> = identity; return Callback { seed: seed, run: run }; };"
    , "impl Clone for Callback { fn clone(self: " ++ receiver ++ ") -> Self { return " ++ result ++ "; }; };"
    , "struct Shelf { item: Callback };"
    ]

boxedWrapperSource :: String -> String -> String
boxedWrapperSource receiver result =
    "trait Clone { fn clone(self: " ++ receiver ++ ") -> Self; };\n" ++ boxedWrapperBody receiver result

-- Values laid out as C lays them out (Mir.layoutOf): narrow numbers stored and loaded, structs and enums with their fields at aligned offsets, printed and
-- compared by their descriptors, as the executor of the MIR has them
layoutPrograms :: [(String, String)]
layoutPrograms =
    [ ("a struct of fixed-width fields", "struct H { kind: U16, flags: Byte, length: I32, ok: Bool, small: I8 }; return H { kind: 60000, flags: 255, length: -5, ok: true, small: -128 };")
    , ("compared", "struct H { kind: U16, length: I32 }; impl Eq for H { }; a = H { kind: 1, length: -2 }; b = H { kind: 1, length: -2 }; return a = b;")
    , ("in a list", "l = push(push(push([], I32::from(-7)), I32::from(2000000000)), I32::from(0)); return get(l, 0).toInt() + get(l, 1).toInt();")
    , ("in an array", "a = array(3, U16::from(65535)); a = set(a, 1, U16::from(7)); return a;")
    , ("Bools in a list and an array", "l = push(push([], true), false); a = #[true, false, true]; if get(a, 2) && !get(l, 1) { return size(l) + size(a); }; return 0;")
    , ("an enum with narrow fields", "enum E { A { x: Byte }, B { y: I16, z: Int } }; e = E::B { y: -300, z: 9 }; return e;")
    , ("in memory", "(p, b) = Addr::alloc(3); affirm start(b) = 0; affirm count(b) = 0; b = Addr::write(p, 0, I32::from(-1), b); affirm cap(b) = extent(origin(b)); b = Addr::write(p, 2, I32::from(5), b); x = Addr::get(p, 0, b); b = Addr::dropValue(p, 0, b); y = Addr::get(p, 2, b); b = Addr::dropValue(p, 2, b); return x.toInt() * 10 + y.toInt() + Addr::free(p, b);")
    , ("a Box of a narrow value", "b = Box::new(I8::from(-3)); return Box::unbox(b).toInt();")
    ]

-- Programs that only native code runs (they call C), with what they print
cPrograms :: [(String, String, String)]
cPrograms =
    [ ("a struct takes the bytes of the same struct of C", "struct H { kind: U16, flags: Byte, length: I32 }; (p, b) = Addr::alloc(2); b = Addr::write(p, 0, H { kind: 1, flags: 2, length: 3 }, b); n = Addr::toInt(Addr::offset(p, 1)) - Addr::toInt(p); b = Addr::dropValue(p, 0, b); d = Addr::free(p, b); return n;", "8\n")
    , ("an enum is a U32 tag and its widest variant", "enum E { A { x: Byte }, B { y: Int } }; (p, b) = Addr::alloc(1); b = Addr::write(p, 0, E::B { y: 3 }, b); n = Addr::toInt(Addr::offset(p, 1)) - Addr::toInt(p); b = Addr::dropValue(p, 0, b); d = Addr::free(p, b); return n;", "16\n")
    , ("a narrow enum field follows the sibling variant's alignment", "enum E { A { x: Byte }, B { y: Int } }; extern fn write(fd: Int, p: Addr<Byte>, n: Int) -> Int [{ affirm n >= 0; }] [{ }]; (p, b) = Addr::alloc(1); b = Addr::write(p, 0, E::A { x: 77 }, b); n = write(1, Addr::offset(Addr::cast(p), 8), 1); b = Addr::dropValue(p, 0, b); d = Addr::free(p, b); return n;", "M1\n")
    , ("C reads the bytes of memory the program wrote", "extern fn strlen(p: Addr<Byte>) -> Int [{ }] [{ affirm return >= 0; }]; (p, b) = Addr::alloc(3); affirm cap(b) = extent(origin(b)); b = Addr::write(p, 0, toByte(104), b); b = Addr::write(p, 1, toByte(105), b); b = Addr::write(p, 2, toByte(0), b); n = strlen(p); b = Addr::dropRange(p, 0, 3, b); return n + Addr::free(p, b);", "2\n")
    , ("memory that C allocated", "extern fn malloc(bytes: Int) -> Addr<Int> [{ affirm bytes > 0; }] [{ }]; extern fn free(p: Addr<Int>, ghost b: Block<Int>) -> Int [{ affirm count(b) = 0; }] [{ }]; p = malloc(16); b = Block::assume(p, 2); b = Addr::write(p, 1, 42, b); (x, b) = Addr::take(p, 1, b); d = free(p, b); return x;", "42\n")
    ]

-- Builds the program with the memory checks of the runtime and runs it: it has to print what is expected
nativeOnly :: Int -> String -> String -> String -> IO TestResult
nativeOnly i name source expected = do
    available <- clangAvailable
    if not available
        then pure Nothing
        else do
            ir <- tersusLlvm source
            case ir of
                Error e -> pure (Just e)
                Ok text -> buildAndRun "" [] ("c_program_" ++ show i) name text (ExitSuccess, expected, "")

-- Every example that validates, but for the compiler's own programs (testHostValidation validates those, and the
-- groups that run them build them as the host does)
nativeExamples :: [FilePath]
nativeExamples =
    [ "examples/" ++ name ++ ".tersus"
    | name <-
        [ "arithmetic", "array_data", "array_owners", "array_sizes", "arrays", "args", "basics", "booleans", "borrowing", "box_array", "branching", "build_list", "bytes", "contracts", "early_return", "element_facts"
        , "enums", "language_ergonomics", "files", "for_loops", "forall_facts", "frame_facts", "functions", "generic_lists", "generic_structs", "hello", "helper_functions", "linear"
        , "linked_list", "loop_return", "loops", "packet_parser", "parallel_sum", "proofs", "recursion", "rewrites", "rules"
        , "list_methods", "safe_access", "sized_structs", "spec_functions", "stable_marriage", "stored_callbacks", "structs", "termination", "traits", "type_parameters", "types", "update_list", "upper", "vec", "addresses", "drops", "strings", "text", "threads"
        ]
    ]
-- (the compiler's own programs, the MIR reader and the emitter, are left out: validating them takes
-- far longer than the rest, and testHostValidation does it)

testNativeProgram :: FilePath -> Test
testNativeProgram path = TestCase path $ do
    loaded <- loadFromFilesystem path
    case loaded of
        Right (PackageResult _) -> do
            available <- clangAvailable
            if not available
                then pure Nothing
                else do
                    compiled <- programFromFile path
                    case compiled of
                        Error e -> pure (Just ("Does not compile: " ++ e))
                        Ok program -> do
                            ir <- emitUnvalidated program
                            case ir of
                                Error e -> pure (Just e)
                                Ok text -> buildAndRun "" [] (map safeChar path) path text (expected (runProgramIn noWorld program))
          where
            expected (Ok ((output, errors), _)) = (ExitSuccess, if null output then "" else output ++ "\n", errors)
            expected (Error e) = (ExitFailure 1, "", e ++ "\n")
        _ -> readFile path >>= sameAsMir path

testNativeIr :: Test
testNativeIr =
    TestList
        "ir"
        [ TestCase "overflow-checked add" $
            withIr "return 1 + 2;" (\ir -> testAssertTrue ("@llvm.sadd.with.overflow.i64" `isInfixOf` ir && "@tersus_overflow" `isInfixOf` ir))
        , TestCase "comparison" $
            withIr "x = argCount(); return x < 4;" (\ir -> testAssertTrue ("icmp slt i64" `isInfixOf` ir && not ("@\"type." `isInfixOf` ir)))
        , TestCase "function" $
            withIr "fn f(a: Int) -> Int [{ affirm a >= 0; }] [{ }] shrinks a { if a = 0 { return 0; }; return a + f(a - 1); }; return f(1);" (\ir -> testAssertTrue ("define internal i64 @\"fn.f\"(i64 noundef %p.1)" `isInfixOf` ir && "call i64 @\"fn.f\"" `isInfixOf` ir))
        , TestCase "no return" $
            withIr "x = 1;" (\ir -> testAssertTrue ("define internal void @tersus_main()" `isInfixOf` ir))
        , TestCase "ghost statements are dropped" $
            withIr "x = 1; affirm x = 1; return x;" (\ir -> testAssertTrue (not ("affirm" `isInfixOf` ir)))
        , TestCase "a list is the struct of the library, which holds its elements in memory at an address" $
            withIr "x = push([1], 2); return x;" (\ir -> testAssertTrue ("call ptr @tersus_addr_alloc" `isInfixOf` ir && "call ptr @tersus_addr_resize" `isInfixOf` ir && not ("@\"data." `isInfixOf` ir) && not ("tersus_clone" `isInfixOf` ir)))
        , TestCase "a struct is held in the frame, as its fields" $
            withIr "struct P { x: Int, y: Int }; p = P { x: 1, y: 2 }; return p;" (\ir -> testAssertTrue ("= alloca [2 x i64]" `isInfixOf` ir && "define internal void @\"print.P\"" `isInfixOf` ir && not ("@\"data." `isInfixOf` ir) && not ("tersus_data_new" `isInfixOf` ir)))
        , TestCase "an enum value is a tag (a U32) and the widest of its variants, in the frame" $
            withIr "enum S { A, B { w: Int } }; x = S::B { w: 2 }; return x is S::B;" (\ir -> testAssertTrue ("= alloca [2 x i64]" `isInfixOf` ir && "store i32 1, ptr" `isInfixOf` ir && "icmp eq i32" `isInfixOf` ir))
        , TestCase "a Box takes room on the heap for what it holds" $
            withIr "struct P { x: Int, y: Int }; b = Box::new(P { x: 1, y: 2 }); return b.y;" (\ir -> testAssertTrue ("call ptr @tersus_addr_alloc(i64 1, i64 16)" `isInfixOf` ir && "@\"fn.std$core$storage$boxNew<P>\"" `isInfixOf` ir))
        , TestCase "a Box of an array is a list of the library" $
            withIr "a = Array::boxed(3, 1); b = Box::new(#[1, 2]); return size(a) + get(b, 1);" (\ir -> testAssertTrue ("@\"fn.std$core$storage$listFilled<Int>\"" `isInfixOf` ir && "call ptr @tersus_addr_alloc(i64 2, i64 8)" `isInfixOf` ir))
        , TestCase "a string literal reads directly from a constant array of its bytes without heap allocation" $
            withIr "return \"hello\";" (\ir -> testAssertTrue ("private constant [5 x i8] [i8 104, i8 101, i8 108, i8 108, i8 111]" `isInfixOf` ir && not ("call ptr @tersus_addr_alloc(i64 5, i64 1)" `isInfixOf` ir)))
                >>= \r -> case r of
                    Just _ -> pure r
                    Nothing -> withIr "s = \"hello\"; return size(s);" (\ir -> testAssertTrue ("private constant [5 x i8] [i8 104, i8 101, i8 108, i8 108, i8 111]" `isInfixOf` ir && not ("call i64 @tersus_addr_alloc(i64 5, i64 1)" `isInfixOf` ir)))
        , TestCase "a Box is the struct of the library, freed by its drop" $
            withIr "b = Box::new(5); return Box::unbox(b);" (\ir -> testAssertTrue ("@\"fn.<std$core$types$Box as std$core$ownership$Drop>::drop<Int>\"" `isInfixOf` ir && "@\"fn.std$core$storage$boxUnbox<Int>\"" `isInfixOf` ir))
        , TestCase "names with non-ASCII letters are written as their UTF-8 bytes" $
            withIr "struct P { \x00e9: Int }; return P { \x00e9: 1 };" (\ir -> testAssertTrue (all isAscii ir && "@tersus_writeByte(i64 195)" `isInfixOf` ir && "@tersus_writeByte(i64 169)" `isInfixOf` ir))
        , TestCase "a letter of four bytes" $
            withIr "struct \x1D538 { \x1D539: Int }; return \x1D538 { \x1D539: 1 };" (\ir -> testAssertTrue (all isAscii ir && "@tersus_writeByte(i64 240)" `isInfixOf` ir && "@tersus_writeByte(i64 184)" `isInfixOf` ir))
        , TestCase "a function with a non-ASCII name" $
            withIr "fn d\x00e9(n: Int) -> Int { return n + 1; }; return d\x00e9(1);" (\ir -> testAssertTrue (all isAscii ir && "@\"fn.d\\C3\\A9\"" `isInfixOf` ir))
        , TestCase "a program with non-ASCII names builds" $ buildsOnly "struct P { \x00e9: Int }; enum \x00d1 { \x00c4 { \x00f6: Int }, \x00dc }; fn d\x00e9(n: Int) -> Int { return n + 1; }; return \x00d1::\x00c4 { \x00f6: d\x00e9(1) };"
        , TestCase "a function value is the address of the function" $ do
            available <- clangAvailable
            if not available
                then pure Nothing
                else case lowerSource "fn inc(n: Int) -> Int { return n + 1; }; f = inc; return f(1);" of
                    Left e -> pure (Just e)
                    Right program -> do
                        ir <- emitUnvalidated program
                        pure $ case ir of
                            Error e -> Just e
                            Ok text -> testAssertTrue ("store ptr @\"fn.inc\"" `isInfixOf` text && "call i64 %" `isInfixOf` text)
        , TestCase "a function with a size is made for each size it is called with" $
            withIr "fn count<n>(a: Array<Int, n>) -> Int { return n; }; return count(#[1, 2, 3]) + count(#[1]) + count(#[4, 5, 6]);" (\ir -> testAssertTrue ("@\"fn.count<3>\"" `isInfixOf` ir && "@\"fn.count<1>\"" `isInfixOf` ir && not ("@\"fn.count\"" `isInfixOf` ir)))
        , TestCase "an array that a size makes too large for a frame is refused when the size is known" $ do
            available <- clangAvailable
            if not available
                then pure Nothing
                else do
                    ir <- tersusLlvm "fn f<n>(a: Array<Int, n>) -> Int { b = array(n, a); return size(b); }; return f(array(8192, 0));"
                    pure (testAssertErrorContains "In f<8192>: " ir)
        , TestCase "a list that is moved to the call is not copied" $
            withIr "fn total(a: List<Int>) -> Int { return size(a); }; l = push([], 1); return total(l);" (\ir -> testAssertTrue (not ("call void @tersus_clone" `isInfixOf` ir)))
        , TestCase "a list that is lent is not copied for the call" $
            withIr "fn total(a: &List<Int>) -> Int { return size(a); }; l = push([], 1); return total(l) + total(l);" (\ir -> testAssertTrue (not ("call void @tersus_clone" `isInfixOf` ir)))
        , TestCase "a list that is cloned for a call is copied, and one that is moved is not" $
            withIr "fn total(a: List<Int>) -> Int { return size(a); }; l = push([], 1); return total(clone(l)) + total(l);" (\ir -> testAssertTrue ("Clone>::clone" `isInfixOf` ir))
        , TestCase "an array that is lent is read where it is, and one that is given is copied into the function" $
            withIr "fn ends(a: &Array<Int, 4>) -> Int { return get(a, 0) + get(a, 3); }; x = #[1, 2, 3, 4]; return ends(x);" (\ir -> testAssertTrue ("define internal i64 @\"fn.ends\"(ptr readonly nonnull dereferenceable(32) align 8 %l.1) nounwind" `isInfixOf` ir))
        , TestCase "an array that is given and updated has room of its own in the function, while a read-only one is borrowed" $
            withIr "fn ends(a: Array<Int, 4>) -> Int { a = set(a, 0, 9); return get(a, 0) + get(a, 3); }; x = #[1, 2, 3, 4]; return ends(x);" (\ir -> testAssertTrue ("define internal i64 @\"fn.ends\"(ptr readonly nonnull dereferenceable(32) align 8 %p.1) nounwind" `isInfixOf` ir && "%l.1 = alloca [4 x i64]" `isInfixOf` ir))
                >>= \r -> case r of
                    Just _ -> pure r
                    Nothing -> withIr "fn ends(a: Array<Int, 4>) -> Int { return get(a, 0) + get(a, 3); }; x = #[1, 2, 3, 4]; return ends(x);" (\ir -> testAssertTrue ("define internal i64 @\"fn.ends\"(ptr readonly nonnull dereferenceable(32) align 8 %l.1) nounwind" `isInfixOf` ir))
        , TestCase "an empty list allocates no heap memory, small aggregates return in registers, and large aggregates keep sret aliasing attrs" $
            withIr "fn make() -> List<Int> { return []; }; fn big() -> Array<Int, 4> { return #[1, 2, 3, 4]; }; a = big(); return size(make()) + get(a, 0);" (\ir -> testAssertTrue ("define internal { ptr, i64, i64 } @\"fn.make\"() nounwind" `isInfixOf` ir && "ptr noalias writeonly nonnull dereferenceable(32) align 8" `isInfixOf` ir && not ("call ptr @tersus_addr_alloc(i64 0," `isInfixOf` ir)))
        , TestCase "small 2-word structs pass by value and return in [2 x i64] registers" $
            withIr "struct P { x: Int, y: Int }; fn bump(p: P, d: Int) -> P { p = P { x: p.x + d, y: p.y + 1 }; return p; }; r = bump(P { x: 1, y: 2 }, 3); return r.x + r.y;" (\ir -> testAssertTrue ("define internal [2 x i64] @\"fn.bump\"([2 x i64] %p.1, i64 noundef %p.2) nounwind" `isInfixOf` ir))
        , TestCase "proved loop increments, non-negative div/mod, and Addr ptr GEP omit overflow and inttoptr barriers" $
            withIr "fn sumMod(xs: &List<Int>, k: Int) -> Int [{ affirm k >= 1; }] [{ }] { n = size(xs); s = 0; i = 0; while i < n [{ affirm i >= 0; affirm i <= n; }] shrinks n - i { s = s + (i % k) + (i / k); i = i + 1; }; return s; }; xs = [1, 2, 3, 4]; return sumMod(&xs, 3);" (\ir -> testAssertTrue ("add nsw i64" `isInfixOf` ir && "udiv i64" `isInfixOf` ir && "urem i64" `isInfixOf` ir && "getelementptr inbounds" `isInfixOf` ir && not ("inttoptr i64" `isInfixOf` ir)))
        , TestCase "a multi-arm enum match lowers its IsVariant chain to a single LLVM switch i32" $
            withIr "enum Op { A, B, C, D }; fn code(x: &Op) -> Int { return match x { Op::A => 1, Op::B => 2, Op::C => 3, Op::D => 4 }; }; return code(Op::C);" (\ir -> testAssertTrue ("switch i32 " `isInfixOf` ir))
        , TestCase "a program that does not validate is not lowered" $ do
            ir <- tersusLlvm "x = 5; affirm x < 4;"
            pure (testAssertErrorContains "Validation failed" ir)
        , TestCase "command line" . pure $
            testAssertEq
                (map parseCommandLine [["llvm", "a.tersus"], ["build", "a.tersus", "-o", "a"], ["build", "a.tersus"], ["owned", "a.tersus"]])
                [Just (Llvm, "a.tersus"), Just (Build "a", "a.tersus"), Nothing, Just (Owned, "a.tersus")]
        ]
  where
    -- (the IR is written by the emitter in Tersus, which is built with clang: without it these cases pass, as the other native ones do)
    withIr source check = do
        available <- clangAvailable
        if not available
            then pure Nothing
            else do
                ir <- tersusLlvm source
                pure $ case ir of
                    Error e -> Just e
                    Ok text -> check text

arithmeticPrograms :: [(String, String)]
arithmeticPrograms =
    [("expression", "return 1 + 2 * 3 - 4;"), ("negative literals", "x = -4; return 3 - x;")]
        ++ [ ("division " ++ show a ++ " by " ++ show b, divisionProgram a b)
           | (a, b) <- [(7, 2), (-7, 2), (7, -2), (-7, -2), (6, 3), (-6, 3), (6, -3), (0, 5), (0, -5), (1, -1)]
           ]
  where
    divisionProgram :: Int -> Int -> String
    divisionProgram a b = "a = " ++ show a ++ "; b = " ++ show b ++ "; q = a / b; r = a % b; return q * 100 + r;"

dataPrograms :: [(String, String)]
dataPrograms =
    [ ("struct", "struct P { x: Int, y: Bool }; return P { x: 1, y: true };")
    , ("struct field", "struct P { x: Int, y: Bool }; p = P { x: 7, y: false }; return p.x;")
    , ("struct with a list", "struct P { x: Int, y: List<Int> }; p = P { x: 1, y: [2, 3] }; return p;")
    , ("struct update", "struct P { x: Int, y: Int }; p = P { x: 1, y: 2 }; q = P { y: 5, ..p }; return q;")
    , ("generic mutable struct reference", "struct Holder<T> { payload: T, n: Int }; fn update<T>(c: &mut Holder<T>) -> Int writes(c.n) [{ }] [{ affirm return = 9; affirm (*c).n = 9; }] { (*c).n = 9; return (*c).n; }; c = Holder<Int> { payload: 7, n: 1 }; update(&mut c); return c.n;")
    , ("enum variants", "enum S { A { r: Int }, B { w: Int, h: List<Int> }, C }; return S::B { w: 2, h: [3] };")
    , ("fieldless variant", "enum S { A { r: Int }, C }; return S::C;")
    , ("variant tests", "enum S { A { r: Int }, C }; x = S::C; return x is S::C;")
    , ("variant test that fails", "enum S { A { r: Int }, C }; x = S::C; return x is S::A;")
    , ("field of a variant", "enum S { A { r: Int }, C }; x = S::A { r: 4 }; return (x as S::A).r;")
    , ("match", "enum S { A { r: Int }, B { w: Int, h: Int }, C }; fn f(s: S) -> Int { return match s { S::A { r: r } => r, S::B { w: w, h: h } => w * h, S::C => 0 }; }; return f(S::B { w: 3, h: 4 }) + f(S::A { r: 5 }) + f(S::C);")
    , ("data in a list", "enum S { A { r: Int }, C }; l = push([], S::A { r: 1 }); l = push(l, S::C); return l;")
    , ("list in data in a list", "struct P { x: List<Int> }; l = push([], P { x: [1] }); l = push(l, P { x: [] }); return l;")
    , ("recursive enum", "enum T { Leaf, Node { l: Box<T>, v: Int, r: Box<T> } }; return T::Node { l: Box::new(T::Leaf), v: 1, r: Box::new(T::Node { l: Box::new(T::Leaf), v: 2, r: Box::new(T::Leaf) }) };")
    , ("recursive function", "enum T { Leaf, Node { l: Box<T>, v: Int, r: Box<T> } }; fn sum(t: Box<T>) -> Int shrinks t { return match t { T::Leaf => 0, T::Node { l: l, v: v, r: r } => v + sum(l) + sum(r) }; }; return sum(Box::new(T::Node { l: Box::new(T::Node { l: Box::new(T::Leaf), v: 3, r: Box::new(T::Leaf) }), v: 1, r: Box::new(T::Node { l: Box::new(T::Leaf), v: 2, r: Box::new(T::Leaf) }) }));")
    , ("equal structs", "struct P { x: Int, y: List<Int> }; impl Eq for P { }; p = P { x: 1, y: [2, 3] }; q = P { y: [2, 3], x: 1 }; return p = q;")
    , ("different structs", "struct P { x: Int, y: List<Int> }; impl Eq for P { }; p = P { x: 1, y: [2, 3] }; q = P { x: 1, y: [2] }; return p = q;")
    , ("unequal structs", "struct P { x: Int }; impl Eq for P { }; return P { x: 1 } != P { x: 2 };")
    , ("equal variants", "enum S { A { r: Int }, C }; impl Eq for S { }; a = S::A { r: 1 }; return a = S::A { r: 1 };")
    , ("variants with other fields", "enum S { A { r: Int }, C }; impl Eq for S { }; a = S::A { r: 1 }; return a = S::A { r: 2 };")
    , ("different variants", "enum S { A { r: Int }, C }; impl Eq for S { }; a = S::A { r: 1 }; return a = S::C;")
    , ("fieldless variants", "enum S { A { r: Int }, C }; impl Eq for S { }; return S::C = S::C;")
    , ("equal trees", "enum T { Leaf, Node { l: Box<T>, v: Int, r: Box<T> } }; impl Eq for T { }; a = T::Node { l: Box::new(T::Leaf), v: 1, r: Box::new(T::Leaf) }; return a = T::Node { l: Box::new(T::Leaf), v: 1, r: Box::new(T::Leaf) };")
    , -- Box: what a struct or an enum is held in
      ("a boxed struct", "struct P { x: Int, y: Int }; b = Box::new(P { x: 4, y: 5 }); return b;")
    , ("a field of a box", "struct P { x: Int, y: Int }; b = Box::new(P { x: 4, y: 5 }); return b.x * 10 + b.y;")
    , ("unbox", "struct P { x: Int, y: Int }; b = Box::new(P { x: 4, y: 5 }); p = Box::unbox(b); return p;")
    , ("a box is used twice", "struct P { x: Int, y: Int }; impl Clone for P { }; impl Eq for P { }; b = Box::new(P { x: 4, y: 5 }); c = clone(b); return b = c;")
    , ("a box in a struct", "struct P { x: Int }; struct Q { p: Box<P>, n: Int }; return Q { p: Box::new(P { x: 3 }), n: 5 };")
    , ("boxes in a list", "struct P { x: Int }; ps = push(push([], Box::new(P { x: 1 })), Box::new(P { x: 2 })); return get(ps, 1).x + size(ps);")
    , ("a tree is used twice", "enum T { Leaf, Node { l: Box<T>, v: Int, r: Box<T> } }; impl Clone for T { }; fn sum(t: Box<T>) -> Int shrinks t { return match t { T::Leaf => 0, T::Node { l: l, v: v, r: r } => v + sum(l) + sum(r) }; }; t = Box::new(T::Node { l: Box::new(T::Leaf), v: 3, r: Box::new(T::Node { l: Box::new(T::Leaf), v: 4, r: Box::new(T::Leaf) }) }); return sum(clone(t)) * 10 + sum(t);")
    , ("a chain", "enum C { End, Link { v: Int, rest: Box<C> } }; fn len(c: Box<C>) -> Int shrinks c { return match c { C::End => 0, C::Link { v: v, rest: r } => 1 + len(r) }; }; return len(Box::new(C::Link { v: 1, rest: Box::new(C::Link { v: 2, rest: Box::new(C::End) }) }));")
    , ("a tree built in a loop", "enum T { Leaf, Node { l: Box<T>, v: Int, r: Box<T> } }; fn sum(t: Box<T>) -> Int shrinks t { return match t { T::Leaf => 0, T::Node { l: l, v: v, r: r } => v + sum(l) + sum(r) }; }; t = Box::new(T::Leaf); i = 0; while i < 200 [{ affirm i >= 0; }] shrinks 200 - i { t = Box::new(T::Node { l: t, v: i, r: Box::new(T::Leaf) }); i = i + 1; }; return sum(t);")
    , -- structs and enums are held inline, as their words
      ("a struct in a struct", "struct In { a: Int, b: Int }; struct Out { i: In, c: Int }; o = Out { i: In { a: 1, b: 2 }, c: 3 }; return o;")
    , ("a field of a field", "struct In { a: Int, b: Int }; struct Out { i: In, c: Int }; o = Out { i: In { a: 1, b: 2 }, c: 3 }; return o.i.b * 10 + o.c;")
    , ("a struct in a variant", "struct P { x: Int, y: Int }; enum E { A { p: P }, B }; e = E::A { p: P { x: 1, y: 2 } }; return e;")
    , ("a match takes a struct out of a variant", "struct P { x: Int, y: Int }; enum E { A { p: P }, B }; e = E::A { p: P { x: 1, y: 2 } }; return match e { E::A { p: p } => p.x + p.y, E::B => 0 };")
    , ("a list of structs", "struct P { x: Int, y: Int }; ps = push(push([], P { x: 1, y: 2 }), P { x: 3, y: 4 }); return ps;")
    , ("a field of an element of a list of structs", "struct P { x: Int, y: Int }; ps = push(push([], P { x: 1, y: 2 }), P { x: 3, y: 4 }); return get(ps, 1).x * 10 + size(ps);")
    , ("first and last of a list of structs", "struct P { x: Int, y: Int }; ps = push(push([], P { x: 1, y: 2 }), P { x: 3, y: 4 }); return last(ps).y + first(ps).x;")
    , ("set in a list of structs", "struct P { x: Int, y: Int }; ps = push(push([], P { x: 1, y: 2 }), P { x: 3, y: 4 }); ps = set(ps, 0, P { x: 9, y: 9 }); return ps;")
    , ("a list of enums of different widths", "enum E { A { v: Int }, B { x: Int, y: Int }, C }; return push(push(push([], E::A { v: 1 }), E::B { x: 2, y: 3 }), E::C);")
    , ("a list of structs with lists", "struct S { xs: List<Int> }; return push(push([], S { xs: [1] }), S { xs: [2, 3] });")
    , ("a list of structs with lists is used twice", "struct S { xs: List<Int> }; impl Clone for S { }; ss = push(push([], S { xs: [1] }), S { xs: [2, 3] }); tt = clone(ss); tt = set(tt, 0, S { xs: [] }); return ss;")
    , ("a struct with a list is passed and returned", "struct S { n: Int, xs: List<Int> }; fn grow(s: S) -> S { return S { n: s.n + 1, xs: push(s.xs, s.n) }; }; return grow(grow(S { n: 0, xs: [] }));")
    , ("a struct with a list is used twice", "struct S { n: Int, xs: List<Int> }; impl Clone for S { }; impl Eq for S { }; a = S { n: 1, xs: [2] }; b = clone(a); return b = a;")
    , ("a struct with a drop is not copied", "struct S { xs: List<Int> }; impl Clone for S { }; a = S { xs: [1] }; b = clone(a); b = S { xs: [2] }; return a;")
    , ("an array of a struct with a list", "struct S { xs: List<Int> }; impl Clone for S { }; a = array(2, S { xs: [1] }); b = clone(get(a, 0)); return push(b.xs, 2);")
    , ("a struct is updated in a loop", "struct S { n: Int, xs: List<Int> }; s = S { n: 0, xs: [] }; i = 0; while i < 100 [{ affirm i >= 0; }] shrinks 100 - i { s = S { n: s.n + 1, xs: push(s.xs, i) }; i = i + 1; }; return s.n + size(s.xs);")
    , ("a struct is assigned again", "struct S { xs: List<Int> }; s = S { xs: [1] }; s = S { xs: [2, 3] }; return s;")
    , ("a Box of a struct with a list", "struct S { xs: List<Int> }; b = Box::new(S { xs: [1, 2] }); c = b; return c.xs;")
    , ("a struct made in a function in a loop", "struct S { n: Int, xs: List<Int> }; fn mk(i: Int) -> S { return S { n: i, xs: push([], i) }; }; t = 0; i = 0; while i < 1000 [{ affirm i >= 0; }] shrinks 1000 - i { s = mk(i); t = t + s.n + size(s.xs); i = i + 1; }; return t;")
    , ("an enum with a list is used twice", "enum E { A { xs: List<Int> }, B }; impl Clone for E { }; impl Eq for E { }; e = E::A { xs: [1, 2] }; f = clone(e); return e = f;")
    , ("a list taken out of a nested struct", "struct In { xs: List<Int> }; struct Out { i: In, n: Int }; o = Out { i: In { xs: [1, 2] }, n: 3 }; return o.i.xs;")
    , ("a nested struct with a list is passed", "struct In { xs: List<Int> }; struct Out { i: In, n: Int }; fn total(o: Out) -> Int { return size(o.i.xs) + o.n; }; return total(Out { i: In { xs: [1, 2] }, n: 3 });")
    , ("a struct holds a Box that holds a struct", "struct P { x: Int }; struct Q { b: Box<P>, n: Int }; q = Q { b: Box::new(P { x: 4 }), n: 5 }; r = q; return r;")
    , ("a Box is cast and read", "enum E { A { v: Int }, B }; b = Box::new(E::A { v: 7 }); return (b as E::A).v;")
    , ("a Box is unboxed and boxed again", "struct P { x: Int, xs: List<Int> }; b = Box::new(P { x: 1, xs: [2] }); p = Box::unbox(b); c = Box::new(p); return c;")
    , -- a struct has no tag: it is its own constructor, and `is` and `as` of it are about its type
      ("a struct is its own type", "struct P { x: Int }; p = P { x: 7 }; return p is P;")
    , ("an empty struct is its own type", "struct E {}; e = E {}; return e is E;")
    , ("a Box of a struct is its own type", "struct P { x: Int }; b = Box::new(P { x: 4 }); return b is P;")
    , ("a struct is cast to itself and passed", "struct P { x: Int, y: Int }; fn f(p: P) -> Int { return p.y; }; p = P { x: 1, y: 2 }; q = p as P; return f(q);")
    , ("a struct with a list is cast to itself and passed", "struct P { x: Int, xs: List<Int> }; fn f(p: P) -> Int { return size(p.xs) + p.x; }; p = P { x: 1, xs: [2, 3] }; q = p as P; return f(q);")
    , ("a Box of a struct is cast to it", "struct P { x: Int, y: Int }; b = Box::new(P { x: 4, y: 5 }); q = b as P; return q.y;")
    , ("a loop walks down a tree", "enum T { Leaf, Node { l: Box<T>, v: Int, r: Box<T> } }; fn depth(t: Box<T>) -> Int { d = 0; while t is T::Node shrinks t { t = (t as T::Node).l; d = d + 1; }; return d; }; return depth(Box::new(T::Node { l: Box::new(T::Node { l: Box::new(T::Leaf), v: 1, r: Box::new(T::Leaf) }), v: 2, r: Box::new(T::Leaf) }));")
    , ("lists of structs equal", "struct P { x: Int }; impl Eq for P { }; l = push([], P { x: 1 }); return l = push([], P { x: 1 });")
    , ("data parameter and result", "struct P { x: Int, y: Int }; fn swap(p: P) -> P { return P { x: p.y, y: p.x }; }; return swap(P { x: 1, y: 2 });")
    , ("data built in a loop", "struct P { x: Int }; l = []; i = 0; while i < 50 [{ affirm i >= 0; }] shrinks 50 - i { l = push(l, P { x: i }); i = i + 1; }; return size(l);")
    , ("a variant returned in a branch only", "enum S { A { r: Int }, C }; x = S::C; if x is S::A { return x; };")
    ] ++ partialTakePrograms

-- Values with a drop inside values without one, taken apart level by level, which is how a field of a value with a drop is moved out
takenApartPrograms :: [(String, String)]
takenApartPrograms =
    [ ("a value with a drop in a struct, taken apart", "struct O { g: G, n: Int }; fn f(o: O) -> Int { O { g: gg, n: k } = o; G { addr: a, h: hh, blk: b } = gg; d = Addr::free(a, b); return eat(hh) + k + d; }; return f(O { g: G::new(), n: 1 });")
    , ("a value with a drop in a tuple, taken apart", "fn f(t: (H, Int)) -> Int { (hh, k) = t; H { addr: a, xs: ys, blk: b } = hh; return Addr::free(a, b) + size(ys) + k; }; return f((H::new(), 1));")
    , ("a value with a drop bound by a match, taken apart", "enum E { A { g: G }, B }; fn f(e: E) -> Int { match e { E::A { g: w } => { G { addr: a, h: hh, blk: b } = w; d = Addr::free(a, b); return eat(hh) + d; }, E::B => { return 0; } }; }; return f(E::A { g: G::new() }) + f(E::B);")
    , ("a value with a drop in a Box, taken apart", "fn f(bx: Box<G>) -> Int { G { addr: a, h: hh, blk: b } = Box::unbox(bx); d = Addr::free(a, b); return eat(hh) + d; }; return f(Box::new(G::new()));")
    , ("a value with a drop unboxed, then taken apart", "fn f(bx: Box<G>) -> Int { g = Box::unbox(bx); G { addr: a, h: hh, blk: b } = g; d = Addr::free(a, b); return eat(hh) + d; }; return f(Box::new(G::new()));")
    , ("a value with a drop in a struct, dropped whole", "struct O { g: G, n: Int }; fn f(o: O) -> Int { return size(o.g.h.xs) + o.n; }; return f(O { g: G::new(), n: 1 });")
    , ("a part of a value with a drop looked at in another block", "fn f(g: G, c: Bool) -> Int { h = g.h; t = 0; if c { t = size(h.xs); }; return t; }; return f(G::new(), true) + f(G::new(), false);")
    , ("a part of a value with a drop looked at in a loop", "fn f(g: G) -> Int { h = g.h; t = 0; i = 0; while i < 3 [{ affirm i >= 0; }] shrinks 3 - i { t = t + size(h.xs); i = i + 1; }; return t; }; return f(G::new());")
    , ("a nested part of a value with a drop looked at in another block", "struct O { g: G, n: Int }; fn f(o: O, c: Bool) -> Int { h = o.g.h; t = o.n; if c { t = t + size(h.xs); }; return t; }; return f(O { g: G::new(), n: 1 }, true);")
    , ("a part of a match binding with a drop looked at in another block", "enum E { A { g: G }, B }; fn f(e: E, c: Bool) -> Int { match e { E::A { g: w } => { h = w.h; t = 0; if c { t = size(h.xs); }; return t; }, E::B => { return 0; } }; }; return f(E::A { g: G::new() }, true) + f(E::B, true);")
    , ("a part of a Box with a drop looked at in another block", "fn f(bx: Box<G>, c: Bool) -> Int { h = bx.h; t = 0; if c { t = size(h.xs); }; return t; }; return f(Box::new(G::new()), true);")
    , ("a part of a value with a drop looked at across a lent read of the value", "fn lenG(g: &G) -> Int { return size(g.h.xs); }; fn f(g: G) -> Int { h = g.h; n = size(h.xs) + lenG(g); if n > 0 { n = n + size(h.xs); }; return n; }; return f(G::new());")
    , ("a value with a drop moved out of a part taken out", "struct P { v: H, n: Int }; struct O { p: P }; fn f(o: O) -> Int { p = o.p; v = p.v; return eat(v); }; return f(O { p: P { v: H::new(), n: 1 } });")
    ]

-- Looks at parts of values with a drop that MirMoves accepts: what they look at does not change while they are used (testPointers
-- has the shapes it refuses). Each runs natively with the memory checks and under valgrind.
lookPrograms :: [(String, String)]
lookPrograms =
    [ ("a look into a Box of a value with a drop, read only", nestedDrops ++ dropHolderL ++ "fn f(l: L, c: Bool) -> Int { v = l.bk; t = 0; if c { t = size(v.xs); }; return t; }; return f(L::new(), true);")
    , ("a look into a list of values with a drop, read only", nestedDrops ++ dropHolderL ++ "fn f(l: L, c: Bool) -> Int { v = l.ks; t = 0; if c { t = tot(v); }; return t; }; return f(L::new(), true);")
    , ("a look into a generic value with a drop, read only", nestedDrops ++ dropWrapperW ++ "fn f(w: W<H>, c: Bool) -> Int { v = w.x; t = 0; if c { t = v.sz(); }; return t; }; return f(W::new(H::new()), true);")
    , ("a look into a tuple, read only", nestedDrops ++ "fn f(t: (G, Int)) -> Int { h = t.0.h; n = 0; if t.1 > 0 { n = size(h.xs); }; return n; }; return f((G::new(), 1));")
    , ("a look that is dead when what it looks at changes", nestedDrops ++ "fn f(g: G, g2: G, c: Bool) -> Int { h = g.h; if c { g = g2; return 0; }; return size(h.xs); }; return f(G::new(), G::new(), true) + f(G::new(), G::new(), false);")
    , ("a look made again in each turn of a loop", nestedDrops ++ "fn f(g: G) -> Int { t = 0; i = 0; while i < 3 [{ affirm i >= 0; }] shrinks 3 - i { h = g.h; t = t + size(h.xs); g = G::new(); i = i + 1; }; return t; }; return f(G::new());")
    , ("a look lent to a call with what it looks at", nestedDrops ++ "fn both(g: &G, h: &H) -> Int { return size(g.h.xs) + size(h.xs); }; fn f(g: G) -> Int { h = g.h; return both(g, h); }; return f(G::new());")
    , ("a look through a reference, read only", nestedDrops ++ dropWrapperW ++ "fn f(o: W<H>, c: Bool) -> Int { r = &o; v = (*r).x; t = 0; if c { t = v.sz(); }; return t; }; return f(W::new(H::new()), true);")
    , ("a look through a call's reference result from two arguments, read only", nestedDrops ++ dropWrapperW ++ "fn pick(a: &W<H>, b: &W<H>, c: Bool) -> &H from (a, b) { if c { return &a.x; }; return &b.x; }; fn f(o: W<H>, p: W<H>) -> Int { r = pick(&o, &p, false); v = *r; return v.sz(); }; return f(W::new(H::new()), W::new(H::new()));")
    , ("a look through a reference held in a struct, read only", nestedDrops ++ dropWrapperW ++ "struct R { r: &W<H> }; fn f(o: W<H>) -> Int { h = R { r: &o }; v = (*h.r).x; return v.sz(); }; return f(W::new(H::new()));")
    , ("a look through a call's reference result, read only", nestedDrops ++ dropWrapperW ++ "fn xr(w: &W<H>) -> &H from w { return &w.x; }; fn f(o: W<H>, c: Bool) -> Int { r = xr(&o); v = *r; t = 0; if c { t = v.sz(); }; return t; }; return f(W::new(H::new()), true);")
    , ("a look at an instance whose Clone needs its argument's", nestedDrops ++ dropWrapperW ++ "struct V<T> { x: T, n: Int }; impl<T: Clone> Clone for V<T> { }; " ++ "fn f(w: W<V<H>>, c: Bool) -> Int { v = w.x; t = 0; if c { t = v.n; }; return t + size(v.x.xs); }; k = clone(V { x: 1, n: 2 }); return f(W::new(V { x: H::new(), n: 3 }), true) + k.n;")
    , ("a look at an instance of a type with a Clone that is not used", nestedDrops ++ dropWrapperW ++ "struct V<T> { x: T, n: Int }; impl<T: Clone> Clone for V<T> { }; " ++ "fn f(w: W<V<H>>, c: Bool) -> Int { v = w.x; t = 0; if c { t = v.n; }; return t + size(v.x.xs); }; return f(W::new(V { x: H::new(), n: 3 }), true);")
    , ("a look into a list of instances whose Clone needs their argument's", nestedDrops ++ dropWrapperW ++ "struct V<T> { x: T, n: Int }; impl<T: Clone> Clone for V<T> { }; " ++ "fn f(w: W<List<V<H>>>, c: Bool) -> Int { v = w.x; t = 0; if c { t = size(v); }; return t + size(v); }; k = clone(V { x: 1, n: 2 }); return f(W::new(push([], V { x: H::new(), n: 3 })), true) + k.n;")
    , ("a look at an instance with a Clone and no value with a drop", nestedDrops ++ dropWrapperW ++ "struct V<T> { x: T, n: Int }; impl<T: Clone> Clone for V<T> { }; " ++ "fn f(w: W<V<Int>>, w2: W<V<Int>>) -> Int { v = w.x; w = w2; return v.n + v.x; }; return f(W::new(V { x: 1, n: 3 }), W::new(V { x: 2, n: 4 }));")
    , ("a look at a value with a drop nine Boxes deep", nestedDrops ++ dropWrapperW ++ "struct D { b: Box<Box<Box<Box<Box<Box<Box<Box<Box<H>>>>>>>>>, n: Int }; fn f(w: W<D>, c: Bool) -> Int { v = w.x; t = 0; if c { t = v.n; }; return t + v.n; }; return f(W::new(D { b: Box::new(Box::new(Box::new(Box::new(Box::new(Box::new(Box::new(Box::new(Box::new(H::new()))))))))), n: 2 }), true);")
    , ("a look lent at a value with a drop nine lists deep", nestedDrops ++ dropWrapperW ++ "struct D { b: List<List<List<List<List<List<List<List<List<H>>>>>>>>>, n: Int }; fn g(d: &D) -> Int { return d.n; }; fn f(w: W<D>, c: Bool) -> Int { v = w.x; t = 0; if c { t = g(v); }; return t + g(v); }; return f(W::new(D { b: [], n: 2 }), true);")
    ]

-- A value with a drop and a Clone of its own that makes a value of its own (std's Clone gives the value itself, which a fresh
-- allocation is not): its package binds its own Clone and Drop, and its own List, which the filled ghost of the invariant is
-- typed with; nothing at run time is a list
ownRoleFiles :: String -> [(FilePath, String)]
ownRoleFiles body =
    [ ("app/package.tersus", "noPrelude = true;\nList = storage::List;\nClone = own::Clone;\nDrop = own::Drop;\n")
    , ("app/own/own.tersus", "trait Clone { fn clone(self: &Self) -> Self; };\ntrait Drop { fn drop(self: Self) -> Int; };\n")
    , ("app/storage/storage.tersus", "struct List<T> { addr: Addr<T>, len: Int, cap: Int, ghost blk: Block<T> } invariant [{ affirm base(blk) = addr; affirm whole(blk); affirm cap(blk) = cap; affirm count(blk) = len; affirm len >= 0; affirm len <= cap; affirm forall j in 0..len: filled(blk, j) = true; affirm forall j in len..cap: filled(blk, j) = false; }];\n")
    , (ownRoleEntry, "import app::own { Clone, Drop };\nimport app::storage { List };\n" ++ body)
    ]

ownRoleEntry :: FilePath
ownRoleEntry = "app/main.tersus"

-- C, whose Clone allocates a value of its own and whose drop frees it
freshClone :: String
freshClone = "struct C { addr: Addr<Int>, n: Int, ghost blk: Block<Int> } invariant [{ affirm base(blk) = addr; affirm whole(blk); affirm cap(blk) = 1; affirm count(blk) = 1; affirm filled(blk, 0) = true; }]; impl C { fn new(n: Int) -> Self { (a, b) = Addr::alloc(1); return Self { addr: a, n: n, blk: Addr::write(a, 0, n, b) }; }; }; impl Clone for C { fn clone(self: &Self) -> Self { return C::new(self.n); }; }; impl Drop for C { fn drop(self: Self) -> Int { return Addr::free(self.addr, Addr::dropValue(self.addr, 0, self.blk)); }; }; "

ownRolePrograms :: [(String, [(FilePath, String)])]
ownRolePrograms = [("a look at a value with a drop and a Clone of its own is a copy", ownRoleFiles (freshClone ++ "struct D { c: C, n: Int }; " ++ "fn f(d: D, d2: D) -> Int { c = d.c; d = d2; return c.n + d.n; }; return f(D { c: C::new(3), n: 1 }, D { c: C::new(4), n: 2 });"))]

-- A package program, validated, built and run with the runtime's memory checks (and under valgrind when it is named in valgrindCases), has
-- to print what the executor prints
sameAsMirPackage :: String -> [(FilePath, String)] -> IO TestResult
sameAsMirPackage name files = do
    available <- clangAvailable
    if not available
        then pure Nothing
        else do
            compiled <- programFromFiles ownRoleEntry files
            case compiled of
                Error e -> pure (Just ("Does not compile: " ++ e))
                Ok program -> do
                    ir <- emitUnvalidated program
                    case ir of
                        Error e -> pure (Just e)
                        Ok text -> buildAndRun "" [] (map safeChar name) name text (expected (runProgramIn noWorld program))
  where
    expected (Ok ((output, errors), _)) = (ExitSuccess, if null output then "" else output ++ "\n", errors)
    expected (Error e) = (ExitFailure 1, "", e ++ "\n")

-- L has a drop and holds a list and a Box of H, which has one
dropHolderL :: String
dropHolderL = "struct L { addr: Addr<Int>, ks: List<H>, bk: Box<H>, ghost blk: Block<Int> } invariant [{ affirm base(blk) = addr; affirm whole(blk); affirm cap(blk) = 1; affirm count(blk) = 0; affirm filled(blk, 0) = false; }]; impl Drop for L { fn drop(self: Self) -> Int { return Addr::free(self.addr, self.blk); }; }; impl L { fn new() -> Self { (a, b) = Addr::alloc(1); return Self { addr: a, ks: push(push([], H::new()), H::new()), bk: Box::new(H::new()), blk: b }; }; }; fn tot(ks: &List<H>) -> Int { return size(ks); }; "

-- W has a drop for any T it holds
dropWrapperW :: String
dropWrapperW = "struct W<T> { addr: Addr<Int>, x: T, ghost blk: Block<Int> } invariant [{ affirm base(blk) = addr; affirm whole(blk); affirm cap(blk) = 1; affirm count(blk) = 0; affirm filled(blk, 0) = false; }]; impl<T> Drop for W<T> { fn drop(self: Self) -> Int { return Addr::free(self.addr, self.blk); }; }; impl<T> W<T> { fn new(x: T) -> Self { (a, b) = Addr::alloc(1); return Self { addr: a, x: x, blk: b }; }; }; trait Sz { fn sz(self: &Self) -> Int; }; impl Sz for H { fn sz(self: &Self) -> Int { return size(self.xs); }; }; "

-- H and G have drops, and G holds an H
nestedDrops :: String
nestedDrops = concat
    [ "struct H { addr: Addr<Int>, xs: List<Int>, ghost blk: Block<Int> } invariant [{ affirm base(blk) = addr; affirm whole(blk); affirm cap(blk) = 1; affirm count(blk) = 0; affirm filled(blk, 0) = false; }]; "
    , "impl Drop for H { fn drop(self: Self) -> Int { return Addr::free(self.addr, self.blk); }; }; "
    , "impl H { fn new() -> Self { (a, b) = Addr::alloc(1); return Self { addr: a, xs: [1, 2], blk: b }; }; }; "
    , "struct G { addr: Addr<Int>, h: H, ghost blk: Block<Int> } invariant [{ affirm base(blk) = addr; affirm whole(blk); affirm cap(blk) = 1; affirm count(blk) = 0; affirm filled(blk, 0) = false; }]; "
    , "impl Drop for G { fn drop(self: Self) -> Int { return Addr::free(self.addr, self.blk); }; }; "
    , "impl G { fn new() -> Self { (a, b) = Addr::alloc(1); return Self { addr: a, h: H::new(), blk: b }; }; }; "
    , "fn eat(h: H) -> Int { return size(h.xs); }; "
    ]

-- Values with some of their fields taken out: what is left is dropped field by field, under a flag where a field was taken on some
-- paths only, and nothing is dropped twice (valgrindCases runs each under valgrind)
partialTakePrograms :: [(String, String)]
partialTakePrograms =
    [ ("a field taken out and the other dropped", "struct P { a: List<Int>, b: List<Int> }; fn f(p: P) -> Int { x = p.a; return size(x); }; return f(P { a: [1], b: [2, 3] });")
    , ("a field taken in one branch only", "struct P { a: List<Int>, b: List<Int> }; fn f(p: P, c: Bool) -> Int { n = size(p.b); if c { x = p.a; n = n + size(x); }; return n; }; return f(P { a: [1], b: [2, 3] }, true) * 10 + f(P { a: [1], b: [2, 3] }, false);")
    , ("a field taken in some turns of a loop", "struct P { a: List<Int>, b: List<Int> }; t = 0; i = 0; while i < 4 [{ affirm i >= 0; }] shrinks 4 - i { p = P { a: push([], i), b: push(push([], i), i) }; if i = 1 || i = 3 { x = p.a; t = t + size(x); }; t = t + size(p.b); i = i + 1; }; return t;")
    , ("a field of a nested struct taken out", "struct Q { x: List<Int>, y: List<Int> }; struct P { q: Q, z: List<Int> }; fn f(p: P) -> Int { a = p.q.x; return size(a) + size(p.z); }; return f(P { q: Q { x: [1], y: [2] }, z: [3, 4] });")
    , ("a payload left in a match", "enum E { A { x: List<Int>, y: List<Int> }, B { z: List<Int> } }; fn f(e: E) -> Int { return match e { E::A { x: x } => size(x), E::B { z: z } => size(z) * 10 }; }; return f(E::A { x: [1], y: [2, 3] }) + f(E::B { z: [4] });")
    , ("a payload left in a match on a Box", "enum T { Leaf, Node { l: Box<T>, v: Int, r: Box<T> } }; fn left(t: Box<T>) -> Int shrinks t { return match t { T::Leaf => 0, T::Node { l: l, v: v } => v + left(l) }; }; return left(Box::new(T::Node { l: Box::new(T::Node { l: Box::new(T::Leaf), v: 2, r: Box::new(T::Leaf) }), v: 1, r: Box::new(T::Node { l: Box::new(T::Leaf), v: 5, r: Box::new(T::Leaf) }) }));")
    , ("a loop walks down a tree and frees the rest", "enum T { Leaf, Node { l: Box<T>, v: Int, r: Box<T> } }; fn depth(t: Box<T>) -> Int { d = 0; while t is T::Node shrinks t { t = (t as T::Node).l; d = d + 1; }; return d; }; return depth(Box::new(T::Node { l: Box::new(T::Node { l: Box::new(T::Leaf), v: 2, r: Box::new(T::Leaf) }), v: 1, r: Box::new(T::Node { l: Box::new(T::Leaf), v: 5, r: Box::new(T::Leaf) }) }));")
    , ("a tuple taken apart", "fn two() -> (List<Int>, List<Int>) { return ([1], [2, 3]); }; (a, b) = two(); return size(a) * 10 + size(b);")
    , ("one part of a tuple kept", "fn two() -> (List<Int>, List<Int>) { return ([1], [2, 3]); }; t = two(); a = t.0; return size(a);")
    ] ++ [(name, nestedDrops ++ body) | (name, body) <- takenApartPrograms] ++ lookPrograms ++
    [ ("a struct updated with a field replaced", "struct S { n: Int, xs: List<Int>, ys: List<Int> }; s = S { n: 0, xs: [1], ys: [2] }; i = 0; while i < 3 [{ affirm i >= 0; }] shrinks 3 - i { s = S { xs: push(s.xs, i), ..s }; i = i + 1; }; return size(s.xs) * 10 + size(s.ys);")
    ]

-- Function values go through the same validation, interpreter and native paths as direct calls.
functionPrograms :: [(String, String)]
functionPrograms =
    [ ("a function that lends is a value", "fn total(a: &List<Int>) -> Int { return size(a); }; f = total; l = push([], 1); return f(l) + f(l) + size(l);")
    , ("a function that lends is a parameter", "fn total(a: &List<Int>) -> Int { return size(a); }; fn apply(f: fn(&List<Int>) -> Int, l: List<Int>) -> Int { return f(l) + f(l); }; return apply(total, push([], 1));")
    , ("a function as a result", "fn inc(n: Int) -> Int { return n + 1; }; return inc;")
    , ("call of a local", "fn inc(n: Int) -> Int { return n + 1; }; f = inc; return f(5);")
    , ("a parameter", "fn inc(n: Int) -> Int { return n + 1; }; fn apply(g: fn(Int) -> Int, n: Int) -> Int { return g(g(n)); }; return apply(inc, 1);")
    , ("a function that takes two", "fn add(a: Int, b: Int) -> Int { return a + b; }; fn applyTwo(g: fn(Int, Int) -> Int) -> Int { return g(g(1, 2), 3); }; return applyTwo(add);")
    , ("a boolean result", "fn big(n: Int) -> Bool { return n > 10; }; f = big; return f(11);")
    , ("a function that takes a list", "fn total(l: List<Int>) -> Int { return size(l); }; f = total; return f([1, 2, 3]);")
    , ("in a list", "fn inc(n: Int) -> Int { return n + 1; }; fs = push([], inc); fs = push(fs, inc); f = get(fs, 1); return f(2);")
    , ("a list of functions printed", "fn inc(n: Int) -> Int { return n + 1; }; return push([], inc);")
    , ("in a struct", "struct B { f: fn(Int) -> Int }; fn inc(n: Int) -> Int { return n + 1; }; b = B { f: inc }; g = b.f; return g(41);")
    , ("a builtin", "f = size; return f([1, 2, 3]);")
    , ("a builtin on lists", "let f: fn(xs: &List<Int>) -> Int [{ affirm size(xs) > 0; }] = first; return f([7, 2, 3]);")
    , ("a thin function lends a scalar through its type", "fn readScalar(n: &Int) -> Int { return n + 2; }; let f: fn(n: &Int) -> Int [{ }] [{ }] = readScalar; x = 40; return f(x);")
    , ("chosen by a branch", "fn inc(n: Int) -> Int { return n + 1; }; fn dec(n: Int) -> Int { return n - 1; }; f = inc; if 2 > 1 { f = dec; }; return f(10);")
    , ("a recursive function through a value", "fn count(n: Int) -> Int [{ affirm n >= 0; }] shrinks n { if n <= 0 { return 0; }; return 1 + count(n - 1); }; let f: fn(x: Int) -> Int [{ affirm x >= 0; }] = count; return f(5);")
    ]

-- Strings are the library struct String over a list of bytes (lib/std/string/string.tersus), so native code has nothing of its own for them
stringPrograms :: [(String, String)]
stringPrograms =
    [ ("an Int as text", "return String::fromInt(0 - 4072);")
    , ("static string literal push, set, pop, concat, and Array::fromList", "s = \"hello\"; s = push(s, toByte(33)); s = set(s, 0, toByte(72)); b = pop(\"abc\".bytes); let a: Array<Byte, 2> = Array::fromList(\"xy\".bytes); g = \"\".concat(\"lit\").concat(\"\"); h = \"hello world\".slice(0, 5).concat(\"!\"); return s.concat(\" \").concat(String { bytes: b }).concat(String { bytes: [get(a, 0), get(a, 1)] }).concat(g).concat(h);")
    , ("bulk List::clone for Copy and owning elements plus flat HashMap insert, update, remove, rehash", "xs = [1, 2, 3, 4, 5, 6]; ys = clone(xs); ss = [\"a\", \"bc\", \"def\", \"ghij\", \"klmno\"]; tt = clone(ss); m = HashMap::new(); i = 0; while i < 30 [{ affirm i >= 0; affirm i <= 30; }] shrinks 30 - i { m = m.insert(i, i * 3); i = i + 1; }; m = m.insert(5, 999); m = m.remove(0).remove(15).remove(29); m = m.insert(15, 77); m2 = clone(m); return String::fromInt(size(ys) + get(ys, 5) + size(tt) + size(get(tt, 4)) + m2.size() + m2.lookup(5, 0) + m2.lookup(15, 0) + m2.lookup(0, 1));")
    , ("push after draining static bytes uses owned storage", "b = pop(\"a\".bytes); b = push(b, toByte(120)); return String { bytes: b };")
    , ("the least Int as text", "return String::fromInt(0 - 9223372036854775807 - 1);")
    , ("0 as text", "return String::fromInt(0);")
    , ("a slice", "return \"abcdef\".slice(1, 4);")
    , ("find", "return \"hello world\".find(toByte(32), 0) * 10 + \"abc\".find(toByte(122), 0);")
    , ("starts with", "return \"hello\".startsWith(\"he\") && !\"hello\".startsWith(\"hx\");")
    , ("literal", "return \"hi\";")
    , ("empty", "return \"\";")
    , ("utf-8", "return \"caf\\u{e9}\\u{1f600}\";")
    , ("concat", "s = \"ab\"; t = s.concat(\"cd\"); return t;")
    , ("a string that is borrowed twice", "t = \"x\"; s = \"a\".concat(t).concat(t); return size(s) * 10 + size(t);")
    , ("push and set", "s = \"ab\".push(toByte(99)); return set(s, 0, toByte(65));")
    , ("equal", "return \"ab\" = \"a\".push(toByte(98));")
    , ("not equal", "return \"ab\" = \"ac\";")
    , ("in a struct and a list", "struct Named { name: String, n: Int }; xs = push(push([], Named { name: \"a\", n: 1 }), Named { name: \"bc\", n: 2 }); return xs;")
    , ("in an enum", "enum E { S { s: String }, N }; fn f(e: E) -> Int [{ }] [{ }] { return match e { E::S { s: s } => size(s), E::N => 0 }; }; return f(E::S { s: \"abc\" });")
    ]

-- A Byte is a word, like an Int: the same on the MIR and natively
bytePrograms :: [(String, String)]
bytePrograms =
    [ ("a Byte as an Int", "b = toByte(200); return toInt(b) + 1;")
    , ("the ends of the range", "return toInt(toByte(0)) * 1000 + toInt(toByte(255));")
    , ("Bytes are equal", "b = toByte(9); c = toByte(4 + 5); if b = c { return 1; }; return 0;")
    , ("a Byte in a struct", "struct P { r: Byte, g: Byte }; p = P { r: toByte(1), g: toByte(2) }; return p;")
    , ("a list of Bytes", "bs = push(push(push([], toByte(1)), toByte(2)), toByte(255)); return bs;")
    , ("a list of Bytes is read", "bs = push(push([], toByte(7)), toByte(9)); return toInt(get(bs, 1)) * 10 + toInt(first(bs));")
    , ("a Byte is passed and returned", "fn next(b: Byte) -> Byte [{ affirm toInt(b) < 255; }] [{ }] { return toByte(toInt(b) + 1); }; return next(toByte(41));")
    , ("a list of Bytes is passed", "fn total(a: &List<Byte>) -> Int [{ }] [{ }] { n = 0; i = 0; while i < size(a) [{ affirm i >= 0; affirm i <= size(a); }] shrinks size(a) - i { n = n + toInt(get(a, i)); i = i + 1; }; return n; }; return total(push(push([], toByte(100)), toByte(200)));")
    , ("an array of Bytes", "a = #[1, 2, 3]; return toInt(toByte(get(a, 2)));")
    , ("a Byte is written", "b = toByte(72); writeByte(b); writeByte(105); return 0;")
    , ("a Byte in an enum", "enum E { A { b: Byte }, N }; e = E::A { b: toByte(5) }; return e;")
    ]

-- What a program reads and writes of files is the same on the MIR and natively
filePrograms :: [(String, [(FilePath, String)], String)]
filePrograms =
    [ ("read a file", [("in.txt", "hello file\nline 2\n")], "t = String::readFile(\"in.txt\", 1000); t.print(); return size(t);")
    , ("a file that is not there", [], "t = String::readFile(\"nope.txt\", 1000); return size(t) * 10 + (0 - String::fileSize(\"nope.txt\"));")
    , ("the size of a file", [("a.bin", "abcdefg")], "return String::fileSize(\"a.bin\");")
    , ("cut at the limit", [("a.txt", "0123456789")], "t = String::readFile(\"a.txt\", 4); t.print(); return size(t);")
    , ("write a file", [], "r = \"written\\n\".writeFile(\"out.txt\"); return r;")
    , ("write over a file", [("out.txt", "a long old text\n")], "r = \"new\".writeFile(\"out.txt\"); return r;")
    , ("copy a file", [("src.txt", "copy me\n")], "t = String::readFile(\"src.txt\", 1000); r = t.writeFile(\"dst.txt\"); return r;")
    , ("read what was written", [], "r = \"abc\".writeFile(\"x.txt\"); t = String::readFile(\"x.txt\", 10); t.print(); return size(t) + r;")
    , ("a file of all the bytes", [("all.bin", map toEnum [0 .. 255])], "t = String::readFile(\"all.bin\", 1000); r = t.writeFile(\"copy.bin\"); return size(t) * 10 + (0 - r);")
    , ("an empty file", [("empty.txt", "")], "t = String::readFile(\"empty.txt\", 10); return String::fileSize(\"empty.txt\") * 100 + size(t);")
    , ("UTF-8 in a name", [("caf\195\169.txt", "x")], "t = String::readFile(\"caf\\u{e9}.txt\", 10); return size(t);")
    , ("no path", [], "r = \"x\".writeFile(\"\"); return 0 - r;")
    , ("two spellings of one file", [], "\"1\".writeFile(\"x\"); \"2\".writeFile(\"./x\"); \"3\".writeFile(\"x\"); t = String::readFile(\".//x\", 10); t.print(); return size(t);")
    , ("two files", [("a.txt", "AAA"), ("b.txt", "BB")], "a = String::readFile(\"a.txt\", 10); b = String::readFile(\"b.txt\", 10); r = a.clone().concat(b).writeFile(\"ab.txt\"); return size(a) * 10 + size(b);")
    ]

-- What a program is given as arguments is the same on the MIR and natively
argumentPrograms :: [(String, [String], String)]
argumentPrograms =
    [ ("none", [], "return argCount();")
    , ("a count", ["a", "bc", "def"], "return argCount();")
    , ("a byte", ["A"], "return argByte(0, 0);")
    , ("no such byte", ["A"], "return argByte(0, 1);")
    , ("no such argument", ["A"], "return argByte(1, 0);")
    , ("a negative index", ["A"], "return argByte(0 - 1, 0) * 10 + argByte(0, 0 - 1);")
    , ("an argument", ["hello"], "s = String::arg(0, 100); s.print(); return size(s);")
    , ("all of them", ["a", "b c", "d"], "n = argCount(); i = 0; while i < n [{ affirm i >= 0; affirm i <= n; }] ~ { String::arg(i, 100).print(); writeByte(10); i = i + 1; }; return n;")
    , ("an argument longer than the limit", ["abcdef"], "s = String::arg(0, 3); s.print(); return size(s);")
    , ("UTF-8", ["caf\233 \8364"], "s = String::arg(0, 100); s.print(); return size(s);")
    , ("an empty argument", [""], "s = String::arg(0, 100); return argCount() * 10 + size(s);")
    ]

-- What a program writes to the standard error is the same too, and comes out on the other stream
errorPrograms :: [(String, String)]
errorPrograms =
    [ ("a byte", "writeError(69); return 1;")
    , ("a string", "n = \"oops\\n\".printError(); return n;")
    , ("both streams", "\"out\".print(); \"err\".printError(); writeByte(33); writeError(33); return 0;")
    , ("UTF-8", "n = \"caf\\u{e9}\".printError(); return n;")
    , ("in a loop", "i = 0; while i < 3 [{ affirm i >= 0; affirm i <= 3; }] shrinks 3 - i { writeError(toByte(48 + i)); i = i + 1; }; return i;")
    , ("nothing on the standard output", "\"to stderr\".printError(); return 7;")
    ]

-- What a program reads is the same on the MIR and natively: they are given the same input
inputPrograms :: [(String, String, String)]
inputPrograms =
    [ ("a byte", "A", "return readByte();")
    , ("the end of the input", "", "return readByte();")
    , ("a byte after the end", "A", "a = readByte(); b = readByte(); c = readByte(); return a * 1000000 + (b + 1) * 1000 + (c + 1);")
    , ("a byte of 255", "\255", "return readByte();")
    , ("echo", "abc", "a = readByte(); b = readByte(); c = readByte(); if a >= 0 { writeByte(toByte(a)); }; if b >= 0 { writeByte(toByte(b)); }; if c >= 0 { writeByte(toByte(c)); }; return 0;")
    , ("a loop until the end", "hello", "n = 0; c = readByte(); while c >= 0 [{ affirm n >= 0; affirm c >= 0 - 1; affirm c < 256; }] ~ { n = n + 1; c = readByte(); }; return n;")
    , ("a line", "first\nsecond\n", "l = String::readLine(100); l.print(); return size(l);")
    , ("two lines", "first\nsecond\nthird", "a = String::readLine(100); b = String::readLine(100); a.print(); writeByte(124); b.print(); return size(a) * 100 + size(b);")
    , ("the last line has no new line", "last", "a = String::readLine(100); return size(a);")
    , ("no input", "", "a = String::readLine(100); b = String::read(100); return size(a) + size(b);")
    , ("a line longer than the limit", "abcdefgh\nxy", "a = String::readLine(3); b = String::readLine(100); a.print(); writeByte(124); b.print(); return size(a) * 100 + size(b);")
    , ("all of the input", "one\ntwo\n", "a = String::read(1000); a.print(); return size(a);")
    , ("a limit of 0 reads nothing", "abc", "a = String::read(0); b = String::read(10); b.print(); return size(a) * 10 + size(b);")
    , ("UTF-8 passes through", "caf\195\169\n", "a = String::readLine(100); a.print(); return size(a);")
    , ("bytes that are not UTF-8 pass through", "\255\254\n", "a = String::readLine(100); a.print(); return size(a);")
    , ("the read is validated", "xyz", "a = String::read(2); affirm size(a) <= 2; return size(a);")
    ]

-- What a program writes is the same on the MIR and natively: the bytes, then the value on a line of its own
outputPrograms :: [(String, String)]
outputPrograms =
    [ ("a byte", "writeByte(104); writeByte(105); return 1;")
    , ("a byte is its value", "x = writeByte(65); return x;")
    , ("the ends of the range", "writeByte(0); writeByte(255); writeByte(toByte(65)); return 0;")
    , ("a string", "\"ab\\n\".print(); return 7;")
    , ("UTF-8", "n = \"caf\\u{e9}\\u{1f600}\".print(); return n;")
    , ("bytes that are not UTF-8", "writeByte(255); writeByte(65); writeByte(0); return 0;")
    , ("in the order of the calls", "\"a\".print(); writeByte(98); \"c\".concat(\"d\").print(); return 0;")
    , ("in a loop", "i = 0; while i < 5 [{ affirm i >= 0; affirm i <= 5; }] shrinks 5 - i { writeByte(toByte(48 + i)); i = i + 1; }; return i;")
    , ("in a function", "fn shout(s: String) -> Int [{ }] [{ }] { n = s.print(); writeByte(33); return n + 1; }; return shout(\"hey\");")
    , ("a string that is printed twice", "s = \"ab\"; s.print(); s.print(); return size(s);")
    , ("a long string", "s = \"0123456789\"; i = 0; while i < 20 [{ affirm i >= 0; affirm i <= 20; }] shrinks 20 - i { s = s.clone().concat(s); i = i + 1; if i = 3 { return s.print(); }; }; return 0;")
    ]

listPrograms :: [(String, String)]
listPrograms =
    [ ("literal", "return [1, 2, 3];")
    , ("empty", "return [];")
    , ("booleans", "return [true, false];")
    , ("nested", "return [[1, 2], [], [3]];")
    , ("negative", "return [-1, 2];")
    , ("size", "x = [4, 5, 6]; return size(x);")
    , ("get, first and last", "x = [4, 5, 6]; return get(x, 1) * 100 + first(x) * 10 + last(x);")
    , ("push", "x = push(push([1], 2), 3); return x;")
    , ("push does not change its argument", "x = [1]; y = push(clone(x), 2); return x;")
    , ("set", "x = [1, 2, 3]; y = set(x, 1, 9); return y;")
    , ("set does not change its argument", "x = [1, 2, 3]; y = set(clone(x), 1, 9); return x;")
    , ("moved in one branch, dropped on the other", "l = [1, 2]; m = [0]; if size(l) = 2 { m = l; }; return size(m);")
    , ("moved in one branch, kept on the other", "l = [1, 2]; m = [0]; if size(l) = 3 { m = l; }; return size(m);")
    , ("moved and returned in a branch", "l = [1]; if size(l) = 1 { m = l; return size(m); }; return size(l);")
    , ("assigned in one branch only", "m = [0]; if size(m) = 1 { l = [1, 2]; m = l; }; return size(m);")
    , ("a field taken in one branch, the branch taken", "struct S { a: List<Int>, b: List<Int> }; s = S { a: [1, 2], b: [3, 4] }; n = 0; if size(s.b) = 2 { x = s.a; n = size(x); }; return n + size(s.b);")
    , ("a field taken in one branch, the branch not taken", "struct S { a: List<Int>, b: List<Int> }; s = S { a: [1, 2], b: [3, 4] }; n = 0; if size(s.b) = 3 { x = s.a; n = size(x); }; return n + size(s.b);")
    , ("a field of an enum taken by a match", "enum E { A { xs: List<Int>, ys: List<Int> }, B { zs: List<Int> } }; e = E::A { xs: [1], ys: [2, 3] }; return match e { E::A { xs: xs } => size(xs), E::B { zs: zs } => size(zs) };")
    , ("the other variant of an enum taken by a match", "enum E { A { xs: List<Int>, ys: List<Int> }, B { zs: List<Int> } }; e = E::B { zs: [1, 2, 3, 4] }; return match e { E::A { xs: xs } => size(xs), E::B { zs: zs } => size(zs) };")
    , ("push to an empty list of lists", "x = [1, 2]; rows = push([], x); rows = push(rows, [3]); return rows;")
    , ("set a list in a list", "rows = [[1], [2]]; rows = set(rows, 0, [7, 8]); return rows;")
    , ("get a list from a list", "rows = [[1], [2, 3]]; return clone(get(rows, 1));")
    , ("booleans in a list", "x = push([true], false); return get(x, 1) = false;")
    , ("last of booleans", "x = [false, true]; return last(x);")
    , ("an empty list among constants has the type that is read", "fn f() -> List<Bool> { return first([[]]); }; return f();")
    , ("pop", "l = push(push(push([], 1), 2), 3); l = pop(l); return l;")
    , ("pop of a constant whose first list is empty", "return pop([[], [true]]);")
    , ("pop and push again", "l = push(push([], [1]), [2]); l = pop(l); l = push(l, [3, 4]); return l;")
    , ("a list that was popped equals the shorter one", "a = push(push([], 1), 2); b = pop(a); return b = [1];")
    , ("pop in a loop", "l = []; i = 0; while i < 20 [{ affirm i >= 0; affirm i <= 20; affirm size(l) = i; }] shrinks 20 - i { l = push(l, i); i = i + 1; }; j = 0; while j < 15 [{ affirm j >= 0; affirm j <= 15; affirm size(l) = 20 - j; }] shrinks 15 - j { l = pop(l); j = j + 1; }; return l;")
    , ("methods", "l = []; l = l.push(3).push(4); return l.get(1) * 10 + l.size() + l.first() + l.last();")
    , ("lists with different room are equal", "a = push(push(push(push(push([], 1), 2), 3), 4), 5); b = push([], 1); b = push(b, 2); b = push(b, 3); b = push(b, 4); b = push(b, 5); return a = b;")
    , ("a list that grew is not a list that is longer", "a = push(push(push(push(push([], 1), 2), 3), 4), 5); b = push(clone(a), 6); return a = b;")
    , ("a list that grew prints as a list", "l = []; i = 0; while i < 11 [{ affirm i >= 0; affirm i <= 11; affirm size(l) = i; }] shrinks 11 - i { l = push(l, i * i); i = i + 1; }; return l;")
    , ("a list of lists that grew prints as one", "l = []; i = 0; while i < 6 [{ affirm i >= 0; affirm i <= 6; affirm size(l) = i; }] shrinks 6 - i { l = push(l, push([], i)); i = i + 1; }; return l;")
    , ("an empty list of lists", "l = []; l = push(l, []); l = push(l, [1]); return l;")
    , ("an empty list is equal to an empty list", "a = push([], 1); b = set(a, 0, 2); c = []; return c = [];")
    , ("equality", "x = [1, 2]; return x = [1, 2];")
    , ("inequality", "x = [1, 2]; return x != [1, 3];")
    , ("equality of different lengths", "x = [1, 2]; return x = [1, 2, 3];")
    , ("equality of empty lists", "x = push([1], 2); y = [3]; return [] = [];")
    , ("equality of nested lists", "x = [[1], [2]]; return x = [[1], [2]];")
    , ("inequality of nested lists", "x = [[1], [2]]; return x = [[1], [3]];")
    , ("list function", "fn grow(l: List<Int>) -> List<Int> { return push(l, size(l)); }; return grow(grow([]));")
    , ("list parameter", "fn total(l: List<Int>) -> Int { s = 0; i = 0; while i < size(l) [{ affirm i >= 0; affirm i <= size(l); }] shrinks size(l) - i { s = s + get(l, i); i = i + 1; }; return s; }; return total([1, 2, 3, 4]);")
    , ("build in a loop", "l = []; i = 0; while i < 300 [{ affirm i >= 0; }] shrinks 300 - i { l = push(l, i * i); i = i + 1; }; return l;")
    , ("nested empty lists are equal", "return [[]] = [[]];")
    , ("size of a nested empty list", "return size([[]]);")
    , ("a nested empty list against a local", "x = [[true]]; return [[]] = x;")
    , ("a local against a nested empty list", "x = [[true]]; return x != [[]];")
    , ("deeper empty lists", "return [[[]]] = [[[]]];")
    , ("an empty list among others", "return [[], [1], []];")
    , ("a parameter assigned a part", "fn f(row: List<Int>, rows: List<List<Int>>) -> Int [{ affirm size(rows) > 0; }] [{ }] { row = get(rows, 0); return size(row); }; return f([1], [[2, 3]]);")
    , ("a parameter assigned a part that is kept", "fn f(row: List<Int>, rows: List<List<Int>>) -> List<Int> [{ affirm size(rows) > 0; }] [{ }] { row = clone(get(rows, 0)); return row; }; return f([1], [[2, 3]]);")
    , ("a parameter assigned a field", "struct P { xs: List<Int> }; fn f(xs: List<Int>, p: P) -> Int { xs = p.xs; return size(xs); }; return f([1], P { xs: [2, 3] });")
    , ("a struct overwritten after a field is taken", "struct P { xs: List<Int>, ys: List<Int> }; p = P { xs: [1], ys: [2, 3] }; x = p.xs; p = P { xs: [4], ys: [5] }; return size(x) * 10 + size(p.ys);")
    , ("a list overwritten in a loop", "xs = [0]; i = 0; while i < 3 [{ affirm i >= 0; }] shrinks 3 - i { xs = [7, 7]; i = i + 1; }; return size(xs);")
    , ("a call result overwrites its argument", "fn grow(l: List<Int>) -> List<Int> { return push(l, size(l)); }; xs = [1]; xs = grow(xs); xs = grow(xs); return size(xs);")
    , ("a list overwritten after an assignment in one branch", "xs = [0]; if size(xs) = 1 { xs = [9, 9]; }; xs = [1, 2, 3]; return size(xs);")
    , ("a list that is not returned", "x = [1, 2];")
    , ("returned in a branch only", "x = [1]; if size(x) > 5 { return x; };")
    ]

-- Arrays are held inline, in the frame of the function: no pointer, nothing to free
arrayPrograms :: [(String, String)]
arrayPrograms =
    [ ("array of copies", "return array(3, 7);")
    , ("array of no elements", "return array(0, 7);")
    , ("array of zeros", "return array(5, 0);")
    , ("array of false", "return array(3, false);")
    , ("size is arithmetic", "return array(2 * 3 - 1, 4);")
    , ("literal", "return #[1, 2, 3];")
    , ("negative elements", "return #[-1, 2];")
    , ("empty literal", "a = #[]; return size(a);")
    , ("booleans", "return #[true, false, true];")
    , ("size, get, first and last", "a = #[4, 5, 6]; return size(a) * 1000 + get(a, 1) * 100 + first(a) * 10 + last(a);")
    , ("set", "a = #[1, 2, 3]; b = set(a, 1, 9); return b;")
    , ("set does not change its argument", "a = #[1, 2, 3]; b = set(a, 1, 9); return a;")
    , ("set again and again", "a = array(3, 0); a = set(a, 0, 1); a = set(a, 2, 3); a = set(a, 0, 4); return a;")
    , ("a copy is its own", "a = #[1, 2]; b = a; b = set(b, 0, 9); return a;")
    , ("a constant is read", "return get(#[7, 8, 9], 2) + first(#[5]) + last(#[1, 2]) + size(#[0, 0]);")
    , ("equality", "return #[1, 2] = #[1, 2];")
    , ("equality of a local and a constant", "a = array(2, 1); return a = #[1, 1];")
    , ("inequality", "a = #[1, 2]; return a != #[1, 3];")
    , ("equality of booleans", "return array(2, true) = #[true, true];")
    , ("a grid", "m = array(2, array(3, 1)); return m;")
    , ("a row of a grid", "m = array(2, array(3, 1)); m = set(m, 1, set(get(m, 1), 2, 9)); return get(m, 1);")
    , ("an element of a grid", "m = array(2, array(3, 1)); m = set(m, 1, set(get(m, 1), 2, 9)); return get(get(m, 1), 2);")
    , ("the last row", "m = set(array(3, array(2, 0)), 2, #[5, 6]); return last(m);")
    , ("a grid of grids", "return get(get(array(2, array(2, array(2, 3))), 1), 0);")
    , ("equality of grids", "return array(2, array(2, 1)) = array(2, array(2, 1));")
    , ("a parameter indexed under a contract", "fn pick(a: Array<Int, 3>, i: Int) -> Int [{ affirm i >= 0; affirm i < 3; }] [{ }] { return get(a, i); }; return pick(#[5, 6, 7], 2);")
    , ("an array parameter", "fn total(a: Array<Int, 4>) -> Int { s = 0; i = 0; while i < size(a) [{ affirm i >= 0; affirm i <= size(a); }] shrinks size(a) - i { s = s + get(a, i); i = i + 1; }; return s; }; return total(#[1, 2, 3, 4]);")
    , ("the argument is not changed", "fn bump(a: Array<Int, 2>) -> Array<Int, 2> { a = set(a, 0, 9); return a; }; x = array(2, 1); y = bump(x); return x;")
    , ("an array that is returned", "fn make() -> Array<Int, 4> { return array(4, 1); }; return make();")
    , ("a function given its own result", "fn bump(a: Array<Int, 2>) -> Array<Int, 2> { return set(a, 0, get(a, 0) + 1); }; x = array(2, 1); x = bump(x); x = bump(x); return x;")
    , ("two arrays given", "fn add(a: Array<Int, 2>, b: Array<Int, 2>) -> Array<Int, 2> { return set(set(array(2, 0), 0, get(a, 0) + get(b, 0)), 1, get(a, 1) + get(b, 1)); }; return add(#[1, 2], #[10, 20]);")
    , ("one array given twice", "fn same(a: Array<Int, 2>, b: Array<Int, 2>) -> Bool { return a = b; }; x = #[3, 4]; return same(x, x);")
    , ("a grid given", "fn corner(m: Array<Array<Int, 2>, 2>) -> Int { return get(get(m, 1), 1); }; return corner(set(array(2, array(2, 0)), 1, #[5, 6]));")
    , ("a recursive function with an array", "fn count(a: Array<Int, 2>, n: Int) -> Int [{ affirm n >= 0; }] shrinks n { if n = 0 { return get(a, 0); }; return count(set(a, 0, get(a, 0) + 1), n - 1); }; return count(#[0, 0], 5);")
    , ("filled in a loop", "a = array(300, 0); i = 0; while i < 300 [{ affirm i >= 0; affirm i <= 300; }] shrinks 300 - i { a = set(a, i, i * i); i = i + 1; }; return get(a, 299);")
    , ("a function that makes an array in a loop", "fn make(k: Int) -> Array<Int, 3> { return set(array(3, 0), 1, k); }; s = 0; i = 0; while i < 1000 [{ affirm i >= 0; affirm i <= 1000; }] shrinks 1000 - i { a = make(i); s = s + get(a, 1); i = i + 1; }; return s;")
    , ("a branch that sets", "a = array(2, 0); if size(a) > 1 { a = set(a, 0, 1); } else { a = set(a, 1, 1); }; return a;")
    , ("the most the frame can hold", "a = array(8192, 1); a = set(a, 8191, 5); return get(a, 8191) + get(a, 0) + size(a);")
    , ("a struct beside an array", "struct P { x: Int, ys: List<Int> }; p = P { x: 1, ys: [2, 3] }; a = array(2, p.x); return a;")
    , -- arrays in structs, enums and lists: their words in line
      ("a struct with an array field", "struct G { name: Int, cells: Array<Int, 3>, last: Int }; g = G { name: 1, cells: #[4, 5, 6], last: 9 }; return g;")
    , ("a field read after an array", "struct G { name: Int, cells: Array<Int, 3>, last: Int }; g = G { name: 1, cells: #[4, 5, 6], last: 9 }; return g.last * 100 + get(g.cells, 2) * 10 + g.name;")
    , ("an update around an array", "struct G { name: Int, cells: Array<Int, 3>, last: Int }; g = G { name: 1, cells: #[4, 5, 6], last: 9 }; h = G { cells: set(g.cells, 0, 7), ..g }; return h;")
    , ("the first struct after an update", "struct G { name: Int, cells: Array<Int, 3> }; g = G { name: 1, cells: #[4, 5, 6] }; h = G { cells: set(g.cells, 0, 7), ..g }; return g;")
    , ("a struct with an array is used twice", "struct G { name: Int, cells: Array<Int, 2> }; impl Clone for G { }; impl Copy for G { }; impl Eq for G { }; g = G { name: 1, cells: #[4, 5] }; h = g; return G { name: 2, cells: h.cells } = g;")
    , ("a struct with two arrays and a list", "struct G { a: Array<Int, 2>, xs: List<Int>, b: Array<Bool, 3> }; return G { a: #[1, 2], xs: [3], b: #[true, false, true] };")
    , ("equality of structs with arrays", "struct G { cells: Array<Int, 2> }; impl Eq for G { }; return G { cells: #[1, 2] } = G { cells: array(2, 1) };")
    , ("enum variants of different widths", "enum E { A { v: Array<Int, 2> }, B { x: Int, v: Array<Int, 4> }, C }; return E::B { x: 1, v: array(4, 7) };")
    , ("a match takes the array out", "enum E { A { v: Array<Int, 2> }, B { x: Int, v: Array<Int, 4> }, C }; e = E::B { x: 1, v: array(4, 7) }; return match e { E::A { v: v } => size(v), E::B { x: x, v: v } => get(v, 3) + x, E::C => 0 };")
    , ("a list of arrays", "rows = push(push([], #[1, 2]), #[3, 4]); return rows;")
    , ("a list of arrays is read", "rows = push(push([], #[1, 2]), #[3, 4]); return get(get(rows, 1), 0) * 10 + size(rows);")
    , ("first and last of a list of arrays", "rows = push(push([], #[1, 2]), #[3, 4]); return first(rows) = last(rows);")
    , ("last of a list of arrays", "rows = push(push([], #[1, 2]), #[3, 4]); return last(rows);")
    , ("set in a list of arrays", "rows = push(push([], #[1, 2]), #[3, 4]); rows = set(rows, 0, #[9, 9]); return rows;")
    , ("an empty list of arrays", "rows = push([], #[1]); rows = set(rows, 0, #[2]); return size(rows);")
    , ("a list of arrays that grows", "rows = []; i = 0; while i < 300 [{ affirm i >= 0; }] shrinks 300 - i { rows = push(rows, array(3, i)); i = i + 1; }; return get(get(rows, 299), 2) + size(rows);")
    , ("an empty list put in an array of lists has the type of the elements", "a = array(1, [true]); return set(a, 0, []);")
    , ("a list of arrays is used twice", "rows = push(push([], #[1, 2]), #[3, 4]); other = clone(rows); other = set(other, 0, #[0, 0]); return rows;")
    , ("lists of arrays are equal", "rows = push(push([], #[1, 2]), #[3, 4]); return rows = push(push([], #[1, 2]), #[3, 4]);")
    , ("a list of lists of arrays", "inner = push([], #[1, 2]); outer = push([], inner); return outer;")
    , ("an array of arrays in a list", "m = array(2, array(2, 5)); rows = push([], m); return get(get(get(rows, 0), 1), 0);")
    , ("an array in a struct in a list", "struct P { v: Array<Int, 2> }; ps = push([], P { v: #[3, 4] }); ps = push(ps, P { v: #[5, 6] }); return ps;")
    , ("a list of structs with arrays is used twice", "struct P { v: Array<Int, 2> }; impl Clone for P { }; ps = push([], P { v: #[3, 4] }); qs = clone(ps); qs = set(qs, 0, P { v: #[0, 0] }); return ps;")
    , ("a function takes and gives a struct with an array", "struct G { cells: Array<Int, 2> }; fn bump(g: G) -> G { return G { cells: set(g.cells, 0, get(g.cells, 0) + 1) }; }; return bump(bump(G { cells: #[1, 1] }));")
    , ("a function takes a list of arrays", "fn total(rows: List<Array<Int, 2>>) -> Int { s = 0; i = 0; while i < size(rows) [{ affirm i >= 0; affirm i <= size(rows); }] shrinks size(rows) - i { s = s + get(get(rows, i), 0) + get(get(rows, i), 1); i = i + 1; }; return s; }; return total(push(push([], #[1, 2]), #[3, 4]));")
    , ("a function gives a list of arrays", "fn make(n: Int) -> List<Array<Int, 2>> [{ affirm n >= 0; }] [{ }] { rows = []; i = 0; while i < n [{ affirm i >= 0; affirm i <= n; }] shrinks n - i { rows = push(rows, array(2, i)); i = i + 1; }; return rows; }; return make(4);")
    , ("a list is lent", "fn total(a: &List<Int>) -> Int { t = 0; i = 0; while i < size(a) [{ affirm i >= 0; affirm i <= size(a); }] shrinks size(a) - i { t = t + get(a, i); i = i + 1; }; return t; }; l = push(push([], 3), 4); return total(l) + total(l) + size(l);")
    , ("a value made for the call is lent", "fn total(a: &List<Int>) -> Int { return size(a); }; return total(push(push([], 1), 2)) + total([1]);")
    , ("an array is lent", "fn ends(a: &Array<Int, 4>) -> Int { return get(a, 0) + get(a, 3); }; x = #[1, 2, 3, 4]; return ends(x) + ends(x) + get(x, 1);")
    , ("an array is lent to a function that gives another", "fn bump(a: &Array<Int, 3>) -> Array<Int, 3> { return set(a, 0, get(a, 0) + 1); }; x = #[1, 2, 3]; x = bump(x); x = bump(x); return x;")
    , ("a struct that owns a list is lent", "struct S { xs: List<Int>, n: Int }; fn count(s: &S) -> Int { return size(s.xs) + s.n; }; s = S { xs: push(push([], 1), 2), n: 10 }; return count(s) + count(s) + size(s.xs);")
    , ("a lent struct gives a copy of a part", "struct S { xs: List<Int>, n: Int }; fn part(s: &S) -> List<Int> { return clone(s.xs); }; s = S { xs: push([], 1), n: 10 }; l = part(s); l = push(l, 2); return s.xs;")
    , ("a lent parameter is returned as a copy", "fn same(a: &List<Int>) -> List<Int> { return clone(a); }; l = push([], 5); m = same(l); m = push(m, 6); return l;")
    , ("a lent parameter is passed on, and to an owner", "fn inner(a: &List<Int>) -> Int { return size(a); }; fn outer(a: &List<Int>) -> Int { return inner(a) + inner(a) + size(a); }; fn owner(a: List<Int>) -> Int { return size(a); }; fn mixed(a: &List<Int>) -> Int { return owner(clone(a)) + size(a); }; l = push([], 1); return outer(l) + mixed(l);")
    , ("a lent parameter and an owned one are the same list", "fn both(a: &List<Int>, b: List<Int>) -> Int { return size(a) + size(push(b, 1)); }; l = push([], 1); return both(l, clone(l));")
    , ("a list that is lent and given in one call is not shared", "fn both(a: &List<Int>, b: List<Int>) -> Int { b = push(b, 9); b = push(b, 8); b = push(b, 7); return size(a) * 10 + size(b); }; l = push([], 1); return both(l, clone(l));")
    , ("an empty list that is lent is of the type of the parameter", "fn count(a: &List<Bool>) -> Int { return size(a); }; return count([]) + count([true]);")
    , ("a constant that is lent next to another list", "fn two(a: &List<Bool>, b: List<Int>) -> Int { return size(a) * 10 + size(b); }; return two([true, false], push([], 1)) + two([], push(push([], 1), 2));")
    , ("a constant struct that is lent", "struct S { xs: List<Int> }; fn count(s: &S) -> Int { return size(s.xs); }; return count(S { xs: [1, 2, 3] });")
    , ("a lent list in a loop", "fn total(a: &List<Int>) -> Int { return size(a); }; l = push(push([], 1), 2); n = 0; s = 0; while n < 1000 [{ affirm n >= 0; }] shrinks 1000 - n { s = s + total(l); n = n + 1; }; return s;")
    , ("a lent array that the caller then changes", "fn lead(a: &Array<Int, 2>) -> Int { return get(a, 0); }; x = #[1, 2]; a = lead(x); x = set(x, 0, 9); return a * 10 + lead(x);")
    , ("a function with a size lends", "fn count<n>(a: &Array<Int, n>) -> Int { return n; }; return count(#[1, 2, 3]) + count(array(2, 0));")
    , ("an array of lists", "a = array(3, push([], 1)); a = set(a, 1, push(push([], 2), 3)); return a;")
    , ("an array of lists is made over another", "a = array(2, push([], 1)); a = array(2, push([], 2)); return a;")
    , ("an array of lists is made over another in a loop", "n = 0; a = array(3, push([], 1)); while n < 5 [{ affirm n >= 0; }] shrinks 5 - n { a = array(3, push(push([], n), n)); n = n + 1; }; return a;")
    , ("an array of structs that own lists is made over another", "struct P { xs: List<Int> }; impl Clone for P { }; a = array(2, P { xs: push([], 1) }); a = array(2, P { xs: push([], 2) }); return a;")
    , ("an array of lists is read", "a = array(2, push(push([], 5), 6)); return size(get(a, 0)) + get(get(a, 1), 1);")
    , ("an array of lists is copied", "a = array(2, push([], 5)); c = clone(a); c = set(c, 0, push([], 9)); return a;")
    , ("an element of an array of lists is changed and the array is not", "a = array(2, push([], 1)); l = clone(get(a, 0)); l = push(l, 7); return a;")
    , ("an array of structs that own lists", "struct P { xs: List<Int>, n: Int }; impl Clone for P { }; a = array(2, P { xs: push([], 1), n: 7 }); a = set(a, 0, P { xs: [], n: 9 }); return a;")
    , ("an array of Boxes", "a = array(2, Box::new(5)); return Box::unbox(get(a, 1));")
    , ("an array of arrays of lists", "a = array(2, array(2, push([], 5))); return a;")
    , ("arrays of lists are compared", "return array(2, push([], 1)) = array(2, push([], 1));")
    , ("an array of lists is given and returned", "fn grow(a: Array<List<Int>, 2>) -> Array<List<Int>, 2> { return set(a, 1, push(clone(get(a, 1)), 9)); }; return grow(grow(array(2, [])));")
    , ("an array of lists is lent", "fn total(a: &Array<List<Int>, 2>) -> Int { return size(get(a, 0)) + size(get(a, 1)); }; a = array(2, push([], 1)); return total(a) + total(a) + size(a);")
    , ("a struct that has an array of lists", "struct H { items: Array<List<Int>, 2>, n: Int }; h = H { items: array(2, push([], 3)), n: 1 }; g = H { n: 2, ..h }; return g;")
    , ("an enum that has an array of lists", "enum Shape { Pair { xs: Array<List<Int>, 2> }, None }; s = Shape::Pair { xs: array(2, push([], 4)) }; return match s { Shape::Pair { xs: xs } => size(get(xs, 1)), Shape::None => 0 };")
    , ("a list of arrays of lists", "l = push(push([], array(2, push([], 1))), array(2, [])); return clone(get(l, 0));")
    , ("a Box of an array of lists", "b = Box::new(array(2, push([], 1))); return b;")
    , ("Array::boxed of lists", "b = Array::boxed(3, push([], 1)); b = set(b, 2, push(push([], 4), 5)); return b;")
    , ("Array::boxed of lists is copied", "b = Array::boxed(2, push([], 1)); c = clone(b); c = set(c, 0, []); return b;")
    , ("Array::boxed of structs", "struct P { xs: List<Int> }; impl Clone for P { }; a = Array::boxed(2, P { xs: push([], 1) }); return clone(get(a, 1).xs);")
    , ("a size parameter and an array of lists", "fn count<n>(a: Array<List<Int>, n>) -> Int { return n; }; return count(array(3, [])) + count(array(2, push([], 1)));")
    , ("a type parameter", "fn lead<T: Clone>(a: &List<T>) -> T [{ define s = size(a); rewrite eqToGtZero s; affirm s > 0; }] [{ }] { return clone(get(a, 0)); }; return lead(push([], 7)) + 1;")
    , ("a type parameter, once for each type", "fn lead<T: Clone>(a: &List<T>) -> T [{ define s = size(a); rewrite eqToGtZero s; affirm s > 0; }] [{ }] { return clone(get(a, 0)); }; return lead(push([], 7)) + size(lead(push([], push([], 1)))) + size(lead(push([], push(push([], 2), 3))));")
    , ("a type parameter of a Bool and of a list", "fn id<T>(a: T) -> T { return a; }; l = id(push([], 3)); return id(l) = id(push([], 3)) ;")
    , ("a type parameter owned and lent", "fn twice<T: Clone>(a: &T) -> Array<T, 2> { return array(2, clone(a)); }; fn wrap<T>(a: T) -> Box<T> { return Box::new(a); }; return twice(wrap(push([], 5)));")
    , ("two type parameters", "fn pick<A, B>(a: A, b: B) -> B { return b; }; return pick(1, push([], 3));")
    , ("a function passes on its type", "fn count<T>(a: &List<T>) -> Int { return size(a); }; fn twice<T>(a: &List<T>) -> Int { return count(a) + count(a); }; return twice(push([], 1)) + twice(push([], true)) + twice([[1]]);")
    , ("a type parameter makes a list of structs", "struct P { xs: List<Int> }; impl Clone for P { }; fn mk<T: Clone>(x: T, n: Int) -> List<T> [{ define s = n; affirm s >= 0; }] [{ }] { out = []; i = 0; while i < n [{ affirm i >= 0; affirm i <= n; }] shrinks n - i { out = push(out, clone(x)); i = i + 1; }; return out; }; return mk(P { xs: push([], 4) }, 3);")
    , ("a type and a size together", "fn fill<T: Clone, n>(a: &Array<T, n>, x: T) -> Array<T, n> [{ define k = n; rewrite eqToGtZero k; affirm k > 0; }] [{ }] { return set(clone(a), 0, x); }; l = fill(array(3, push([], 1)), push(push([], 7), 8)); b = fill(#[true, true], false); return l;")
    , ("a bounded type parameter that is a list", "fn same<T: Eq>(a: T, b: T) -> Bool { return a = b; }; return same(push([], 1), push([], 1));")
    , ("a nested function with a type parameter of the outer one's name", "fn outer<T: Copy>(x: T) -> Int { fn inner<T>(y: T) -> List<T> { return push([], y); }; l = inner([1]); return size(l); }; return outer(3);")
    , ("the element replace takes out of a list in a copy, with a Clone of the program's own", "struct P { v: Int }; impl Clone for P { fn clone(self: &Self) -> Self [{ }] [{ affirm return = self; }] { writeByte(toByte(67)); return P { v: self.v }; }; }; fn r<T: Clone>(l: List<T>, x: T) -> T [{ affirm size(l) = 1; }] [{ }] { p = replace(l, 0, x); return p.1; }; return r(push([], P { v: 1 }), P { v: 2 }).v;")
    , ("a word compared through a bound, in a set", "s = HashSet::new().insert(3).insert(4).insert(3); return s.size();")
    , ("a Box of an array compared and cloned through bounds", "fn same<T: Eq>(a: &T, b: &T) -> Bool { return a = b; }; fn dup<T: Clone>(a: &T) -> T { return Clone::clone(a); }; a = Array::boxed(3, 7); b = dup(a); return same(a, b);")
    , ("a word and a struct with a written Clone cloned through a bound", "struct C { v: Int }; impl Clone for C { fn clone(self: &Self) -> Self [{ }] [{ affirm return = self; }] { return C { v: self.v }; }; }; fn dup<T: Clone>(a: &T) -> T { return a.clone(); }; return dup(4) + dup(C { v: 1 }).v;")
    , ("sequence functions through bounds on a list, an array and a Box of an array", "fn read<S: Sequence<Int>>(s: &S) -> Int [{ affirm size(s) > 0; }] [{ }] { return size(s) + get(s, 0); }; fn grow<S: Sequence<Int> + Growable<Int>>(s: S) -> Int { t = push(s, 5); return size(t) + get(t, 0); }; return read(push([], 2)) + read(#[3, 4]) + read(Array::boxed(2, 6)) + grow(push([], 1));")
    , ("sequence functions through bounds on a Box of an array of a size", "fn read<S: Sequence<Int>>(s: &S) -> Int [{ affirm size(s) > 1; }] [{ }] { return size(s) + get(s, 1); }; fn put<S: Sequence<Int>>(s: S) -> S [{ affirm size(s) > 1; }] [{ }] { return s.set(1, 9); }; c = put(Box::new(#[1, 2, 3, 4])); return read(c) * 10 + get(c, 1);")
    , ("a function with a type calls itself", "fn f<T>(a: T, n: Int) -> Int [{ define k = n; affirm k >= 0; }] [{ }] shrinks n { if n = 0 { return 0; }; return 1 + f(a, n - 1); }; return f(push([], 2), 3);")
    , ("a function with two types calls itself with them swapped", "fn f<A, B>(a: A, b: B, n: Int) -> Int [{ define k = n; affirm k >= 0; }] [{ }] shrinks n { if n = 0 { return 0; }; return 1 + f(b, a, n - 1); }; return f(1, push([], 2), 3);")
    , ("a struct for a type", "struct Pair<T> { a: T, b: T }; p = Pair<Int> { a: 1, b: 2 }; return p.a + p.b;")
    , ("a struct with a small letter as a type", "struct point { x: Int }; struct Holder<T> { value: T }; fn x<U>(h: &Holder<U>) -> Int { return 1; }; h = Holder<point> { value: point { x: 1 } }; return h.value.x + x(h);")
    , ("a struct for a type that owns", "struct Pair<T> { a: T, b: T }; return Pair<List<Int>> { a: push([], 1), b: push(push([], 2), 3) };")
    , ("a function over structs of any type", "struct Pair<T> { a: T, b: T }; fn swap<U: Clone>(p: &Pair<U>) -> Pair<U> { return Pair<U> { a: clone(p.b), b: clone(p.a) }; }; q = swap(Pair<List<Int>> { a: push([], 1), b: push(push([], 2), 3) }); r = swap(Pair<Bool> { a: true, b: false }); return q;")
    , ("a struct of a struct, both with the type", "struct Pair<T> { a: T, b: T }; struct Wrap<T> { inner: Pair<T>, tag: Int }; fn mk<T>(x: T, y: T) -> Wrap<T> { return Wrap<T> { inner: Pair<T> { a: x, b: y }, tag: 7 }; }; return mk(push([], 1), push([], 2));")
    , ("a struct with a type is copied and updated", "struct Pair<T> { a: T, b: T }; a = Pair<List<Int>> { a: push([], 1), b: [] }; b = Pair<List<Int>> { b: push([], 9), ..clone(a) }; return a;")
    , ("a struct with a type in an array, a list and a Box", "struct Pair<T> { a: T, b: T }; impl<T> Clone for Pair<T> { }; l = push([], Pair<Int> { a: 1, b: 2 }); a = array(2, Pair<List<Int>> { a: push([], 4), b: [] }); b = Box::new(Pair<Int> { a: 5, b: 6 }); return a;")
    , ("a struct with a type and a size", "struct Vec<T, n> { cells: Array<T, n>, used: Int }; fn capacity<T, m>(v: &Vec<T, m>) -> Int { return m + v.used; }; return capacity(Vec<Int, 3> { cells: #[1, 2, 3], used: 1 }) * 10 + capacity(Vec<Bool, 2> { cells: #[true, false], used: 0 });")
    , ("a struct with a Box of an array of its type", "struct Holder<T> { items: Box<Array<T>>, len: Int }; fn holder<T: Clone>(x: T, n: Int) -> Holder<T> [{ define s = n; rewrite eqToGtZero s; affirm s > 0; }] [{ affirm size(return.items) = n; }] { return Holder<T> { items: Array::boxed(n, x), len: n }; }; fn at<T: Clone>(h: &Holder<T>, i: Int) -> T [{ define s = size(h.items); affirm i >= 0; affirm i < s; }] [{ }] { return clone(get(h.items, i)); }; h = holder(push([], 5), 3); g = holder(true, 2); return at(h, 2);")
    , ("a struct with a type holds itself in a Box", "struct Node<T> { value: T, next: List<Node<T>> }; n = Node<List<Int>> { value: push([], 1), next: push([], Node<List<Int>> { value: [], next: [] }) }; return n;")
    , ("a type that nothing decides", "fn nil<T>() -> List<T> { return []; }; return size(nil());")
    , ("a size parameter", "fn dot<n>(a: Array<Int, n>, b: Array<Int, n>) -> Int { total = 0; i = 0; while i < n [{ affirm i >= 0; affirm i <= n; }] shrinks n - i { total = total + get(a, i) * get(b, i); i = i + 1; }; return total; }; return dot(#[1, 2, 3], #[4, 5, 6]) + dot(#[2], #[5]);")
    , ("a size parameter, once for each size", "fn count<n>(a: Array<Int, n>) -> Int { return n; }; return count(#[1, 2, 3]) * 100 + count(array(4, 0)) * 10 + count(#[]);")
    , ("a size parameter makes an array", "fn ones<n>(a: Array<Int, n>) -> Array<Int, n> { return array(n, 1); }; return ones(#[7, 8, 9]);")
    , ("an array of the size of a parameter is set", "fn ones<n>(a: Array<Int, n>) -> Array<Int, n> [{ define k = n; rewrite eqToGtZero k; affirm k > 0; }] [{ }] { b = array(n, 1); b = set(b, 0, 5); return b; }; return ones(#[7, 8, 9]);")
    , ("two size parameters", "fn grid<n, m>(a: Array<Array<Int, n>, m>) -> Int { return n * 10 + m; }; return grid(array(3, array(2, 0)));")
    , ("a function passes on its size", "fn count<n>(a: Array<Int, n>) -> Int { return n; }; fn outer<m>(a: Array<Int, m>) -> Int { return count(a) + count(#[1, 2]); }; return outer(#[1]) + outer(#[1, 2, 3]);")
    , ("a function with a size calls itself", "fn count<n>(a: Array<Int, n>, k: Int) -> Int [{ define z = k; affirm z >= 0; }] [{ }] shrinks k { if k = 0 { return n; }; return count(a, k - 1); }; return count(#[1, 2, 3], 4);")
    , ("a size parameter with a Box", "fn f<n>(a: Array<Int, n>, b: Box<Array<Int, n>>) -> Int { return size(b) + n; }; return f(#[1, 2], Box::new(#[3, 4]));")
    , ("a size parameter and the unsizing conversion", "fn mk<n>(a: Array<Int, n>) -> Box<Array<Int>> { return Box::new(a); }; x = mk(#[1, 2, 3]); return size(x) * 2;")
    , ("a function with a size whose name is assigned elsewhere", "fn count<n>(a: Array<Int, n>) -> Int { return n; }; fn other() -> Int { count = 1; return count; }; return count(#[1]) + other();")
    , ("a struct with a size", "struct P<n> { id: Int, body: Array<Int, n> }; p = P<3> { id: 7, body: #[1, 2, 3] }; return p.id + size(p.body) + get(p.body, 2);")
    , ("a size that no field uses is the size of an Int", "struct Tag<n> { x: Int }; fn width<m>(p: Tag<m>) -> Int { return m; }; return width(Tag<9223372036854775807> { x: 0 });")
    , ("a struct with a size is printed", "struct P<n> { id: Int, body: Array<Int, n> }; return P<2> { id: 1, body: #[5, 6] };")
    , ("a function over structs of every size", "struct P<n> { id: Int, body: Array<Int, n> }; fn total<m>(p: P<m>) -> Int { s = p.id; i = 0; while i < m [{ affirm i >= 0; affirm i <= m; }] shrinks m - i { s = s + get(p.body, i); i = i + 1; }; return s; }; return total(P<3> { id: 7, body: #[1, 2, 3] }) + total(P<1> { id: 1, body: #[10] });")
    , ("a struct made in a function that has the size", "struct P<n> { id: Int, body: Array<Int, n> }; fn blank<m>(a: Array<Int, m>) -> P<m> { return P<m> { id: m, body: array(m, 0) }; }; return blank(#[1, 2]);")
    , ("a struct of a struct, both with the size", "struct I<n> { cells: Array<Int, n> }; struct O<n> { tag: Int, inner: I<n> }; fn w<m>(o: O<m>) -> Int { return m * 10 + o.tag; }; return w(O<2> { tag: 4, inner: I<2> { cells: #[1, 2] } });")
    , ("a struct with a size is updated", "struct P<n> { id: Int, body: Array<Int, n> }; a = P<2> { id: 1, body: #[5, 6] }; b = P<2> { id: 9, ..a }; return b;")
    , ("a struct with a size in a Box and a list", "struct P<n> { id: Int, body: Array<Int, n> }; b = Box::new(P<2> { id: 1, body: #[5, 6] }); l = push([], P<2> { id: 2, body: #[7, 8] }); return b.id + size(b.body) + get(l, 0).id;")
    , ("structs with sizes are compared", "struct P<n> { id: Int, body: Array<Int, n> }; impl<n> Eq for P<n> { }; return P<2> { id: 1, body: #[1, 2] } = P<2> { id: 1, body: #[1, 2] };")
    , ("a size parameter and a struct", "struct S { a: Array<Int, 2> }; fn count<n>(a: Array<Int, n>) -> Int { return n; }; s = S { a: #[1, 2] }; return count(s.a);")
    , ("a Box of an Int", "b = Box::new(5); return Box::unbox(b) + 1;")
    , ("a Box of a Bool", "return Box::unbox(Box::new(true));")
    , ("a Box of a list", "b = Box::new(push([], 4)); l = Box::unbox(b); return size(l);")
    , ("a Box of a Box", "b = Box::new(Box::new(3)); c = Box::unbox(b); return Box::unbox(c);")
    , ("a Box of an array", "b = Box::new(#[1, 2, 3]); return b;")
    , ("a Box of an array is read", "a = Box::new(#[1, 2, 3]); return last(a) + first(a) + get(a, 1) + size(a);")
    , ("a Box of an array is set", "b = Box::new(#[1, 2, 3]); b = set(b, 0, 9); return b;")
    , ("a Box of an array is copied", "b = Box::new(#[1, 2, 3]); c = clone(b); b = set(b, 0, 9); return get(b, 0) * 10 + get(c, 0);")
    , ("a Box of an array of arrays", "b = Box::new(array(2, #[1, 2])); return get(get(Box::unbox(b), 1), 0);")
    , ("Array::boxed", "a = Array::boxed(3, 1); return a;")
    , ("Array::boxed of no elements", "a = Array::boxed(0, 5); return size(a);")
    , ("Array::boxed with a size the program computes", "n = 2 + 1; a = Array::boxed(n, 4); return a;")
    , ("Array::boxed of arrays", "a = Array::boxed(3, #[1, 2]); a = set(a, 1, #[7, 8]); return get(get(a, 1), 0) + size(a);")
    , ("Array::boxed of Bools", "a = Array::boxed(2, true); a = set(a, 0, false); return a;")
    , ("Array::boxed of zeros", "n = 4; return Array::boxed(n, 0);")
    , ("Array::boxed is set in place", "b = Array::boxed(5, 3); b = set(b, 2, 40); return get(b, 2) + get(b, 4) + size(b);")
    , ("a Box with its size is a copy", "a = Array::boxed(3, 1); b = clone(a); a = set(a, 0, 5); return get(a, 0) + get(b, 0);")
    , ("last of a Box with its size", "a = Array::boxed(4, 1); a = set(a, 3, 8); return last(a);")
    , ("equal Boxes with their size", "a = Array::boxed(2, 2); b = Array::boxed(2, 2); return a = b;")
    , ("unequal Boxes with their size", "a = Array::boxed(2, 2); b = Array::boxed(3, 2); return a != b;")
    , ("equal Boxes of a size and of any size", "fn same(a: Box<Array<Int>>, b: Box<Array<Int>>) -> Bool { return a = b; }; return same(Box::new(#[2, 2]), Array::boxed(2, 2));")
    , ("a Box of a size is given as one of any size", "fn total(a: Box<Array<Int>>) -> Int { return size(a) * 2; }; t = Box::new(#[1, 2, 3]); return total(clone(t)) + size(t);")
    , ("it is given more than once", "fn n(a: Box<Array<Int>>) -> Int { return size(a); }; return n(Box::new(#[1])) * 100 + n(Box::new(#[1, 2])) * 10 + n(Array::boxed(3, 0));")
    , ("it is returned", "fn wide() -> Box<Array<Int>> { return Box::new(#[5, 6]); }; a = wide(); return a;")
    , ("it is returned from a function that is given one", "fn id(a: Box<Array<Int>>) -> Box<Array<Int>> { return a; }; return id(Box::new(#[5, 6]));")
    , ("it is assigned over one", "a = Array::boxed(2, 0); a = Box::new(#[1, 2, 3]); return size(a);")
    , ("in a loop", "fn sum(a: Box<Array<Int>>) -> Int [{ define s = size(a); affirm s >= 0; }] [{ }] { t = 0; i = 0; while i < size(a) [{ affirm i >= 0; affirm i <= size(a); }] shrinks size(a) - i { t = t + get(a, i); i = i + 1; }; return t; }; return sum(Box::new(#[1, 2, 3, 4])) + sum(Array::boxed(5, 2));")
    , ("in a struct", "struct S { a: Box<Array<Int>>, n: Int }; s = S { a: Array::boxed(3, 9), n: 1 }; return s;")
    , ("in a struct, from a Box of a size", "struct S { a: Box<Array<Int>>, n: Int }; s = S { a: Box::new(#[1, 2, 3]), n: 1 }; return size(s.a) + s.n;")
    , ("in an enum", "enum E { A { a: Box<Array<Int>> }, B }; e = E::A { a: Array::boxed(3, 4) }; return match e { E::A { a: a } => size(a), E::B => 0 };")
    , ("in a list", "l = push(push([], Array::boxed(2, 5)), Array::boxed(3, 6)); return size(get(l, 1)) + size(l);")
    , ("a list of them is copied", "l = push([], Array::boxed(2, 5)); m = clone(l); l = push(l, Array::boxed(1, 1)); return m;")
    , ("a struct with one is copied", "struct S { a: Box<Array<Int>> }; impl Clone for S { }; s = S { a: Array::boxed(2, 5) }; t = clone(s); return t.a = s.a;")
    , ("a result that is one is printed", "struct S { a: Box<Array<Int>>, n: Int }; return S { a: Array::boxed(2, 5), n: 3 };")
    , ("a Box of a struct that has one", "struct S { a: Box<Array<Int>> }; b = Box::new(S { a: Array::boxed(2, 5) }); return size(b.a);")
    , ("an impl of a trait for one returns a reference to an element", "trait MySeq<E> { fn size(self: &Self) -> Int [{ }] [{ affirm return >= 0; }]; fn getRef(self: &Self, i: Int) -> &E from self [{ affirm i >= 0; affirm i < size(self); }] [{ }]; }; impl MySeq<Int> for Box<Array<Int>> { fn size(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return size(self); }; fn getRef(self: &Self, i: Int) -> &Int from self [{ affirm i >= 0; affirm i < size(self); }] [{ }] { return &get(self, i); }; }; b = Array::boxed(3, 7); r = MySeq::getRef(b, 1); return *r;")
    ]

-- `impl<T> Pair<T> { ... }`: a function of the impl is made for each list of types and sizes it is called with
genericImplPrograms :: [(String, String)]
genericImplPrograms =
    [ ("a bounded sequence impl with getRef, called through a bound", "trait Sq<E> { fn size(self: &Self) -> Int [{ }] [{ affirm return >= 0; }]; fn get(self: &Self, i: Int) -> E [{ affirm i >= 0; affirm i < size(self); }] [{ }]; fn getRef(self: &Self, i: Int) -> &E from self [{ affirm i >= 0; affirm i < size(self); }] [{ }]; }; struct Two<T> { a: T, b: T }; impl<T: Clone> Sq<T> for Two<T> { fn size(self: &Self) -> Int [{ }] [{ affirm return = 2; }] { return 2; }; fn get(self: &Self, i: Int) -> T [{ affirm i >= 0; affirm i < size(self); }] [{ }] { if i = 0 { return clone(self.a); }; return clone(self.b); }; fn getRef(self: &Self, i: Int) -> &T from self [{ affirm i >= 0; affirm i < size(self); }] [{ }] { if i = 0 { return &self.a; }; return &self.b; }; }; fn second<S: Sq<E>, E: Clone>(s: &S) -> E [{ affirm size(s) >= 2; }] [{ }] { r = s.getRef(1); return clone(*r); }; t = Two<Int> { a: 4, b: 5 }; return second(t) * 10 + t.get(0) + *t.getRef(1);")
    , ("a function of an impl with its own parameters", "struct S { x: Int }; impl S { fn f<n>(a: Array<Int, n>) -> Int { return n; }; fn id<T>(a: T) -> T { return a; }; }; return S::f(#[1, 2, 3]) * 10 + S::id(4);")
    , ("a method of a struct with a type", "struct Box2<T> { a: T, b: T }; impl<T: Clone> Box2<T> { fn first(self: &Self) -> T { return clone(self.a); }; fn swap(self: Self) -> Self { return Self { a: self.b, b: self.a }; }; }; x = Box2<Int> { a: 1, b: 2 }.swap(); return x.first() * 10 + x.b;")
    , ("for lists that own things", "struct Box2<T> { a: T, b: T }; impl<T> Clone for Box2<T> { }; impl<T: Clone> Box2<T> { fn first(self: &Self) -> T { return clone(self.a); }; fn swap(self: Self) -> Self { return Self { a: self.b, b: self.a }; }; }; x = Box2<List<Int>> { a: push([], 1), b: push(push([], 2), 3) }; y = x.clone().swap(); return size(x.first()) * 10 + size(y.first());")
    , ("for two types at once", "struct Box2<T> { a: T, b: T }; impl<T: Clone> Box2<T> { fn first(self: &Self) -> T { return clone(self.a); }; }; l = Box2<List<Int>> { a: push([], 1), b: [] }; i = Box2<Int> { a: 4, b: 5 }; return size(l.first()) + i.first();")
    , ("a size of the impl", "struct Packet<n> { cells: Array<Int, n>, tag: Int }; impl<n> Packet<n> { fn count(self: &Self) -> Int { return n + self.tag; }; fn bump(self: Self) -> Self { return Self { tag: self.tag + 1, ..self }; }; fn twice(self: Self) -> Int { return self.bump().bump().count(); }; }; return Packet<3> { cells: #[1, 2, 3], tag: 10 }.twice() + Packet<2> { cells: #[1, 2], tag: 0 }.count();")
    , ("a type and a size", "struct Row<T, n> { cells: Array<T, n> }; impl<T: Clone, n> Row<T, n> { fn width(self: &Self) -> Int { return n; }; fn head(self: &Self) -> T [{ affirm n > 0; }] [{ }] { return clone(get(self.cells, 0)); }; }; r = Row<Int, 3> { cells: #[7, 8, 9] }; return r.head() + r.width() * 10;")
    , ("a function without self, through Self", "struct Pair<A, B> { a: A, b: B }; impl<X: Clone, Y: Clone> Pair<X, Y> { fn make(x: X, y: Y) -> Self { return Self { a: x, b: y }; }; fn again(self: &Self) -> Self { return Self::make(clone(self.a), clone(self.b)); }; fn flip(self: &Self) -> Pair<Y, X> { return Pair<Y, X> { a: clone(self.b), b: clone(self.a) }; }; }; q = Pair::make(push([], 4), true).again().flip(); return size(q.b) + 10;")
    , ("methods with bounds of their own beside the impl's", "trait Show { fn show(self: &Self) -> Int [{ }] [{ affirm return >= 0; }]; }; trait Size { fn measure(self: &Self) -> Int [{ }] [{ affirm return >= 0; }]; }; struct Cell { v: Int }; impl Show for Cell { fn show(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 1; }; }; impl Size for Cell { fn measure(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 2; }; }; impl Size for List<Int> { fn measure(self: &List<Int>) -> Int [{ }] [{ affirm return >= 0; }] { return size(self); }; };  struct Pair<T> { a: T, b: T }; impl<T: Show> Pair<T> { fn both(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return self.a.show() + self.b.show(); }; fn with<U: Size>(self: &Self, u: &U) -> Int [{ }] [{ affirm return >= 0; }] { return self.both() + u.measure(); }; fn take<U: Size>(self: Self, u: U) -> Int [{ }] [{ affirm return >= 0; }] { fn inner(x: Int) -> Int [{ affirm x >= 0; }] [{ affirm return >= 0; }] { return x + 1; }; return inner(self.a.show() + u.measure()); }; fn make<U: Size>(a: T, b: T, u: &U) -> Self { return Self { a: a, b: b }; }; }; p = Pair::make(Cell { v: 0 }, Cell { v: 1 }, push([], 9)); x = p.with(push(push([], 1), 2)); y = Pair::with(p, Cell { v: 4 }); z = p.take(push([], 5)); return x * 100 + y * 10 + z;")
    , ("a method with bounds that updates self and keeps what it is given", "trait Show { fn show(self: &Self) -> Int [{ }] [{ affirm return >= 0; }]; }; trait Size { fn measure(self: &Self) -> Int [{ }] [{ affirm return >= 0; }]; }; struct Cell { v: Int }; impl Show for Cell { fn show(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 1; }; }; impl Size for Cell { fn measure(self: &Self) -> Int [{ }] [{ affirm return >= 0; }] { return 2; }; }; impl Size for List<Int> { fn measure(self: &List<Int>) -> Int [{ }] [{ affirm return >= 0; }] { return size(self); }; };  struct Bag<U> { n: Int, last: List<U> }; impl<U> Bag<U> { fn put<V: Size>(self: &mut Self, v: &V, u: U) -> Int writes(self) [{ }] [{ }] { (*self).n = (*self).n + v.measure(); (*self).last = push([], u); return 0; }; }; b = Bag<List<Int>> { n: 0, last: [] }; Bag::put(&mut b, push([], 1), push([], 7)); Bag::put(&mut b, Cell { v: 0 }, push(push([], 8), 9)); return b.n * 10 + size(b.last);")
    , ("a generic enum with impl, Self::Variant contracts, Clone, Copy, and Eq", "enum Poll<T> { Ready { value: T }, Pending }; impl<T: Clone> Clone for Poll<T> { }; impl<T> Copy for Poll<T> { }; impl<T: Eq> Eq for Poll<T> { }; impl<T> Poll<T> { fn isReady(self: &Self) -> Bool [{ }] [{ affirm return = (self is Self::Ready); }] { return self is Self::Ready; }; fn ready(v: T) -> Self [{ }] [{ affirm return is Self::Ready; }] { return Self::Ready { value: v }; }; fn pending() -> Self [{ }] [{ affirm return is Self::Pending; }] { return Self::Pending; }; }; p1 = Poll::ready(21); p2 = clone(p1); p2b = p1; let p3: Poll<Int> = Poll::pending(); if p1 = p2 && p1 = p2b && p1 != p3 && p1.isReady() && !p3.isReady() { return (p1 as Poll::Ready).value + (p2 as Poll::Ready).value; }; return 0;")
    , ("a generic enum with owned List fields, Clone, Eq, and size parameter", "enum Either<L, R> { Left { left: L }, Right { right: R } }; impl<L: Clone, R: Clone> Clone for Either<L, R> { }; impl<L: Eq, R: Eq> Eq for Either<L, R> { }; enum Fixed<T, n> { Full { data: Array<T, n> }, Empty }; e1 = Either<List<Int>, Int>::Left { left: [10, 20] }; e2 = clone(e1); f1 = Fixed<Int, 2>::Full { data: Array::fromList([5, 7]) }; let f2: Fixed<Int, 2> = Fixed::Empty; sum = match e1 { Either::Left { left: xs } => get(xs, 0) + get(xs, 1), Either::Right { right: r } => r }; arrSum = match f1 { Fixed::Full { data: a } => get(a, 0) + get(a, 1), Fixed::Empty => 0 }; if e2 is Either::Left && f2 is Fixed::Empty { return sum + arrSum; }; return 0;")
    , ("a recursive generic enum through Box and a linear generic enum", "enum Tree<T> { Leaf { v: T }, Branch { l: Box<Tree<T>>, r: Box<Tree<T>> } }; fn sumTree(t: &Tree<Int>) -> Int ~ { return match t { Tree::Leaf { v: v } => v, Tree::Branch { l: l, r: r } => sumTree(&*l) + sumTree(&*r) }; }; linear enum Resource<T> { Held { v: T }, Closed }; impl<T> Resource<T> { fn finish(self: Self, def: T) -> T { return match self { Self::Held { v: v } => v, Self::Closed => def }; }; }; t = Tree::Branch { l: Box::new(Tree::Leaf { v: 10 }), r: Box::new(Tree::Leaf { v: 12 }) }; r = Resource::Held { v: 20 }; return sumTree(&t) + r.finish(0);")
    ]

-- Programs over the library list of examples/vec.tersus (`vecLibrary`, written out in the program). Run with the checks of the runtime on, they show that
-- the arrays it grows, the elements it moves and the Vecs it holds are each freed once.
vecPrograms :: [(String, String)]
vecPrograms =
    [ ("pushed and read", "v = Vec::new(0).push(5).push(6); return v.get(0) * 10 + v.get(1);")
    , ("pushed past its capacity", loop 10 "0" "v = v.push(i * i);" ++ "return size(v) + v.get(9);")
    , ("pushed past it again and again", loop 300 "0" "v = v.push(i);" ++ "return size(v) + v.get(299);")
    , ("set and popped", "v = Vec::new(false).push(true).push(false).set(0, true).pop(); return size(v);")
    , ("a copy is a Vec of its own", "a = Vec::new(0).push(1); b = a.clone().set(0, 7); return a.get(0) * 10 + b.get(0);")
    , ("of lists", loop 9 "push([], 0)" "v = v.push(push(push([], i), i));" ++ "return size(v.get(8)) + size(v);")
    , ("of lists, one taken out", "rows = Vec::new(push([], 0)).push(push(push([], 4), 5)); r = rows.get(0); return size(r) + size(rows.data);")
    , ("of Vecs", "g = Vec::new(Vec::new(0)).push(Vec::new(0).push(8).push(9)); return size(g.get(0));")
    , ("of Vecs that grow", "g = Vec::new(Vec::new(0)); i = 0; while i < 9 [{ affirm i >= 0; affirm i <= 9; affirm size(g) = i; }] shrinks 9 - i { g = g.push(Vec::new(i).push(i)); i = i + 1; }; return size(g) + size(g.get(8));")
    , ("of structs that own a list", "struct P { n: Int, xs: List<Int> }; impl Clone for P { }; ps = Vec::new(P { n: 0, xs: [] }).push(P { n: 3, xs: push([], 1) }); p = ps.get(0); return p.n + size(p.xs);")
    , ("in a struct", "struct Bag { items: Vec<Int>, tag: Int }; b = Bag { items: Vec::new(0).push(4), tag: 2 }; return b.tag + size(b.items);")
    , ("in a list", "l = push(push([], Vec::new(0).push(1)), Vec::new(5)); return size(l);")
    , ("one function for Vecs of the program's own Sequence", total ++ "return total(Vec::new(0).push(10).push(20).push(30)) * 100 + total(Vec::new(0).push(7));")
    , ("for sequences of lists", "fn lens<S: Sequence<List<Int>>>(s: &S) -> Int [{ }] [{ }] { n = 0; i = 0; while i < size(s) [{ affirm i >= 0; affirm i <= size(s); }] shrinks size(s) - i { n = n + size(get(s, i)); i = i + 1; }; return n; }; v = Vec::new(push([], 0)).push(push(push([], 4), 5)); l = push(push([], push([], 1)), push(push([], 2), 3)); return lens(v);")
    , ("for a sequence that grows", "fn add<S: Sequence<Int> + Growable<Int>>(s: S, x: Int) -> S [{ }] [{ affirm size(return) = size(s) + 1; }] { return push(s, x); }; v = add(add(Vec::new(0), 4), 5); return size(v) * 10 + v.get(1);")
    , ("made and dropped in a loop", "t = 0; i = 0; while i < 1000 [{ affirm i >= 0; }] shrinks 1000 - i { v = Vec::new(push([], i)).push(push([], i)).push(push([], 7)); t = t + size(v); i = i + 1; }; return t;")
    ]
  where
    total = "fn total<S: Sequence<Int>>(s: &S) -> Int [{ }] [{ }] { sum = 0; i = 0; while i < size(s) [{ affirm i >= 0; affirm i <= size(s); }] shrinks size(s) - i { sum = sum + get(s, i); i = i + 1; }; return sum; }; "
    -- A Vec made with the filler and pushed to by the statement `n` times
    loop n filler step =
        "v = Vec::new(" ++ filler ++ "); i = 0; while i < " ++ show (n :: Int) ++ " [{ affirm i >= 0; affirm i <= " ++ show n ++ "; affirm size(v) = i; }] shrinks " ++ show n ++ " - i { " ++ step ++ " i = i + 1; }; "

controlPrograms :: [(String, String)]
controlPrograms =
    [ ("comparisons", "a = 3; b = 5; return a < b;")
    , ("equality of booleans", "a = 3 < 5; b = 4 < 2; return a = b;")
    , ("inequality", "a = 3; return a != 3;")
    , ("branch", "a = 3; if a > 2 { a = a * 10; } else { a = 0; }; return a;")
    , ("while loop", "i = 0; s = 0; while i < 10 shrinks 10 - i { s = s + i; i = i + 1; }; return s;")
    , ("no return", "x = 1 + 2;")
    , ("a return that is not reached", "if false { return 1; };")
    , ("a return in a branch that is not taken", "x = 3; if x > 5 { return 1; };")
    , ("a return in a branch that is taken", "x = 3; if x < 5 { return 1; };")
    , ("a return in a loop that is not reached", "x = 3; while x < 3 shrinks 3 - x { return 1; };")
    , ("a boolean return in a branch that is not taken", "x = 3; if x > 5 { return true; };")
    , ("and", "a = 3; b = 5; return a < b && b < 9;")
    , ("or and not", "a = 3; return !(a > 5) || a = 3 && false;")
    , ("a connective does not evaluate what it does not need", "a = 0; return a != 0 && 10 / a > 1;")
    , ("a loop with two tests", "i = 0; s = 0; while i < 10 && s < 20 shrinks 10 - i { s = s + i * 2; i = i + 1; }; return s;")
    , ("a loop with an or", "i = 0; while i < 3 || i < 5 [{ affirm i >= 0; affirm i <= 5; }] shrinks 5 - i { i = i + 1; }; return i;")
    , ("a connective in a returned value", "a = 2; b = 7; return !(a > b) && (a < 3 || b < 3);")
    , ("recursion", "fn fact(n: Int) -> Int [{ affirm n >= 0; }] shrinks n { if n = 0 { return 1; }; return n * fact(n - 1); }; return fact(10);")
    , ("boolean result", "fn even(n: Int) -> Bool { return n % 2 = 0; }; return even(10);")
    , ("boolean parameter", "fn pick(c: Bool, a: Int, b: Int) -> Int { if c { return a; }; return b; }; return pick(1 < 2, 10, 20);")
    ]

referencePrograms :: [(String, String)]
referencePrograms =
    [ ("shared reference copied out of a slot before freeing the block", "fn f(n: Int) -> Int { (p, b) = Addr::alloc(1); b = Addr::write(p, 0, &n, b); r = Addr::get(p, 0, b); b = Addr::dropValue(p, 0, b); d = Addr::free(p, b); return *r + d; }; return f(12);")
    , ("update reference taken out of a slot before writing", "fn f(c: Int) -> Int { x = 3; (p, b) = Addr::alloc(1); b = Addr::write(p, 0, &mut x, b); (r, b) = Addr::take(p, 0, b); d = Addr::free(p, b); *r = 8; return x + d; }; return f(0);")
    ] ++ referenceHolderPrograms ++ callWritebackPrograms

referenceHolderPrograms :: [(String, String)]
referenceHolderPrograms =
    [ ("a reference to a local is read", "x = 1; r = &x; return *r;")
    , ("a reference to a local is updated through", "x = 1; r = &mut x; *r = 41; return x;")
    , ("a reference is given on", "x = 1; r = &x; q = r; return *q;")
    , ("a read twice through one reference", "x = 1; r = &mut x; *r = *r + 1; *r = *r + 1; return x;")
    , ("a reference to a field is read", "struct P { a: Int, b: Int }; p = P { a: 1, b: 7 }; r = &p.b; return *r;")
    , ("a field's value is read through a reference into a local", "struct P { a: Int, b: Int }; p = P { a: 1, b: 7 }; r = &p.b; s = *r; return s;")
    , ("a field is updated through a reference", "struct P { a: Int, b: Int }; p = P { a: 1, b: 2 }; r = &mut p; (*r).b = 41; return p.b;")
    , ("a reference to an element is updated through", "xs = [10, 20, 30]; r = &mut get(xs, 1); *r = 41; return get(xs, 0) + get(xs, 1);")
    , ("a reborrow reads what the first reference is to", "x = 4; r = &x; s = &*r; return *s;")
    , ("a local reference is given to a read parameter", "fn id(n: &Int) -> Int { return n; }; x = 4; r = &x; return id(r);")
    , ("a reference to a list is given to a read parameter", "fn sz(a: &List<Int>) -> Int { return size(a); }; xs = [1, 2, 3]; r = &xs; return sz(r);")
    , ("an element borrowed with get is read where it is", "xss = push(push([], push(push([], 1), 2)), push([], 3)); e = &get(xss, 0); return size(e) * 10 + get(e, 1);")
    , ("a borrowed field of a generic struct with a list", "struct S<T> { n: Int, value: T }; s = S<List<Int>> { n: 7, value: [1] }; r = &s.n; return *r;")
    , ("a constant is lent by address", "fn id(n: &Int) -> Int { return n; }; return id(42);")
    , ("a read reference is returned", "fn idr(x: &Int) -> &Int from x { return x; }; a = 41; r = idr(&a); return *r + 1;")
    , ("an update reference is returned", "fn f(x: &mut Int) -> &mut Int from x { return x; }; a = 1; r = f(&mut a); *r = 9; return a;")
    , ("an update parameter is written through", "fn inc(x: &mut Int) -> Int { *x = *x + 1; return *x; }; a = 41; inc(&mut a); return a;")
    , ("a field reference is returned", "struct P { a: Int, b: Int }; fn getb(p: &P) -> &Int from p { return &p.b; }; p = P { a: 1, b: 41 }; r = getb(&p); return *r + 1;")
    , ("a holder is given to a function", "struct W { r: &Int }; fn rd(w: W) -> Int { return *w.r; }; a = 7; w = W { r: &a }; return rd(w);")
    , ("an update reference in a field is written through", "struct W { r: &mut Int }; a = 1; w = W { r: &mut a }; *w.r = 9; return a;")
    , ("an element borrowed for updating is written through", "xs = [1, 2, 3]; p = &mut get(xs, 1); *p = 7; return get(xs, 1) * 10 + size(xs);")
    , ("a Box's payload is written through a reborrow of it", "b = Box::new(1); p = &mut *b; *p = 5; return Box::unbox(b);")
    ] ++ referenceWritePrograms ++ lentPartPrograms

-- Calls that hand references back to the caller: through an update parameter's final value, a value given that holds
-- references, and memory the caller and the callee both reach
callWritebackPrograms :: [(String, String)]
callWritebackPrograms =
    [ ("a generic call permutes the references of a holder lent for updating", "struct Two<T> { a: T, b: T }; fn sw<T: Copy>(c: &mut Two<T>) -> Int { t = (*c).a; (*c).a = (*c).b; (*c).b = t; return 0; }; fn f(k: Int) -> Int { x = 1; y = 2; c = Two<&Int> { a: &x, b: &y }; n = sw(&mut c); p = c.a; q = c.b; return *p * 10 + *q; }; return f(1);")
    , ("a generic call stores a reference given by value into a holder lent for updating", "struct Holder<T> { v: T, n: Int }; fn put<T>(c: &mut Holder<T>, x: T) -> Int { (*c).v = x; return 0; }; fn f(k: Int) -> Int { x = 1; y = 0; c = Holder<&mut Int> { v: &mut y, n: 0 }; z = put(&mut c, &mut x); p = c.v; *p = 8; return x * 10 + y; }; return f(1);")
    , ("a generic call stores a reference to a field beside the one the holder lent for updating borrows", "struct Holder<T> { v: T, n: Int }; struct P { a: Int, b: Int }; fn put<T>(c: &mut Holder<T>, x: T) -> Int { (*c).v = x; return 0; }; fn f(k: Int) -> Int { p = P { a: 1, b: 2 }; c = Holder<&mut Int> { v: &mut p.a, n: 0 }; z = put(&mut c, &mut p.b); r = c.v; *r = 8; return p.a * 10 + p.b; }; return f(1);")
    , ("a generic call stores a reference to an element beside the one the holder lent for updating borrows", "struct Holder<T> { v: T, n: Int }; fn put<T>(c: &mut Holder<T>, x: T) -> Int { (*c).v = x; return 0; }; fn f(k: Int) -> Int { xs = [1, 2]; c = Holder<&mut Int> { v: &mut get(xs, 0), n: 0 }; z = put(&mut c, &mut get(xs, 1)); r = c.v; *r = 8; return get(xs, 0) * 10 + get(xs, 1); }; return f(1);")
    , ("a call writes through a reference held by a value it is given, beside the field it updates", "struct S { a: Int, b: Int }; struct W { r: &mut Int }; fn g(a: &mut Int, w: W) -> Int writes(a) { *a = 7; *w.r = 9; return 0; }; fn f(k: Int) -> Int { s = S { a: 1, b: 2 }; n = g(&mut s.a, W { r: &mut s.b }); return s.a * 10 + s.b; }; return f(1);")
    , ("a call writes through a reference held by a value it is given, beside the element it updates", "struct W { r: &mut Int }; fn g(a: &mut Int, w: W) -> Int writes(a) { *a = 7; *w.r = 9; return 0; }; fn f(k: Int) -> Int { xs = [1, 2]; n = g(&mut get(xs, 0), W { r: &mut get(xs, 1) }); return get(xs, 0) * 10 + get(xs, 1); }; return f(1);")
    , ("a generic call stores an update reference given by value into memory", "fn store<T>(p: Addr<T>, ghost b: Block<T>, x: T) -> Block<T> [{ affirm base(b) = p; affirm cap(b) = 1; affirm count(b) = 0; affirm filled(b, 0) = false; }] [{ affirm base(return) = p; affirm cap(return) = 1; affirm origin(return) = origin(b); affirm start(return) = start(b); affirm count(return) = 1; affirm filled(return, 0) = true; }] { return Addr::write(p, 0, x, b); }; fn f(k: Int) -> Int { y = 1; (p, b) = Addr::alloc(1); affirm cap(b) = extent(origin(b)); b = store(p, b, &mut y); (r, b) = Addr::take(p, 0, b); d = Addr::free(p, b); *r = 5; return y + d; }; return f(1);")
    , ("a generic call stores a shared reference given by value into memory", "fn store<T>(p: Addr<T>, ghost b: Block<T>, x: T) -> Block<T> [{ affirm base(b) = p; affirm cap(b) = 1; affirm count(b) = 0; affirm filled(b, 0) = false; }] [{ affirm base(return) = p; affirm cap(return) = 1; affirm origin(return) = origin(b); affirm start(return) = start(b); affirm count(return) = 1; affirm filled(return, 0) = true; }] { return Addr::write(p, 0, x, b); }; fn f(k: Int) -> Int { y = 7; (p, b) = Addr::alloc(1); affirm cap(b) = extent(origin(b)); b = store(p, b, &y); (r, b) = Addr::take(p, 0, b); d = Addr::free(p, b); return *r + d; }; return f(1);")
    , ("a call writes through a reference memory it is given holds", "fn bump(p: Addr<&mut Int>, ghost b: Block<&mut Int>) -> Block<&mut Int> [{ affirm base(b) = p; affirm cap(b) = 1; affirm count(b) = 1; affirm filled(b, 0) = true; }] [{ affirm base(return) = p; affirm cap(return) = 1; affirm origin(return) = origin(b); affirm start(return) = start(b); affirm count(return) = 1; affirm filled(return, 0) = true; }] { (r, b) = Addr::take(p, 0, b); *r = *r + 4; return Addr::write(p, 0, r, b); }; fn f(k: Int) -> Int { y = 1; (p, b) = Addr::alloc(1); affirm cap(b) = extent(origin(b)); b = Addr::write(p, 0, &mut y, b); b = bump(p, b); (r, b) = Addr::take(p, 0, b); d = Addr::free(p, b); *r = *r * 10; return y + d; }; return f(1);")
    , ("a call writes through a reference memory it is given holds, beside the field it updates", "struct S { a: Int, b: Int }; fn g(a: &mut Int, p: Addr<&mut Int>, ghost b: Block<&mut Int>) -> Block<&mut Int> writes(a) [{ affirm base(b) = p; affirm cap(b) = 1; affirm count(b) = 1; affirm filled(b, 0) = true; }] [{ affirm base(return) = p; affirm cap(return) = 1; affirm origin(return) = origin(b); affirm start(return) = start(b); affirm count(return) = 1; affirm filled(return, 0) = true; }] { *a = 7; (r, b) = Addr::take(p, 0, b); *r = 9; return Addr::write(p, 0, r, b); }; fn f(k: Int) -> Int { s = S { a: 1, b: 2 }; (p, b) = Addr::alloc(1); affirm cap(b) = extent(origin(b)); b = Addr::write(p, 0, &mut s.b, b); b = g(&mut s.a, p, b); (r, b) = Addr::take(p, 0, b); d = Addr::free(p, b); return s.a * 10 + s.b + d; }; return f(1);")
    , ("a reference in memory a call resizes, and returns before writing, names the caller's place", "struct Vec<T> { addr: Addr<T>, cap: Int, len: Int, ghost blk: Block<T> } invariant [{ affirm base(blk) = addr; affirm whole(blk); affirm cap(blk) = cap; affirm count(blk) = len; affirm 0 <= len; affirm len <= cap; affirm forall j in 0..len: filled(blk, j) = true; affirm forall j in len..cap: filled(blk, j) = false; }]; impl<T> Vec<T> { fn new() -> Self [{ }] [{ affirm return.len = 0; affirm return.cap = 1; }] { (a, b) = Addr::alloc(1); return Self { addr: a, cap: 1, len: 0, blk: b }; }; fn grow(self: Self) -> Self [{ }] [{ affirm return.len = self.len; affirm return.cap > self.len; }] { cap = self.cap * 2 + 1; (a, b) = Addr::resize(self.addr, cap, self.blk); return Self { addr: a, cap: cap, len: self.len, blk: b }; }; fn push(self: Self, x: T) -> Self [{ affirm self.len < self.cap; }] [{ affirm return.len = self.len + 1; }] { return Self { addr: self.addr, cap: self.cap, len: self.len + 1, blk: Addr::write(self.addr, self.len, x, self.blk) }; }; fn pop(self: Self) -> (Self, T) [{ affirm self.len >= 1; }] [{ affirm return.0.len = self.len - 1; }] { (x, b) = Addr::take(self.addr, self.len - 1, self.blk); return (Self { addr: self.addr, cap: self.cap, len: self.len - 1, blk: b }, x); }; fn free(self: Self) -> Int { return Addr::free(self.addr, Addr::dropRange(self.addr, 0, self.len, self.blk)); }; }; fn f(k: Int) -> Int { x = 7; v = Vec::new(); v = v.push(&x); v = v.grow(); (v, r) = v.pop(); n = *r; d = v.free(); return n + d; }; return f(1);")
    ]

-- Calls that lend a part of a value and move another part, or move the value once the borrow has ended
lentPartPrograms :: [(String, String)]
lentPartPrograms =
    [ ("a field is moved while another field is lent", "struct S { xs: List<Int>, n: Int }; fn f(xs: List<Int>, n: &Int) -> Int { return size(push(xs, 9)) * 10 + *n; }; s = S { xs: [1, 2, 3], n: 4 }; return f(s.xs, &s.n);")
    , ("a value is moved once a borrow of its field has ended", "struct S { xs: List<Int>, n: Int }; fn g(xs: &List<Int>) -> Int { return size(xs); }; fn f(s: S, k: Int) -> Int { return k * 10 + size(s.xs); }; s = S { xs: [1, 2, 3], n: 0 }; return f(s, g(&s.xs));")
    , ("a field a returned holder owns is lent while what it borrows is moved", "struct S { xs: List<Int>, n: Int }; struct W { r: &List<Int>, ys: List<Int> }; fn mk(s: &S) -> W from s { return W { r: &s.xs, ys: [7] }; }; fn f(s: S, ys: &List<Int>) -> Int { return size(ys) * 10 + s.n; }; s = S { xs: [1, 2, 3], n: 4 }; w = mk(&s); return f(s, &w.ys);")
    , ("a borrow of a field a holder owns outlives a move of what it borrows", "struct S { xs: List<Int>, n: Int }; struct W { r: &List<Int>, ys: List<Int> }; fn mk(s: &S) -> W from s { return W { r: &s.xs, ys: [7] }; }; fn g(s: S) -> Int { return s.n; }; s = S { xs: [1, 2, 3], n: 4 }; w = mk(&s); q = &w.ys; a = g(s); return size(*q) * 10 + a;")
    , ("a Copy field lent for updating is read as it was before the call", "struct S { xs: List<Int>, n: Int }; fn f(a: &mut Int, b: &Int) -> Int writes(a) { *a = 9; return b; }; s = S { xs: [1, 2, 3], n: 5 }; return f(&mut s.n, s.n) * 10 + s.n;")
    , ("a clone is moved while the field of the original is lent", "struct S { xs: List<Int>, n: Int }; impl Clone for S { }; fn f(s: S, xs: &List<Int>) -> Int { return size(xs) * 10 + size(push(s.xs, 9)); }; s = S { xs: [1, 2, 3], n: 0 }; return f(clone(s), &s.xs) * 10 + size(s.xs);")
    ]

-- Owned values written through references, and views of the places they write: native code frees each replaced value once
-- and no view outlives what it looks at
referenceWritePrograms :: [(String, String)]
referenceWritePrograms =
    [ ("an owned value replaced through a reference is released", "fn store(xs: &mut List<Int>, ys: List<Int>) -> Int writes(xs) { *xs = ys; return 0; }; a = [7]; b = [9, 10]; store(&mut a, b); return size(a);")
    , ("a view of a place written through a reference keeps its value", "xs = [[7]]; a = get(xs, 0); r = &mut xs; *r = [[9, 10]]; return size(a);")
    , ("a view of a place written through a reborrow keeps its value", "xs = [[7]]; r1 = &mut xs; a = *r1; old = get(a, 0); n = size(old); r2 = &mut *r1; *r2 = [[9, 10]]; return size(old) + n + size(get(xs, 0));")
    , ("a view of a place written through a reference kept in a Box keeps its value", "xs = [[7]]; t = get(xs, 0); r = &mut xs; b = Box::new(r); r2 = Box::unbox(b); *r2 = [[9]]; return size(t);")
    , ("an update parameter reborrowed for another is written through", "fn g(r: &mut List<Int>) -> Int writes(r) { *r = push(clone(*r), 1); return 0; }; fn f(r: &mut List<Int>) -> Int writes(r) { return g(&mut *r); }; xs = [7]; f(&mut xs); return size(xs);")
    , ("a reborrow of a reference held in a field is written through", "struct W { r: &mut Int }; fn f(c: Int) -> Int { x = 1; w = W { r: &mut x }; p = &mut *w.r; *p = 5; return x; }; return f(1);")
    , ("a reborrow of a reference read out of a field is written through", "struct W { r: &mut Int }; fn f(c: Int) -> Int { x = 1; w = W { r: &mut x }; q = w.r; p = &mut *q; *p = 5; return x; }; return f(1);")
    , ("a reborrow of an update parameter is written through", "fn g(n: &mut Int) -> Int writes(n) { p = &mut *n; *p = 5; return 0; }; x = 1; g(&mut x); return x;")
    , ("a reference given something other than a borrow: a reference given a read-out after a borrow writes through the read-out", "struct W { r: &mut Int }; fn f(c: Int) -> Int { x = 1; y = 1; w = W { r: &mut y }; p = &mut x; *p = 2; p = w.r; *p = 5; return x * 10 + y; }; return f(1);")
    , ("a reference given something other than a borrow: in a loop", "struct W { r: &mut Int }; fn f(c: Int) -> Int { x = 1; y = 1; w = W { r: &mut y }; p = &mut x; i = 0; while i < 2 [{ affirm i >= 0; affirm i <= 2; }] shrinks 2 - i { *p = i + 2; p = w.r; i = i + 1; }; return x * 10 + y; }; return f(1);")
    , ("a reference given something other than a borrow: in one branch", "struct W { r: &mut Int }; fn f(c: Int) -> Int { x = 1; y = 1; w = W { r: &mut y }; p = &mut x; *p = 2; if c > 0 { p = w.r; } else { }; *p = 5; return x * 10 + y; }; return f(1) * 100 + f(0);")
    , ("a reference given something other than a borrow: a borrow made in one branch is not what it holds after the branches meet", "struct W { r: &mut Int }; fn f(c: Int) -> Int { x = 1; y = 1; w = W { r: &mut y }; p = w.r; if c > 0 { p = &mut x; } else { }; *p = 5; return x * 10 + y; }; return f(1) * 100 + f(0);")
    , ("a reference given something other than a borrow: nor in the other branch", "struct W { r: &mut Int }; fn f(c: Int) -> Int { x = 1; y = 1; w = W { r: &mut y }; p = w.r; if c > 0 { } else { p = &mut x; }; *p = 5; return x * 10 + y; }; return f(1) * 100 + f(0);")
    , ("a reference given something other than a borrow: a reborrow given a read-out after it was written through", "struct W { r: &mut Int }; fn f(c: Int) -> Int { x = 1; y = 1; w = W { r: &mut y }; q = &mut x; p = &mut *q; *p = 2; p = w.r; *p = 5; return x * 10 + y; }; return f(1);")
    , ("a reference given on is written through", "x = 1; q = &mut x; p = q; *p = 4; return x;")
    , ("a reference is written through in each branch", "fn f(c: Int) -> Int { x = 0; q = &mut x; if c > 0 { *q = 1; } else { *q = 2; }; return x; }; return f(1) * 10 + f(0);")
    , ("a field is written through a reference in a loop", "struct P { a: Int, b: Int }; p = P { a: 0, b: 7 }; q = &mut p; i = 0; while i < 3 [{ affirm i >= 0; affirm i <= 3; }] shrinks 3 - i { (*q).a = (*q).a + 1; i = i + 1; }; return p.a * 10 + p.b;")
    , ("a reference is written through after a call given a reborrow of it", "fn bump(n: &mut Int) -> Int writes(n) { *n = *n + 1; return 0; }; x = 1; q = &mut x; k = bump(&mut *q); *q = *q * 10; return x + k;")
    , ("a place written through a held reference is borrowed again once the holder is dead", "struct W { r: &mut Int }; fn f(c: Int) -> Int { x = 0; w = W { r: &mut x }; *w.r = 1; q = &mut x; *q = *q + 2; return x; }; return f(1);")
    , ("an update parameter rebuilt from itself releases what it held", "fn put(xs: &mut List<List<Int>>) -> Int writes(xs) { *xs = push(clone(*xs), [9, 10]); return 0; }; a = [[7], [8]]; put(&mut a); return size(a);")
    ]

-- Every program of these tests that validates, and every one that is lowered without being validated
validatedPrograms :: [(String, String)]
validatedPrograms = arithmeticPrograms ++ controlPrograms ++ listPrograms ++ dataPrograms ++ nativeStoragePrograms ++ ergonomicsPrograms ++ stopPrograms

nativeStoragePrograms :: [(String, String)]
nativeStoragePrograms =
    [ ("permission-owning copies in nested Box/List storage, each freed by its own drop", owned ++ "fn wrap<T>(x: T) -> Box<T> { return Box::new(x); }; x = Owned::new(3); y = x.copyOf(); xs = push([], wrap(y)); xs = pop(xs); return x.n + size(xs);")
    , ("permission-owning copies in a list, one of them replaced", owned ++ "x = Owned::new(4); xs = push(push([], x.copyOf()), x.copyOf()); xs = set(xs, 1, Owned::new(5)); return get(xs, 0).n + get(xs, 1).n + x.n;")
    , ("nested Box/List storage of a type with its own Clone", payload ++ "fn wrap<T>(x: T) -> Box<T> { return Box::new(x); }; x = Payload::new(3); y = clone(x); y = Payload { data: push(y.data, 7), n: y.n }; xs = push([], wrap(y)); xs = pop(xs); return size(x.data) * 10 + size(xs);")
    , ("a list made by a generic function of what another generic function gives it", "fn keep<T>(x: T) -> List<T> { return push([], x); }; fn g<U>(u: U) -> Int { k = keep(u); return size(k); }; return g(push([], 1));")
    , ("and of a value that is not Clone, which it only moves", "struct S { n: Int }; fn keep<T>(x: T) -> List<T> { return push([], x); }; fn g<U>(u: U) -> Int { k = keep(u); return size(k); }; return g(S { n: 1 });")
    , ("array-backed storage of a type with its own Clone", payload ++ "x = Payload::new(4); xs = Array::boxed(2, x); xs = set(xs, 1, Payload::new(5)); return get(xs, 0).n + get(xs, 1).n;")
    ]
  where
    -- (a value that holds the permission to its memory: its copy is fresh memory, and std's Drop of it frees that)
    owned = "struct Owned { addr: Addr<Int>, n: Int, ghost blk: Block<Int> } invariant [{ affirm base(blk) = addr; affirm whole(blk); affirm cap(blk) = 1; affirm count(blk) = 1; affirm filled(blk, 0) = true; }]; impl Owned { fn new(n: Int) -> Self { (a, b) = Addr::alloc(1); return Self { addr: a, n: n, blk: Addr::write(a, 0, n, b) }; }; fn copyOf(self: &Self) -> Self { return Owned::new(self.n); }; }; impl Drop for Owned { fn drop(self: Self) -> Int [{ }] [{ }] { return Addr::free(self.addr, Addr::dropValue(self.addr, 0, self.blk)); }; }; "
    -- (std's Clone: the clone holds storage of its own, equal to the original's)
    payload = "struct Payload { data: List<Int>, n: Int }; impl Payload { fn new(n: Int) -> Self { return Self { data: push([], n), n: n }; }; }; impl Clone for Payload { fn clone(self: &Self) -> Self [{ }] [{ affirm return = self; }] { return Payload { data: clone(self.data), n: self.n }; }; }; "

-- An Uninit<T> is a T natively: what one holds, a list literal among them, is made before it is put in
uninitPrograms :: [(String, String)]
uninitPrograms =
    [ ("a list literal, taken", "u = Uninit::new([1, 2, 3]); v = Uninit::take(u); return size(v);")
    , ("a list literal, viewed and then taken", "u = Uninit::new([1, 2, 3]); x = Uninit::get(u); n = size(x) * 10 + get(x, 1); l = Uninit::take(u); return n * 10 + size(l);")
    , ("a list literal, taken and returned", "u = Uninit::new([1, 2, 3]); return Uninit::take(u);")
    , ("an empty list literal", "u = Uninit::new([]); l = Uninit::take(u); l = push(l, 7); return get(l, 0) + size(l);")
    , ("an empty list literal of structs", "struct P { a: Int }; u = Uninit::new([]); l = Uninit::take(u); l = push(l, P { a: 4 }); return get(l, 0).a;")
    , ("a literal list of lists", "u = Uninit::new([[1], [2, 3]]); l = Uninit::take(u); return size(get(l, 1)) * 10 + get(get(l, 1), 0);")
    , ("an Uninit of an Uninit of a list literal", "u = Uninit::new(Uninit::new([1, 2])); v = Uninit::take(u); w = Uninit::take(v); return size(w);")
    , ("a list literal in a loop", "t = 0; i = 0; while i < 3 [{ affirm i >= 0; affirm i <= 3; }] shrinks 3 - i { u = Uninit::new([5, 6]); l = Uninit::take(u); t = t + size(l) + get(l, 0); i = i + 1; }; return t;")
    , ("a list literal in each branch", "x = readByte(); if x < 0 { u = Uninit::new([1, 2]); l = Uninit::take(u); return size(l); } else { u = Uninit::new([1, 2, 3]); l = Uninit::take(u); return size(l); };")
    , ("a list literal given to a function", "fn f(u: Uninit<List<Int>>) -> Int [{ affirm filled(u) = true; }] [{ }] { l = Uninit::take(u); return size(l); }; return f(Uninit::new([1, 2, 3]));")
    , ("a list that is built", "u = Uninit::new(push(push([], 1), 2)); l = Uninit::take(u); return size(l);")
    , ("a struct holding a list literal", "struct S { l: List<Int>, n: Int }; u = Uninit::new(S { l: [7, 8, 9], n: 3 }); s = Uninit::take(u); return size(s.l) * 10 + s.n;")
    , ("a list of structs", "struct P { a: Int, b: Int }; u = Uninit::new(push(push([], P { a: 1, b: 2 }), P { a: 3, b: 4 })); l = Uninit::take(u); return get(l, 1).a;")
    , ("a Box", "u = Uninit::new(Box::new(5)); b = Uninit::take(u); return Box::unbox(b);")
    , ("a String literal", "u = Uninit::new(\"hello\"); x = Uninit::get(u); x.print(); s = Uninit::take(u); s.print(); return 0;")
    ]

-- A constant list of Ints, Bools or Bytes, the bytes of a string literal among them, is copied from a constant array (MirLists): each run
-- gets a list of its own with as much room as it has elements, so the first push grows it
constantListPrograms :: [(String, String)]
constantListPrograms =
    [ ("a literal of " ++ show n ++ " bytes", "s = \"" ++ text n ++ "\"; s.print(); s = s.push(toByte(33)); s.print(); return size(s);")
    | n <- [0, 1, 35, 400]
    ]
        ++ [ ("a literal with a character of every UTF-8 length", "s = \"a\\u{e9}\\u{20ac}\\u{1f600}\"; s.print(); s = s.push(toByte(33)); return s;")
           , ("a literal changed in a loop that runs twice", "i = 0; while i < 2 [{ affirm i >= 0; affirm i <= 2; }] shrinks 2 - i { s = \"ab\"; s = s.push(toByte(33)); s = set(s, 0, toByte(65)); s.print(); i = i + 1; }; return 0;")
           , ("a constant list of Ints", "l = [5, 9223372036854775807, 0]; l = push(l, 4); return l;")
           , ("a constant list of Bools", "l = [true, false, true]; l = push(l, false); return l;")
           , ("a constant list of Bytes", "fn grown(l: List<Byte>) -> List<Byte> { return push(l, toByte(7)); }; return grown([1, 128, 255]);")
           , ("a constant list of Ints made again each time round a loop", "t = 0; for r in 0..2 { l = [1, 2]; l = push(l, r); l = set(l, 0, 9); t = t * 1000 + get(l, 0) * 100 + size(l) * 10 + get(l, 2); }; return t;")
           ]
  where
    text n = take n (cycle ['a' .. 'z'])

-- References given a borrow and then another place, which the validator does not follow (one reference, one place)
twoPlacePrograms :: [(String, String, Integer)]
twoPlacePrograms =
    [ ("a reference given a call result after a borrow writes through the result", "fn idm(n: &mut Int) -> &mut Int from n [{ }] [{ }] { return &mut *n; }; fn f(c: Int) -> Int { x = 1; y = 1; p = &mut x; *p = 2; p = idm(&mut y); *p = 5; return x * 10 + y; }; return f(1);", 25)
    , ("or given another reference", "fn f(c: Int) -> Int { x = 1; y = 1; p = &mut x; *p = 2; q = &mut y; p = q; *p = 5; return x * 10 + y; }; return f(1);", 25)
    , ("a reborrow of an update parameter given a reborrow of another", "fn g(n: &mut Int, m: &mut Int) -> Int [{ }] [{ }] { p = &mut *n; *p = 2; p = &mut *m; *p = 5; return 0; }; fn f(c: Int) -> Int { x = 1; y = 1; k = g(&mut x, &mut y); return x * 10 + y; }; return f(1);", 25)
    ]

-- The value of a program lowered as a program is (by the elaborator built from the current sources), move checked and
-- not validated, and native code's agreement with it
sameValueUnvalidated :: String -> String -> Integer -> IO TestResult
sameValueUnvalidated name source value = case Compile.lowerSource True source of
    Error e -> pure (Just e)
    Ok program -> case runProgram program of
        Ok (Just (MInt n)) | n == value -> do
            available <- clangAvailable
            if not available
                then pure Nothing
                else do
                    ir <- emitUnvalidated program
                    case ir of
                        Error e -> pure (Just e)
                        Ok text -> buildAndRun "" [] ("twoplaces_" ++ map safeChar name) name text (ExitSuccess, show value ++ "\n", "")
        other -> pure (Just ("expected " ++ show value ++ ", got " ++ show other))

unvalidatedPrograms :: [(String, String)]
unvalidatedPrograms = functionPrograms ++ ergonomicsFunctionPrograms

-- Programs that stop on an overflow, with the message and status of `tersus run`
stopPrograms :: [(String, String)]
stopPrograms =
    [ ("add", "return 9223372036854775807 + 1;")
    , ("sub", "x = -9223372036854775807 - 1; return x - 1;")
    , ("mul", "x = 4611686018427387904; return x * 2;")
    , ("smallest divided by -1", "x = -9223372036854775807 - 1; y = -1; return x / y;")
    , ("smallest mod -1", "x = -9223372036854775807 - 1; y = -1; return x % y;")
    , ("largest still fits", "return 9223372036854775806 + 1;")
    ]

-- `tersus run` compiles and runs the program: the exit status of the program comes back, and what it prints goes to the output of this process
testRunExecutable :: Test
testRunExecutable = TestCase "run builds, runs and removes the executable" $ do
    available <- clangAvailable
    if not available
        then pure Nothing
        else do
            ran <- do
                ir <- tersusLlvm "return 6 * 7;"
                case ir of
                    Error e -> pure (Error e)
                    Ok text -> runExecutable text []
            pure (testAssertEq ran (Ok ExitSuccess))

-- Every example that validates is run natively: a new example has to be added to `nativeExamples`
testEveryExampleIsBuilt :: Test
testEveryExampleIsBuilt = TestCase "every example is in nativeExamples" $ do
    files <- listDirectory "examples"
    let examples = [f | f <- files, reverse (take 8 (reverse f)) == ".tersus"]
        missing = [f | f <- examples, "examples/" ++ f `notElem` nativeExamples]
    pure (testAssertEq missing [])

-- Building to `<output>` must not touch an `<output>.build` that is already there
testBuildKeepsFiles :: Test
testBuildKeepsFiles = TestCase "an existing output.build directory is kept" $ do
    available <- clangAvailable
    if not available
        then pure Nothing
        else do
            tmp <- getTemporaryDirectory
            let dir = tmp </> "tersus-native-keep"
                exe = dir </> "app"
                precious = exe ++ ".build" </> "precious.txt"
            createDirectoryIfMissing True (exe ++ ".build")
            writeFile precious "keep me"
            built <- do
                ir <- tersusLlvm "return 1;"
                case ir of
                    Error e -> pure (Error e)
                    Ok text -> buildExecutableFast [] exe text
            kept <- doesFileExist precious
            pure $ case built of
                Error e -> Just e
                Ok () -> testAssertTrue kept

-- Builds the program and runs it, and runs it on the MIR: both have to print the same, and fail the same
sameAsMir :: String -> String -> IO TestResult
sameAsMir name = sameAsMirWithInput name ""

-- The same for a program that reads: both are given the input (bytes as characters from 0 to 255)
sameAsMirWithInput :: String -> String -> String -> IO TestResult
sameAsMirWithInput name input = sameAsMirWorld name noWorld{worldInput = input}

-- The same for a program that has arguments too (each as its bytes)
sameAsMirWorld :: String -> World -> String -> IO TestResult
sameAsMirWorld name world source = do
    available <- clangAvailable
    if not available
        then pure Nothing
        else do
            compiled <- compileOnce source
            case compiled of
                Error e -> pure (Just ("Does not compile: " ++ e))
                Ok program -> do
                    ir <- emitUnvalidated program
                    case ir of
                        Error e -> pure (Just e)
                        Ok text -> buildAndRun (worldInput world) (worldArgs world) (map safeChar name) name text (expected (runProgramIn world program))
  where
    expected (Ok ((output, errors), _)) = (ExitSuccess, if null output then "" else output ++ "\n", errors)
    expected (Error e) = (ExitFailure 1, "", e ++ "\n")

-- A list built by pushing, and changed by setting, is built in place: it needs memory in proportion to its length and not to its
-- length squared (a million pushes copied each time would need terabytes), and a limit on the memory of the program shows it
memoryTests :: [Test]
memoryTests =
    [ TestCase "a million pushes" (underLimit "l = []; i = 0; while i < 1000000 [{ affirm i >= 0; }] shrinks 1000000 - i { l = push(l, i); i = i + 1; }; return size(l);" "1000000\n")
    , TestCase "pushes and sets" (underLimit "l = []; i = 0; while i < 300000 [{ affirm i >= 0; }] shrinks 300000 - i { l = push(l, i); i = i + 1; }; k = 0; while k < 300000 [{ affirm k >= 0; }] shrinks 300000 - k { l = set(l, k, get(l, k) + 1); k = k + 1; }; return get(l, 299999);" "300000\n")
    , TestCase "the largest array set in place, again and again" (underLimit "a = array(8192, 0); i = 0; while i < 2000000 [{ affirm i >= 0; }] shrinks 2000000 - i { a = set(a, 8191, i); i = i + 1; }; return get(a, 8191);" "1999999\n")
    , TestCase "arrays made, given and returned in a loop do not grow the frame" (underLimit "fn bump(a: Array<Int, 4>) -> Array<Int, 4> { return set(a, 0, get(a, 0) + 1); }; s = 0; i = 0; while i < 1000000 [{ affirm i >= 0; }] shrinks 1000000 - i { a = bump(set(array(4, 0), 1, i)); s = s + get(a, 0) + get(#[1, 2], 1); i = i + 1; }; return s;" "3000000\n")
    , TestCase "a list of structs that own lists" (underLimit "struct S { n: Int, xs: List<Int> }; l = []; i = 0; while i < 50000 [{ affirm i >= 0; }] shrinks 50000 - i { l = push(l, S { n: i, xs: push([], i) }); i = i + 1; }; return size(l);" "50000\n")
    , TestCase "a struct with a list is made and dropped in a loop" (underLimit "struct S { n: Int, xs: List<Int> }; fn mk(i: Int) -> S { return S { n: i, xs: push([], i) }; }; t = 0; i = 0; while i < 1000000 [{ affirm i >= 0; }] shrinks 1000000 - i { s = mk(i); t = t + size(s.xs); i = i + 1; }; return t;" "1000000\n")
    , TestCase "boxed arrays made, set and dropped in a loop" (underLimit "n = 0; total = 0; while n < 200000 [{ affirm n >= 0; }] shrinks 200000 - n { a = Array::boxed(n % 7 + 1, n); a = set(a, 0, 1); total = total + size(a) + get(a, 0); n = n + 1; }; return total;" "999994\n")
    , TestCase "boxes of arrays made and dropped in a loop" (underLimit "n = 0; total = 0; while n < 1000000 [{ affirm n >= 0; }] shrinks 1000000 - n { a = Box::new(array(2, n)); total = total + get(a, 0); n = n + 1; }; return total;" "499999500000\n")
    , TestCase "arrays of lists made, changed and dropped in a loop" (underLimit "n = 0; total = 0; while n < 200000 [{ affirm n >= 0; }] shrinks 200000 - n { a = array(3, push(push([], n), n)); a = set(a, 1, push([], n)); total = total + size(get(a, 0)) + size(get(a, 1)); n = n + 1; }; return total;" "600000\n")
    , TestCase "an array of lists made over another in a loop" (underLimit "n = 0; total = 0; a = array(3, push([], 1)); while n < 2000000 [{ affirm n >= 0; }] shrinks 2000000 - n { a = array(3, push(push([], n), n)); total = total + size(get(a, 2)); n = n + 1; }; return total;" "4000000\n")
    , TestCase "boxed arrays of lists made, changed and dropped in a loop" (underLimit "n = 0; total = 0; while n < 100000 [{ affirm n >= 0; }] shrinks 100000 - n { a = Array::boxed(n % 5 + 1, push([], n)); a = set(a, 0, []); total = total + size(a) + size(get(a, 0)); n = n + 1; }; return total;" "300000\n")
    , TestCase "lists of lists" (underLimit "rows = []; i = 0; while i < 20000 [{ affirm i >= 0; }] shrinks 20000 - i { row = push(push([], i), i); rows = push(rows, row); i = i + 1; }; return size(rows);" "20000\n")
    , TestCase "values made and dropped in a loop" (underLimit "struct P { x: Int, ys: List<Int> }; s = 0; i = 0; while i < 2000000 [{ affirm i >= 0; }] shrinks 2000000 - i { p = P { x: i, ys: push(push([], i), 1) }; s = s + p.x; i = i + 1; }; return s;" "1999999000000\n")
    ]
  where
    underLimit source expected = do
        available <- clangAvailable
        if not available
            then pure Nothing
            else do
                ir <- tersusLlvm source
                case ir of
                    Error e -> pure (Just e)
                    Ok text -> do
                        tmp <- getTemporaryDirectory
                        let dir = tmp </> "tersus-native-test"
                            exe = dir </> "memory_limit"
                        createDirectoryIfMissing True dir
                        built <- buildExecutableFast [] exe text
                        case built of
                            Error e -> pure (Just e)
                            Ok () -> do
                                -- 150 MB of address space
                                (code, out, err) <- readProcessOutput (proc "sh" ["-c", "ulimit -v 150000; " ++ exe]) ""
                                pure (testAssertEq (code, out, err) (ExitSuccess, expected, ""))

-- Builds the program, which tests the IR without running it
buildsOnly :: String -> IO TestResult
buildsOnly source = do
    available <- clangAvailable
    if not available
        then pure Nothing
        else do
            ir <- tersusLlvm source
            case ir of
                Error e -> pure (Just e)
                Ok text -> do
                    tmp <- getTemporaryDirectory
                    let dir = tmp </> "tersus-native-test"
                    createDirectoryIfMissing True dir
                    built <- buildExecutableFast [] (dir </> "builds_only") text
                    pure $ case built of
                        Error e -> Just e
                        Ok () -> Nothing

-- The programs are built so that the runtime checks its use of memory: a value freed twice, or still there when the program
-- ends, fails the run, and a value that is used after it is freed reads 0xDD
checkedBuild :: [String]
checkedBuild = ["-DTERSUS_CHECK"]

-- The programs additionally audited as freestanding static ELF binaries (zero PT_INTERP, zero NEEDED,
-- zero undefined symbols, zero libc/CRT symbols). All programs run under the freestanding raw-page Checked
-- allocator (guard pages, 0xCC canaries, 0xDD poison + PROT_NONE UAF quarantine, exit-time leak check).
freestandingAuditCases :: [String]
freestandingAuditCases =
    [ "examples/enums.tersus", "examples/structs.tersus", "examples/linked_list.tersus", "examples/update_list.tersus"
    , "examples/termination.tersus", "examples/packet_parser.tersus"
    , "recursive function", "data built in a loop", "struct update", "match", "build in a loop", "set a list in a list"
    , "push to an empty list of lists", "in a list", "in a struct", "a parameter", "a builtin on lists"
    , "an element borrowed for updating is written through", "a Box's payload is written through a reborrow of it"
    ] ++ map fst boxedStoragePrograms ++ map fst partialTakePrograms ++ map fst takenApartPrograms ++ map fst lookPrograms ++ map fst ownRolePrograms ++ [name | (name, _, _, _) <- boxedClonePrograms] ++ [name | (name, _, _) <- boxedArrayClonePrograms] ++ map fst referenceWritePrograms ++ map fst lentPartPrograms

buildAndRun :: String -> [String] -> String -> String -> String -> (ExitCode, String, String) -> IO TestResult
buildAndRun = buildAndRunWith False

nativeMirCase :: String -> M.Program -> String -> IO TestResult
nativeMirCase name program output = do
    available <- clangAvailable
    if not available
        then pure Nothing
        else do
            ir <- emitUnvalidated program
            case ir of
                Error e -> pure (Just e)
                Ok text -> buildAndRunWith True "" [] (map safeChar name) name text (ExitSuccess, output, "")

buildAndRunWith :: Bool -> String -> [String] -> String -> String -> String -> (ExitCode, String, String) -> IO TestResult
buildAndRunWith alwaysAudit input args file name ir expectation = do
    tmp <- getTemporaryDirectory
    let dir = tmp </> "tersus-native-test"
    createDirectoryIfMissing True dir
    (exe, handle) <- openTempFileCloexec dir (file ++ ".")
    hClose handle
    removeFile exe
    buildAndRunHere exe `finally` removeQuietly exe
  where
    removeQuietly path = do
        _ <- try (removeFile path) :: IO (Either IOException ())
        pure ()
    buildAndRunHere exe = do
        checked <- buildExecutableFast checkedBuild exe ir
        case checked of
            Error e -> pure (Just e)
            Ok () -> do
                plain <- runExecutableBytes exe args input
                case testAssertEq plain expectation of
                    Just failure -> pure (Just failure)
                    Nothing ->
                        if alwaysAudit || name `elem` freestandingAuditCases
                            then do
                                audited <- auditFreestandingBinary exe
                                pure $ case audited of
                                    Ok () -> Nothing
                                    Error e -> Just ("freestanding audit failed:\n" ++ e)
                            else pure Nothing

-- The one thing the MIR run does not know: a file that cannot be written (it keeps the file to itself and the command line writes it when the program has
-- ended). Natively the write says -1.
testUnwritableFile :: Test
testUnwritableFile = TestCase "a file that cannot be written (natively)" $ do
    available <- clangAvailable
    let source = "r = \"x\".writeFile(\"no/such/dir/x.txt\"); return 0 - r;"
    if not available
        then pure Nothing
        else do
            ir <- tersusLlvm source
            case ir of
                Error e -> pure (Just e)
                Ok text -> buildAndRun "" [] "unwritable_file" "a file that cannot be written" text (ExitSuccess, "1\n", "")

-- A program that reads and writes files, run natively in a directory of its own that holds the files given (each path with the bytes of its contents) and on
-- the MIR with the same files: the output and the standard error have to be the same, and so does each file that the MIR run wrote
sameAsMirFiles :: String -> [(FilePath, String)] -> String -> IO TestResult
sameAsMirFiles name initial source = do
    available <- clangAvailable
    if not available
        then pure Nothing
        else do
            compiled <- compileOnce source
            case compiled of
                Error e -> pure (Just ("Does not compile: " ++ e))
                Ok program -> do
                    ir <- emitUnvalidated program
                    case ir of
                        Error e -> pure (Just e)
                        Ok text -> case runProgramIn noWorld{worldFile = \path -> lookup path initial} program of
                            Error e -> pure (Just ("The MIR run failed: " ++ e))
                            Ok ((out, err), files) -> do
                                tmp <- getTemporaryDirectory
                                let dir = tmp </> "tersus-native-files" </> map safeChar name
                                    exe = tmp </> "tersus-native-files" </> (map safeChar name ++ "_exe")
                                withByteNames $ do
                                    exists <- doesDirectoryExist dir
                                    if exists then removeDirectoryRecursive dir else pure ()
                                    createDirectoryIfMissing True dir
                                    mapM_ (\(path, contents) -> withBinaryFile (dir </> path) WriteMode (\h -> hPutStr h contents)) initial
                                built <- buildExecutableFast [] exe text
                                case built of
                                    Error e -> pure (Just e)
                                    Ok () -> do
                                        (code, nativeOut, nativeErr) <- runProcessBytes (Just dir) exe [] ""
                                        let expectedOut = if null out then "" else out ++ "\n"
                                            sameStreams = testAssertEq (code, nativeOut, nativeErr) (ExitSuccess, expectedOut, err)
                                        written <- withByteNames (mapM (\(path, contents) -> readBytes (dir </> path) >>= \actual -> pure (path, actual, contents)) files)
                                        let sameFiles = case [path ++ ": expected " ++ show contents ++ ", got " ++ show actual | (path, actual, contents) <- written, actual /= contents] of
                                                [] -> Nothing
                                                problems -> Just (unlines problems)
                                        pure (maybe sameFiles Just sameStreams)
  where
    -- (the names of files are bytes here too: the file-system encoding is global, so the cases that run at the same
    -- time take this lock for the file operations of a case)
    withByteNames action = withMVar spawnLock $ \_ -> do
        savedFs <- getFileSystemEncoding
        setFileSystemEncoding char8
        action `finally` setFileSystemEncoding savedFs
    readBytes path = withBinaryFile path ReadMode (\h -> hGetContents h >>= \c -> length c `seq` pure c)

-- Spawning encodes the arguments with the file-system encoding of this process, which is global: the cases that run at
-- the same time take this lock only to spawn, with that encoding set to char8 so an argument goes as the bytes it holds.
-- What a spawned program reads and writes is handled per pipe instead (as Bootstrap.emitWith does), so a run holds no
-- lock and cases truly run at the same time.
{-# NOINLINE spawnLock #-}
spawnLock :: MVar ()
spawnLock = unsafePerformIO (newMVar ())

-- Runs a program and gives what it wrote as the text it is the UTF-8 of, whatever the locale is: the bytes are read as they are (a locale that is
-- not UTF-8 refuses some of them) and decoded
runExecutableBytes :: FilePath -> [String] -> String -> IO (ExitCode, String, String)
runExecutableBytes = runProcessBytes Nothing

runProcessBytes :: Maybe FilePath -> FilePath -> [String] -> String -> IO (ExitCode, String, String)
runProcessBytes directory exe args input = do
    (Just hin, Just hout, Just herr, process) <- withMVar spawnLock $ \_ -> do
        savedFs <- getFileSystemEncoding
        setFileSystemEncoding char8
        spawnShared (proc exe args){std_in = CreatePipe, std_out = CreatePipe, std_err = CreatePipe, cwd = directory}
            `finally` setFileSystemEncoding savedFs
    mapM_ (`hSetEncoding` char8) [hin, hout, herr]
    _ <- forkIO (hPutStr hin input >> hClose hin)
    withPipeReader ("reading the standard output of " ++ exe) hout (readAll hout) $ \written ->
        withPipeReader ("reading the standard error of " ++ exe) herr (readAll herr) $ \reported -> do
            out <- written
            err <- reported
            code <- waitForProcess process
            pure (code, decodeUtf8 out, decodeUtf8 err)
  where
    readAll handle = hGetContents handle >>= \contents -> length contents `seq` pure contents

clangAvailable :: IO Bool
clangAvailable = probeOnce clangProbe "clang"

-- Whether a tool is there, asked of the process once for the whole process: cases used to spawn it once per case.
probeOnce :: MVar (Maybe Bool) -> String -> IO Bool
probeOnce cache exe = modifyMVar cache $ \known -> case known of
    Just available -> pure (known, available)
    Nothing -> do
        outcome <- try (readProcessOutput (proc exe ["--version"]) "")
        let available = case outcome of
                Left e -> const False (e :: IOException)
                Right (code, _, _) -> code == ExitSuccess
        pure (Just available, available)

{-# NOINLINE clangProbe #-}
clangProbe :: MVar (Maybe Bool)
clangProbe = unsafePerformIO (newMVar Nothing)

-- The same for a program that is lowered without being validated
sameAsUnvalidated :: String -> String -> IO TestResult
sameAsUnvalidated name source = do
    available <- clangAvailable
    if not available
        then pure Nothing
        else case lowerSource source of
            Left e -> pure (Just e)
            Right program -> do
                ir <- emitUnvalidated program
                case ir of
                    Error e -> pure (Just e)
                    Ok text -> buildAndRun "" [] ("unvalidated_" ++ map safeChar name) name text (expected (runProgram program))
  where
    expected (Ok result) = (ExitSuccess, maybe "" ((++ "\n") . renderMirValue) result, "")
    expected (Error e) = (ExitFailure 1, "", "Evaluation failed: " ++ e ++ "\n")

-- The IR of a program that is lowered without being validated, written by the emitter in Tersus: who owns each value is
-- made explicit and checked, and the emitter is given the owned MIR as data
emitUnvalidated :: M.Program -> IO (Result String String)
emitUnvalidated program = case nativeProgram program `bindResult` insertOwnership of
    Error e -> pure (Error e)
    Ok owned -> case verifyProgram owned of
        Error e -> pure (Error e)
        Ok () -> llvmOfOwned owned

lowerSource :: String -> Either String M.Program
lowerSource source = case Compile.lowerSource True source of
    Error e -> Left e
    Ok program -> Right program

safeChar :: Char -> Char
safeChar c = if c `elem` ['a' .. 'z'] ++ ['A' .. 'Z'] ++ ['0' .. '9'] then c else '_'

