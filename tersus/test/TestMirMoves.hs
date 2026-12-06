{-# LANGUAGE PatternSynonyms #-}

module TestMirMoves (testMirMoves, testMirMovesProof) where

import Control.Concurrent.MVar (MVar, modifyMVar, newMVar)
import Data.List (intercalate, isPrefixOf, isSuffixOf, sort)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import System.Directory (listDirectory)
import System.Exit (ExitCode (..))
import System.FilePath ((</>))
import System.IO.Unsafe (unsafePerformIO)

import DataCodec (quote)
import ElaboratorTool (bootstrapLoader)
import Interface (ModuleInterface (..))
import LibPackage (LibPackage (..), libPackage)
import qualified Mir as M
import MirCopiesNameProfile (nameProfilePrefix)
import MirData (readCheckedLowered, writeCheckedLowered, writeOwnedProgram)
import MirHousekeeping (cachedEmitter, eraseGhosts, ownedContentKey, ownedWith)
import MirLists (rewriteLists)
import qualified MirMoves
import qualified MirPass
import MirPass (programData)
import qualified Modules
import qualified Native
import PackageCompile (CompiledModule (..), CompiledPackage (..), assumptionsOfPackage, compileModulesUsing, lowerCompiledPackage)
import PackageData (ModuleId (..), Snapshot (..), defaultLoadOptions, renderModuleId, resolverFromFiles)
import Pipeline (oneMarkerEach)
import PreludeSource (toolPackageFiles)
import Seed (cachedSeed, compilerSnapshotHash)
import TestHarness
import TestMirCopiesParity (compareProgram)
import TestStorage (pattern TList)
import Types (Type (..))
import Utils
import ValidatorNative (validationRefusals)

finishLowered :: M.Lowered -> Result M.Program String
finishLowered = MirMoves.finishLoweredReference

checkSpawns :: Set.Set String -> M.Program -> Result M.Program String
checkSpawns = MirMoves.checkSpawnsReference

{-# NOINLINE probeCache #-}
probeCache :: MVar (Maybe (Result FilePath String))
probeCache = unsafePerformIO (newMVar Nothing)

probeSnapshot :: IO Snapshot
probeSnapshot = do
    driver <- readFile "dev/mir-moves/driver.tersus"
    let files = toolPackageFiles ++ [(prefix ++ "package.tersus", ""), (prefix ++ "driver.tersus", driver)]
    pure (Snapshot (resolverFromFiles files) (prefix ++ "driver.tersus") False)
  where
    prefix = "lib/movesprobe/"

probe :: IO (Result FilePath String)
probe = modifyMVar probeCache $ \saved -> case saved of
    Just result -> pure (saved, result)
    Nothing -> do
        result <- buildProbe
        pure (Just result, result)

buildProbe :: IO (Result FilePath String)
buildProbe = do
    driver <- readFile "dev/mir-moves/driver.tersus"
    let files = toolPackageFiles ++ [(prefix ++ "package.tersus", ""), (prefix ++ "driver.tersus", driver)]
        snapshot = Snapshot (resolverFromFiles files) (prefix ++ "driver.tersus") False
        source = compileModulesUsing bootstrapLoader libPackage snapshot `bindResult` lowerCompiledPackage
    key <- nativeCacheKey [ownedContentKey compilerSnapshotHash (show files) []]
    case key of
        Error e -> pure (Error e)
        Ok complete -> Native.cachedProgram "mir-moves-probe" complete "the moves test tool" $ \output -> do
            seed <- cachedSeed
            case (seed, source) of
                (Ok emitter, Ok p) -> do
                    owned <- ownedWith emitter p
                    case owned of
                        Error e -> pure (Error e)
                        Ok lowered -> case writeOwnedProgram lowered of
                            Error e -> pure (Error e)
                            Ok mirText -> do
                                llvm <- Native.runWithInput emitter mirText
                                case llvm of
                                    Error e -> pure (Error e)
                                    Ok ir -> Native.buildExecutableFast [] output ir
                (Error e, _) -> pure (Error e)
                (_, Error e) -> pure (Error e)
  where
    prefix = "lib/movesprobe/"

movesRequest :: String -> String
movesRequest input =
    "pass moves\nprogram " ++ show (length (lines input)) ++ "\n" ++ input ++ nameProfilePrefix [input]

checkSpawnsRequest :: Set.Set String -> String -> String
checkSpawnsRequest library input =
    "pass check-spawns\n"
        ++ unwords (["program", show (length (lines input))] ++ map quote (Set.toList library))
        ++ "\n" ++ input ++ nameProfilePrefix [input]

runProbeRaw :: String -> IO (Result (ExitCode, String, String) String)
runProbeRaw request = do
    exe <- probe
    case exe of
        Error e -> pure (Error e)
        Ok path -> Ok <$> Native.runWithInputFull path request

stripTrailingNewline :: String -> String
stripTrailingNewline s = case reverse s of
    '\n' : rest -> reverse rest
    _ -> s

compareFinishLowered :: String -> M.Lowered -> IO TestResult
compareFinishLowered label lowered = case writeCheckedLowered lowered of
    Error e -> pure (Just (label ++ ": host cannot transport lowered MIR3: " ++ e))
    Ok input -> do
        let expected = finishLowered lowered
        res <- runProbeRaw (movesRequest input)
        pure $ case (expected, res) of
            (Ok expProg, Ok (ExitSuccess, out, "")) ->
                case readCheckedLowered out of
                    Error e -> Just (label ++ ": unreadable native MIR3: " ++ e)
                    Ok actualLowered ->
                        let actualProg = M.lowProgram actualLowered
                            expClean = expProg{M.progCaptureStorage = Map.empty}
                            actClean = actualProg{M.progCaptureStorage = Map.empty}
                         in case compareProgram expClean out of
                                Just diff -> Just (label ++ ": MIR3 mismatch: " ++ diff)
                                Nothing ->
                                    if actClean == expClean
                                        then Nothing
                                        else Just (label ++ ": Program Eq mismatch after round-trip")
            (Ok _, Ok (code, out, err)) ->
                Just (label ++ ": expected Ok, native exited " ++ show code ++ "\nstderr: " ++ err ++ "\nstdout: " ++ take 200 out)
            (Error expErr, Ok (ExitSuccess, "1\n", err)) ->
                let actualErr = stripTrailingNewline err
                 in if actualErr == expErr
                        then Nothing
                        else Just (label ++ ": diagnostic mismatch\nEXPECTED:\n" ++ expErr ++ "\nACTUAL:\n" ++ actualErr)
            (Error expErr, Ok (code, out, err)) ->
                Just (label ++ ": expected Error (" ++ take 120 expErr ++ "), native exited " ++ show code ++ "\nstderr: " ++ err ++ "\nstdout: " ++ take 200 out)
            (_, Error e) -> Just (label ++ ": probe error: " ++ e)

compareCheckSpawns :: String -> Set.Set String -> M.Program -> IO TestResult
compareCheckSpawns label library program = case programData program of
    Error e -> pure (Just (label ++ ": host cannot transport MIR3: " ++ e))
    Ok input -> do
        let expected = checkSpawns library program
        res <- runProbeRaw (checkSpawnsRequest library input)
        pure $ case (expected, res) of
            (Ok expProg, Ok (ExitSuccess, out, "")) ->
                compareProgram expProg{M.progCaptureStorage = Map.empty} out
            (Ok _, Ok (code, out, err)) ->
                Just (label ++ ": checkSpawns expected Ok, native exited " ++ show code ++ " stderr: " ++ err ++ " stdout: " ++ take 160 out)
            (Error expErr, Ok (ExitSuccess, "1\n", err)) ->
                let actualErr = stripTrailingNewline err
                 in if actualErr == expErr
                        then Nothing
                        else Just (label ++ ": checkSpawns diagnostic mismatch\nEXPECTED:\n" ++ expErr ++ "\nACTUAL:\n" ++ actualErr)
            (Error expErr, Ok (code, out, err)) ->
                Just (label ++ ": checkSpawns expected Error (" ++ take 120 expErr ++ "), native exited " ++ show code ++ " stderr: " ++ err ++ " stdout: " ++ take 160 out)
            (_, Error e) -> Just (label ++ ": probe error: " ++ e)

elaborateSourceLowered :: String -> Result M.Lowered String
elaborateSourceLowered source =
    compileModulesUsing bootstrapLoader libPackage (Modules.sourceSnapshot defaultLoadOptions source)
        `bindResult` \compiled ->
            let entryId = compiledEntryModule compiled
             in case [compiledLowered m | m <- compiledModules compiled, compiledModuleId m == entryId] of
                    [res] -> res
                    _ -> Error "elaborateSourceLowered: entry module not found"

compareSourceExpectError :: String -> String -> IO TestResult
compareSourceExpectError label source = case elaborateSourceLowered source of
    Error e -> pure (Just (label ++ ": failed to elaborate source: " ++ e))
    Ok lowered -> case finishLowered lowered of
        Ok _ -> pure (Just (label ++ ": expected Haskell finishLowered to refuse, but it succeeded"))
        Error _ -> compareFinishLowered label lowered

compareSourceExpectOk :: String -> String -> IO TestResult
compareSourceExpectOk label source = case elaborateSourceLowered source of
    Error e -> pure (Just (label ++ ": failed to elaborate source: " ++ e))
    Ok lowered -> case finishLowered lowered of
        Error e -> pure (Just (label ++ ": expected Haskell finishLowered to accept, got: " ++ e))
        Ok _ -> compareFinishLowered label lowered

runAll :: [IO TestResult] -> IO TestResult
runAll [] = pure Nothing
runAll (act : rest) = do
    r <- act
    case r of
        Just err -> pure (Just err)
        Nothing -> runAll rest

runAllPar :: [IO TestResult] -> IO TestResult
runAllPar actions = do
    results <- boundedConcurrently 2 actions
    pure (foldr (\r acc -> case r of Just err -> Just err; Nothing -> acc) Nothing results)

stdModulesParity :: IO TestResult
stdModulesParity = case libPackage of
    Error e -> pure (Just ("libPackage failed: " ++ e))
    Ok pkg -> runAllPar
        [ case res of
            Error e -> pure (Just ("std::" ++ name ++ " not lowered: " ++ e))
            Ok lowered -> compareFinishLowered ("std::" ++ name) lowered
        | (name, res) <- Map.toList (libLowered pkg)
        ]

isStdMod :: ModuleId -> Bool
isStdMod (ModuleId "std" _) = True
isStdMod _ = False

examplesParity :: IO TestResult
examplesParity = do
    entries <- sort . filter (".tersus" `isSuffixOf`) <$> listDirectory "examples"
    runAll [checkExample ("examples" </> f) | f <- entries]
  where
    checkExample path = do
        captured <- Modules.captureSnapshot defaultLoadOptions path Nothing
        case captured of
            Left e -> pure (Just (path ++ ": capture failed: " ++ e))
            Right snap -> case compileModulesUsing bootstrapLoader libPackage snap of
                Error e -> pure (Just (path ++ ": compile failed: " ++ e))
                Ok compiled -> runAll
                    [ case compiledLowered m of
                        Error e -> pure (Just (path ++ " (" ++ renderModuleId (compiledModuleId m) ++ "): not lowered: " ++ e))
                        Ok lowered -> compareFinishLowered (path ++ " (" ++ renderModuleId (compiledModuleId m) ++ ")") lowered
                    | m <- compiledModules compiled
                    , not (isStdMod (compiledModuleId m))
                    ]

compilerPackagesParity :: IO TestResult
compilerPackagesParity = runAllPar
    [ checkPkg "lib/mir/mir_reader/mir_reader.tersus"
    , checkPkg "lib/mir/mir_verify/mir_verify.tersus"
    , checkPkg "lib/mir/mir_erase/mir_erase.tersus"
    ]
  where
    checkPkg entry = do
        let snap = Snapshot (resolverFromFiles toolPackageFiles) entry False
        case compileModulesUsing bootstrapLoader libPackage snap of
            Error e -> pure (Just (entry ++ ": compile failed: " ++ e))
            Ok compiled -> runAll
                [ case compiledLowered m of
                    Error e -> pure (Just (entry ++ " (" ++ renderModuleId (compiledModuleId m) ++ "): not lowered: " ++ e))
                    Ok lowered -> compareFinishLowered (entry ++ " (" ++ renderModuleId (compiledModuleId m) ++ ")") lowered
                | m <- compiledModules compiled
                , not (isStdMod (compiledModuleId m))
                ]

acceptedProgramsParity :: IO TestResult
acceptedProgramsParity = runAll [compareSourceExpectOk label src | (label, src) <- cases]
  where
    cases =
        [ ("basic clone and push", "xs = [1]; ys = clone(xs); ys = push(ys, 2); return size(xs) * 10 + size(ys);")
        , ("mut ref write", "x = 0; q = &mut x; *q = 5; return x;")
        , ("mut ref copy and write", "x = 0; q = &mut x; p = q; *p = 5; return x;")
        , ("mut ref field in loop", "struct P { a: Int, b: Int }; p = P { a: 0, b: 7 }; q = &mut p; i = 0; while i < 3 ~ { (*q).a = (*q).a + 1; i = i + 1; }; return p.a * 10 + p.b;")
        , ("box reborrow", "b = Box::new(1); p = &mut *b; *p = 5; return Box::unbox(b);")
        , ("held ref reborrow after dead", "struct W { r: &mut Int }; fn f(c: Int) -> Int { x = 0; w = W { r: &mut x }; *w.r = 1; q = &mut x; *q = *q + 2; return x; }; return f(1);")
        , ("reborrow two disjoint fields", "struct S { a: Int, b: Int }; s = S { a: 1, b: 2 }; p = &mut s.a; q = &mut s.b; *p = 10; *q = 20; return s.a + s.b;")
        , ("from identity", "fn idm(n: &mut Int) -> &mut Int from n { return &mut *n; }; x = 1; p = idm(&mut x); *p = 7; return x;")
        , ("generic holder ok", "struct Hg<T> { r: T }; fn put<T>(h: &mut Hg<T>, r: T) -> Int { (*h).r = r; return 0; }; x = 1; y = 0; h = Hg<&mut Int> { r: &mut y }; k = put(&mut h, &mut x); *h.r = 9; return x;")
        , ("tuple destructure", "p = ([1], [2]); (a, b) = p; return size(a) + size(b);")
        , ("struct destructure with drop", "struct D { p: Addr<Int>, b: Block<Int>, xs: List<Int> }; impl Drop for D { fn drop(self: Self) -> Int { Addr::free(self.p, self.b); return 0; }; }; (p, b) = Addr::alloc(1); d = D { p: p, b: b, xs: [1] }; D { p: p2, b: b2, xs: ys } = d; Addr::free(p2, b2); return size(ys);")
        , ("enum variant move", "enum E { A { xs: List<Int> }, B }; e = E::A { xs: [1] }; if e is E::A { return size((e as E::A).xs); }; return 0;")
        , ("copy struct reuse", "struct P { x: Int, y: Int }; impl Clone for P { }; impl Copy for P { }; fn sum(p: P) -> Int { return p.x + p.y; }; p = P { x: 1, y: 2 }; return sum(p) + sum(p);")
        , ("copy param generic", "fn dup<T: Copy>(x: T) -> (T, T) { return (x, x); }; (a, b) = dup(5); return a + b;")
        , ("pack lent loop", "fn count<..T>(xs: &..T) -> Int { n = 0; for x in &xs { n = n + 1; }; return n; }; return count(1, 2, 3);")
        , ("pack owned loop", "fn takeAll<..T>(xs: ..T) -> Int { n = 0; for x in xs { n = n + 1; }; return n; }; return takeAll([1], [2]);")
        , ("permission alloc write free", "(p, b) = Addr::alloc(1); b = Addr::write(p, 0, 42, b); v = Addr::get(p, 0, b); Addr::free(p, b); return v;")
        , ("uninit take", "u = Uninit::new([1, 2]); xs = Uninit::take(u); return size(xs);")
        , ("closure capture by ref", "xs = [1, 2]; f = fn() -> Int => size(xs); return f() + size(xs);")
        , ("closure move", "xs = [1, 2]; f = move fn() -> Int => size(xs); return f();")
        , ("thread spawn move", "xs = [1, 2]; t = Thread::spawn(move fn() -> Int => size(xs)); return t.join();")
        , ("call copy arg with mut borrow", "struct S { xs: List<Int>, n: Int }; fn f(a: &mut List<Int>, b: Int) -> Int writes(a) { *a = [7]; return b; }; s = S { xs: [1], n: 5 }; return f(&mut s.xs, s.n);")
        ]

refusedProgramsParity :: IO TestResult
refusedProgramsParity = runAll [compareSourceExpectError label src | (label, src) <- cases]
  where
    sharedHolder = "struct W { r: &mut Int }; "
    genericHolder = "struct Hg<T> { r: T }; fn put<T>(h: &mut Hg<T>, r: T) -> Int { (*h).r = r; return 0; }; "
    holder = "struct H { r: &mut Int }; fn put(h: &mut H, r: &mut Int) -> Int { *h = H { r: &mut *r }; return 0; }; "
    cases =
        [ ("use after move with line/col", "xs = [1];\nys = xs;\nn = size(xs);\nreturn n;")
        , ("use after move in fn", "fn f(xs: List<Int>) -> Int {\n    ys = xs;\n    return size(xs);\n};\nreturn f([1]);")
        , ("use after move in branch", "fn f(c: Bool, xs: List<Int>) -> Int {\n    if c {\n        ys = xs;\n    };\n    return size(xs);\n};\nreturn f(true, [1]);")
        , ("several move errors", "xs = [1];\nys = xs;\nzs = xs;\nn = size(xs);\nreturn n;")
        , ("move part after whole moved", "struct S { xs: List<Int>, ys: List<Int> }; s = S { xs: [1], ys: [2] }; t = s; return size(s.xs);")
        , ("move whole after part moved", "struct S { xs: List<Int>, ys: List<Int> }; s = S { xs: [1], ys: [2] }; a = s.xs; t = s; return size(a);")
        , ("move out of list", "rows = push([], [1]);\nrow = get(rows, 0);\nrow = push(row, 2);\nreturn 0;")
        , ("move out of lent param", "fn f(xs: &List<Int>) -> List<Int> { return xs; }; return size(f([1]));")
        , ("move out of deref", "xs = [1]; r = &xs; ys = push(*r, 2); return size(ys);")
        , ("move out of drop struct", "struct D { p: Addr<Int>, b: Block<Int>, xs: List<Int> }; impl Drop for D { fn drop(self: Self) -> Int { Addr::free(self.p, self.b); return 0; }; }; (p, b) = Addr::alloc(1); d = D { p: p, b: b, xs: [1] }; ys = push(d.xs, 2); return size(ys);")
        , ("move out of non-copy struct", "struct P { x: Int, y: Int }; fn sum(p: P) -> Int { return p.x + p.y; }; p = P { x: 1, y: 2 }; return sum(p) + sum(p);")
        , ("move generic non-copy twice", "fn twice<T: Clone>(x: T) -> Int { a = push([], x); b = push(a, x); return size(b); }; return 0;")
        , ("move out of lent pack", "fn f<..T>(xs: &..T) -> Int { a = get(xs, 0); b = push([], a); return size(b); }; return f([1]);")
        , ("use pack after taking loop", "fn f<..T>(xs: ..T) -> Int { n = 0; for x in xs { n = n + 1; }; a = get(xs, 0); return n; }; return f([1]);")
        , ("two mut refs from holder", "struct W { r: &mut Int }; fn f(c: Int) -> Int { x = 1; w = W { r: &mut x }; q = w.r; p = w.r; *p = 41; *q = 42; return x; }; return f(1);")
        , ("two mut refs from holder after join", "struct W { r: &mut Int }; fn f(c: Int) -> Int { x = 1; w = W { r: &mut x }; q = w.r; d = 0; if c > 0 { d = 1; } else { d = 2; }; p = w.r; *p = 41; *q = 42; return d; }; return f(1);")
        , ("two mut refs from list", "fn f(c: Int) -> Int { x = 1; rs = push([], &mut x); p = get(rs, 0); q = get(rs, 0); *p = 41; *q = 42; return x; }; return f(1);")
        , ("two mut refs from box", "fn f(c: Int) -> Int { x = 1; b = Box::new(&mut x); p = Box::unbox(b); q = Box::unbox(b); *p = 41; *q = 42; return x; }; return f(1);")
        , ("assign through parent while reborrow live", "fn f(c: Int) -> Int { x = 1; q = &mut x; p = &mut *q; *q = 2; *p = 1; return 0; }; return f(1);")
        , ("read through parent while reborrow live", "fn f(c: Int) -> Int { x = 1; q = &mut x; p = &mut *q; y = *q; *p = 1; return y; }; return f(1);")
        , ("lend parent while reborrow live", "fn h(n: &Int) -> Int { return *n; }; fn f(c: Int) -> Int { x = 1; q = &mut x; p = &mut *q; y = h(q); *p = 1; return y; }; return f(1);")
        , ("reborrow in loop conflict", "fn f(c: Int) -> Int { x = 1; q = &mut x; i = 0; while i < 3 ~ { p = &mut *q; *q = i; *p = 1; i = i + 1; }; return 0; }; return f(1);")
        , ("reborrow of reborrow suspends first", "fn f(c: Int) -> Int { x = 1; q = &mut x; p = &mut *q; s = &mut *p; y = *q; *s = 1; return y; }; return f(1);")
        , ("mut param reborrow write conflict", "fn g(n: &mut Int) -> Int { p = &mut *n; *n = 2; *p = 1; return 0; }; fn f(c: Int) -> Int { x = 1; return g(&mut x); }; return f(1);")
        , ("mut param reborrow read conflict", "fn g(n: &mut Int) -> Int { p = &mut *n; y = *n; *p = 1; return y; }; fn f(c: Int) -> Int { x = 1; return g(&mut x); }; return f(1);")
        , ("shared borrow while holder has mut ref", "struct W { r: &mut Int }; fn f(c: Int) -> Int { x = 1; w = W { r: &mut x }; s = &x; y = *s; *w.r = 5; return y; }; return f(1);")
        , ("owner read while mut borrow live", "fn f(c: Int) -> Int { x = 1; q = &mut x; y = x; *q = 1; return y; }; return f(1);")
        , ("field read while mut borrow live", "struct V { a: Int, b: Int }; fn f(c: Int) -> Int { v = V { a: 1, b: 2 }; p = &mut v.a; y = v.a; *p = 3; return y; }; return f(1);")
        , ("list elem read while mut borrow live", "fn f(c: Int) -> Int { xs = [1, 2]; p = &mut get(xs, 0); y = get(xs, 0); *p = 3; return y; }; return f(1);")
        , ("owner tested in switch while mut borrow live", "fn f(c: Int) -> Int { x = 1; q = &mut x; y = 0; if x > 0 { y = 1; } else { y = 2; }; *q = 1; return y; }; return f(1);")
        , ("field lent mut and read in same call", "struct S { xs: List<Int>, n: Int }; fn f(a: &mut List<Int>, b: &List<Int>) -> Int writes(a) { *a = [7]; return size(b); }; s = S { xs: [1, 2], n: 5 }; return f(&mut s.xs, s.xs);")
        , ("whole lent mut and field read in same call", "struct S { xs: List<Int>, n: Int }; fn fs(a: &mut S, b: &List<Int>) -> Int writes(a) { return size(b); }; s = S { xs: [1], n: 5 }; return fs(&mut s, s.xs);")
        , ("field lent mut and moved in same call", "struct S { xs: List<Int>, n: Int }; fn fm(a: &mut List<Int>, b: List<Int>) -> Int writes(a) { return size(b); }; s = S { xs: [1], n: 5 }; return fm(&mut s.xs, s.xs);")
        , ("generic call stores reborrow in holder", genericHolder ++ "fn f(c: Int) -> Int { x = 1; y = 0; q = &mut x; h = Hg<&mut Int> { r: &mut y }; k = put(&mut h, &mut *q); *q = 2; p = h.r; *p = 1; return x; }; return f(1);")
        , ("generic call stores into either branch holder", "struct Holder<T> { v: T, n: Int }; fn putg<T>(c: &mut Holder<T>, x: T) -> Int { (*c).v = x; return 0; }; fn f(c: Bool) -> Int { x = 1; y = 0; y2 = 0; h1 = Holder<&mut Int> { v: &mut y, n: 0 }; h2 = Holder<&mut Int> { v: &mut y2, n: 0 }; r = if c { &mut h1 } else { &mut h2 }; k = putg(&mut *r, &mut x); v = x; p = h1.v; *p = 7; return v * 10 + x; }; return f(true);")
        , ("nested holder store via call", "struct Holder<T> { v: T, n: Int }; struct Wr<T> { c: &mut Holder<T>, n: Int }; fn putw<T>(w: &mut Wr<T>, r: T) -> Int { p = (*w).c; *p = Holder<T> { v: r, n: 0 }; return 0; }; fn f(c: Int) -> Int { x = 1; y = 0; h = Holder<&mut Int> { v: &mut y, n: 0 }; w = Wr<&mut Int> { c: &mut h, n: 0 }; k = putw(&mut w, &mut x); v = x; p = h.v; *p = 7; return v * 10 + x; }; return f(1);")
        , ("store ref through callers holder", holder ++ "fn f(c: Int) -> Int { x = 0; h = H { r: &mut x }; y = 1; return put(&mut h, &mut y); }; return f(0);")
        , ("call stores ref through callers holder", genericHolder ++ "fn g(h: &mut Hg<&mut Int>) -> Int { y = 1; return put(h, &mut y); }; x = 0; h = Hg<&mut Int> { r: &mut x }; return g(&mut h);")
        , ("return ref to own local", "fn bad() -> Block<&Int> { x = 1; (p, b) = Addr::alloc(1); b = Addr::write(p, 0, &x, b); return b; }; b = bad(); return 0;")
        , ("shared path write through", sharedHolder ++ "fn g(w: &W) -> Int { *w.r = 5; return 0; }; x = 0; w = W { r: &mut x }; return g(w);")
        , ("shared path mut borrow", sharedHolder ++ "fn g(w: &W) -> Int { q = w.r; p = &mut *q; *p = 5; return 0; }; x = 0; w = W { r: &mut x }; return g(w);")
        , ("shared path move out", sharedHolder ++ "fn wv(v: W) -> Int { *v.r = 5; return 0; }; fn g(w: &W) -> Int { p = w.r; return wv(W { r: p }); }; x = 0; w = W { r: &mut x }; return g(w);")
        , ("unused permission at return", "(p, b) = Addr::alloc(1); return 0;")
        , ("overwritten permission", "(p, b) = Addr::alloc(1); (p2, b) = Addr::alloc(1); Addr::free(p2, b); return 0;")
        , ("unused linear thread", "t = Thread::spawn(fn() -> Int => 1); return 0;")
        , ("thread joined twice", "t = Thread::spawn(fn() -> Int => 1); a = t.join(); b = t.join(); return a + b;")
        , ("move while borrowed", "xs = [1]; r = &xs; ys = xs; return size(*r) + size(ys);")
        , ("assign while borrowed", "x = 1; r = &x; x = 2; return *r;")
        , ("view disturbed holding drop", "struct D { p: Addr<Int>, b: Block<Int>, xs: List<Int> }; impl Drop for D { fn drop(self: Self) -> Int { Addr::free(self.p, self.b); return 0; }; }; struct Box2 { d: D }; (p1, b1) = Addr::alloc(1); (p2, b2) = Addr::alloc(1); b = Box2 { d: D { p: p1, b: b1, xs: [1] } }; v = b.d; b = Box2 { d: D { p: p2, b: b2, xs: [2] } }; return size(v.xs);")
        , ("addr get mut ref refused", "x = 1; (p, b) = Addr::alloc(1); b = Addr::write(p, 0, &mut x, b); r = Addr::get(p, 0, b); Addr::free(p, b); return *r;")
        ]

checkSpawnsParity :: IO TestResult
checkSpawnsParity = runAll
    [ checkLinked "valid move closure spawn" "xs = [1, 2]; t = Thread::spawn(move fn() -> Int => size(xs)); return t.join();"
    , checkLinked "valid pure closure spawn" "t = Thread::spawn(fn() -> Int => 41 + 1); return t.join();"
    , checkLinked "two threads joined" "a = Thread::spawn(fn() -> Int => 1); b = Thread::spawn(fn() -> Int => 2); return a.join() + b.join();"
    , compareCheckSpawns "not in library skips check" Set.empty (spawnFixture "closure_ref" closureRefDecl (TNamed "$closure$1" []) (Just TInt))
    , compareCheckSpawns "borrowing closure refused" spawnLib (spawnFixture "closure_ref" closureRefDecl (TNamed "$closure$1" []) (Just TInt))
    , compareCheckSpawns "borrowing closure multiple fields refused" spawnLib (spawnFixture "closure_two" closureTwoDecl (TNamed "$closure$2" []) (Just TInt))
    , compareCheckSpawns "non-closure ref param refused" spawnLib (spawnFixture "plain_ref" Map.empty (TRef TInt) (Just TInt))
    , compareCheckSpawns "ref return type refused" spawnLib (spawnFixture "ret_ref" Map.empty TInt (Just (TRef TInt)))
    , compareCheckSpawns "both param and return ref refused" spawnLib (spawnFixture "both_ref" closureRefDecl (TNamed "$closure$1" []) (Just (TMutRef TInt)))
    , compareCheckSpawns "clean spawn accepted" spawnLib (spawnFixture "clean" Map.empty TInt (Just TInt))
    , checkReversedEnumOrder "reversed enum order Z(ref) before A(int) accepts like Map.toList" (TRef TInt) TInt
    , checkReversedEnumOrder "reversed enum order Z(int) before A(ref) refuses like Map.toList" TInt (TRef TInt)
    ]
  where
    spawnName = "<std$thread$thread$Thread>::spawn"
    spawnLib = Set.singleton spawnName
    checkLinked label source =
        case compileModulesUsing bootstrapLoader libPackage (Modules.sourceSnapshot defaultLoadOptions source) `bindResult` lowerCompiledPackage of
            Error e -> pure (Just (label ++ ": compile/lower failed: " ++ e))
            Ok linked -> compareCheckSpawns label spawnLib linked
    closureRefDecl = Map.singleton "$closure$1" (M.StructDecl [("xs", TRef TInt), ("n", TInt)])
    closureTwoDecl = Map.singleton "$closure$2" (M.StructDecl [("a", TRef TInt), ("b", TMutRef TInt)])
    spawnFixture tag types paramTy retTy =
        let mainFn = M.Function "main" [] (Just TInt) (Map.singleton (M.Local 0) (M.LocalDecl TInt Nothing))
                (Map.singleton (M.BlockId 0) (M.BasicBlock [M.Assign (M.Local 0) (M.Use (M.Const (M.CInt 0)))] M.Return))
                [] [] [] [] [] M.emptySpec
            copyName = spawnName ++ "[" ++ tag ++ "]"
            spawnFn = M.Function copyName [M.Local 1] retTy
                (Map.fromList ([(M.Local 1, M.LocalDecl paramTy (Just "f"))] ++ [(M.Local 0, M.LocalDecl r Nothing) | Just r <- [retTy]]))
                (Map.singleton (M.BlockId 0) (M.BasicBlock [] M.Return))
                [] [] [] [] [] M.emptySpec
         in M.Program types (Map.singleton copyName spawnFn) mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing
    -- Reverse enum record order in raw MIR3 text so enum Z appears before enum A on the wire.
    checkReversedEnumOrder label zFieldTy aFieldTy =
        let types = Map.fromList
                [ ("A", M.EnumDecl [("SharedV", [("v", aFieldTy)])])
                , ("Z", M.EnumDecl [("SharedV", [("v", zFieldTy)])])
                ]
            prog = spawnFixture "rev" types (TVariant "SharedV") (Just TInt)
         in case programData prog of
                Error e -> pure (Just (label ++ ": programData failed: " ++ e))
                Ok input ->
                    let reversedInput = unlines (swapTypeOrder (lines input))
                        expected = checkSpawns spawnLib prog
                     in if reversedInput == input
                            then pure (Just (label ++ ": test setup failed to reverse enum A/Z order in MIR3"))
                            else do
                                res <- runProbeRaw (checkSpawnsRequest spawnLib reversedInput)
                                pure $ case (expected, res) of
                                    (Ok expProg, Ok (ExitSuccess, out, "")) ->
                                        compareProgram expProg{M.progCaptureStorage = Map.empty} out
                                    (Error expErr, Ok (ExitSuccess, "1\n", err)) ->
                                        let actualErr = stripTrailingNewline err
                                         in if actualErr == expErr
                                                then Nothing
                                                else Just (label ++ ": diagnostic mismatch\nEXPECTED:\n" ++ expErr ++ "\nACTUAL:\n" ++ actualErr)
                                    (Ok _, Ok (code, out, err)) ->
                                        Just (label ++ ": expected Ok, native exited " ++ show code ++ " stderr=" ++ err ++ " out=" ++ take 160 out)
                                    (Error expErr, Ok (code, out, err)) ->
                                        Just (label ++ ": expected Error (" ++ take 120 expErr ++ "), native exited " ++ show code ++ " stderr=" ++ err ++ " out=" ++ take 160 out)
                                    (_, Error e) -> Just (label ++ ": probe error: " ++ e)
    swapTypeOrder [] = []
    swapTypeOrder (l1 : l2 : rest)
        | "enum \"A\" " `isPrefixOf` l1 && "enum \"Z\" " `isPrefixOf` l2 = l2 : l1 : rest
    swapTypeOrder (x : xs) = x : swapTypeOrder xs

malformedRequestsRefused :: IO TestResult
malformedRequestsRefused = runAll
    [ expectRefused "empty input" ""
    , expectRefused "unknown command" "pass bogus\nprogram 0\n"
    , expectRefused "extra token on moves" "pass moves extra\nprogram 0\n"
    , expectRefused "extra token on finish-lowered" "pass finish-lowered extra\nprogram 0\n"
    , expectRefused "extra token on check-spawns" "pass check-spawns extra\nprogram 0\n"
    , expectRefused "single token header" "pass\nprogram 0\n"
    , expectRefused "tokenization error" "pass moves\n\"unterminated\n"
    , expectRefused "negative program line count" "pass moves\nprogram -1\n"
    , expectRefused "extra token on program line" "pass moves\nprogram 0 extra\n"
    , expectFinishLoweredAlias
    ]
  where
    expectRefused label req = do
        res <- runProbeRaw req
        pure $ case res of
            Ok (ExitSuccess, "1\n", err) | not (null (stripTrailingNewline err)) -> Nothing
            Ok (code, out, err) ->
                Just (label ++ ": expected (ExitSuccess, \"1\\n\", non-empty stderr), got (" ++ show code ++ ", " ++ show (take 120 out) ++ ", " ++ show err ++ ")")
            Error e -> Just (label ++ ": probe error: " ++ e)
    expectFinishLoweredAlias = case elaborateSourceLowered "return 1 + 2;" of
        Error e -> pure (Just ("finish-lowered alias elaborate failed: " ++ e))
        Ok lowered -> case (finishLowered lowered, writeCheckedLowered lowered) of
            (Ok expProg, Ok input) -> do
                let req = "pass finish-lowered\nprogram " ++ show (length (lines input)) ++ "\n" ++ input ++ nameProfilePrefix [input]
                res <- runProbeRaw req
                pure $ case res of
                    Ok (ExitSuccess, out, "") -> compareProgram expProg{M.progCaptureStorage = Map.empty} out
                    Ok (code, out, err) -> Just ("finish-lowered alias: native exited " ++ show code ++ " err=" ++ err ++ " out=" ++ take 160 out)
                    Error e -> Just ("finish-lowered alias: probe error: " ++ e)
            _ -> pure (Just "finish-lowered alias: fixture failed")

largeIndexIdentityParity :: IO TestResult
largeIndexIdentityParity = runAll
    [ compareFinishLowered "two distinct >Int64 literal indices do not overlap" (mkLowered directDistinctStmts)
    , compareFinishLowered "same >Int64 literal index conflicts with exact index in diagnostic" (mkLowered directSameStmts)
    , compareFinishLowered "two distinct >Int64 const-local indices do not overlap" (mkLowered constDistinctStmts)
    , compareFinishLowered "two distinct <Int64 negative literal indices do not overlap" (mkLowered negDistinctStmts)
    ]
  where
    big1 = 100000000000000000000 :: Integer
    big2 = 100000000000000000001 :: Integer
    neg1 = -100000000000000000000 :: Integer
    neg2 = -100000000000000000001 :: Integer
    l = M.Local
    cp = M.Copy . l
    cint = M.Const . M.CInt
    directDistinctStmts =
        [ M.Assign (l 1) (M.MakeList [cint 1, cint 2])
        , M.Assign (l 2) (M.Borrow (l 1) [M.RefIndex (cint big1)] True)
        , M.Assign (l 3) (M.Borrow (l 1) [M.RefIndex (cint big2)] True)
        , M.AssignRef (l 2) [] (M.Use (cint 10))
        , M.AssignRef (l 3) [] (M.Use (cint 20))
        , M.Assign (l 0) (M.Use (cint 0))
        ]
    directSameStmts =
        [ M.Assign (l 1) (M.MakeList [cint 1, cint 2])
        , M.Assign (l 2) (M.Borrow (l 1) [M.RefIndex (cint big1)] True)
        , M.Assign (l 3) (M.Borrow (l 1) [M.RefIndex (cint big1)] True)
        , M.AssignRef (l 2) [] (M.Use (cint 10))
        , M.AssignRef (l 3) [] (M.Use (cint 20))
        , M.Assign (l 0) (M.Use (cint 0))
        ]
    constDistinctStmts =
        [ M.Assign (l 1) (M.MakeList [cint 1, cint 2])
        , M.Assign (l 4) (M.Use (cint big1))
        , M.Assign (l 5) (M.Use (cint big2))
        , M.Assign (l 2) (M.Borrow (l 1) [M.RefIndex (cp 4)] True)
        , M.Assign (l 3) (M.Borrow (l 1) [M.RefIndex (cp 5)] True)
        , M.AssignRef (l 2) [] (M.Use (cint 10))
        , M.AssignRef (l 3) [] (M.Use (cint 20))
        , M.Assign (l 0) (M.Use (cint 0))
        ]
    negDistinctStmts =
        [ M.Assign (l 1) (M.MakeList [cint 1, cint 2])
        , M.Assign (l 2) (M.Borrow (l 1) [M.RefIndex (cint neg1)] True)
        , M.Assign (l 3) (M.Borrow (l 1) [M.RefIndex (cint neg2)] True)
        , M.AssignRef (l 2) [] (M.Use (cint 10))
        , M.AssignRef (l 3) [] (M.Use (cint 20))
        , M.Assign (l 0) (M.Use (cint 0))
        ]
    mkLowered stmts =
        let locals = Map.fromList
                [ (l 0, M.LocalDecl TInt Nothing)
                , (l 1, M.LocalDecl (TList TInt) (Just "xs"))
                , (l 2, M.LocalDecl (TMutRef TInt) (Just "p"))
                , (l 3, M.LocalDecl (TMutRef TInt) (Just "q"))
                , (l 4, M.LocalDecl TInt (Just "i1"))
                , (l 5, M.LocalDecl TInt (Just "i2"))
                ]
            mainFn = M.Function "main" [] (Just TInt) locals (Map.singleton (M.BlockId 0) (M.BasicBlock stmts M.Return)) [] [] [] [] [] M.emptySpec
            prog = M.Program Map.empty Map.empty mainFn Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Nothing
         in M.Lowered prog Set.empty Set.empty Set.empty Set.empty Set.empty Set.empty []

wholeSourceProofClean :: IO TestResult
wholeSourceProofClean = do
    snap <- probeSnapshot
    case compileModulesUsing bootstrapLoader libPackage snap of
        Error e -> pure (Just ("dev/mir-moves compile failed: " ++ e))
        Ok compiled ->
            let movesAssumes = concat [M.lowAssumes l | m <- compiledModules compiled, Ok l <- [compiledLowered m], isMovesMod (compiledModuleId m)]
                allAxioms = [(compiledModuleId m, ax) | m <- compiledModules compiled, ax <- ifAxioms (compiledInterface m)]
                allExterns = [(compiledModuleId m, ex) | m <- compiledModules compiled, ex <- Set.toList (ifExterns (compiledInterface m))]
             in case assumptionsOfPackage compiled of
                    Error e -> pure (Just ("assumptionsOfPackage failed: " ++ e))
                    Ok pkgAssumes
                        | not (null movesAssumes) ->
                            pure (Just ("lib/mir/moves/ has " ++ show (length movesAssumes) ++ " assumes"))
                        | not (null allAxioms) ->
                            pure (Just ("dev/mir-moves compiled package has " ++ show (length allAxioms) ++ " axioms"))
                        | not (null allExterns) ->
                            pure (Just ("dev/mir-moves compiled package has " ++ show (length allExterns) ++ " extern fns"))
                        | not (null pkgAssumes) ->
                            pure (Just ("dev/mir-moves compiled package has " ++ show (length pkgAssumes) ++ " trusted items:\n" ++ intercalate "\n" pkgAssumes))
                        | otherwise -> case lowerCompiledPackage compiled of
                            Error e -> pure (Just ("dev/mir-moves lower failed: " ++ e))
                            Ok linked ->
                                let linkedExterns = [name | name <- Map.keys (M.progFunctions linked), "extern " `isPrefixOf` name]
                                 in if not (null linkedExterns)
                                        then pure (Just ("linked dev/mir-moves program has extern fns: " ++ intercalate ", " linkedExterns))
                                        else do
                                            refused <- validationRefusals (oneMarkerEach linked)
                                            pure $ case refused of
                                                Error e -> Just ("validationRefusals failed: " ++ e)
                                                Ok [] -> Nothing
                                                Ok fs -> Just ("lib/mir/moves/ proof refusals (" ++ show (length fs) ++ "):\n" ++ intercalate "\n" fs)
  where
    isMovesMod (ModuleId "mir" (Just "moves")) = True
    isMovesMod (ModuleId "movesprobe" _) = True
    isMovesMod _ = False

emitterPassesParity :: IO TestResult
emitterPassesParity = do
    emitterRes <- cachedEmitter
    case emitterRes of
        Error e -> pure (Just ("cachedEmitter failed: " ++ e))
        Ok emitter -> do
            let runOne = runAll
                    [ checkMoveOk emitter "moves ok" "xs = push([1, 2], 3); return size(xs);"
                    , checkMoveRefused emitter "moves refused" "xs = [1, 2]; ys = xs; return size(xs);"
                    , checkLowerLists emitter "lower-lists ok" "xs = push([1, 2], 3); b = Box::new(42); return size(xs) + Box::unbox(b);"
                    , checkMalformed emitter
                    ]
            runOne
  where
    checkMoveOk emitter label source = case elaborateSourceLowered source of
        Error e -> pure (Just (label ++ ": elaborate failed: " ++ e))
        Ok lowered -> case (finishLowered lowered, writeCheckedLowered lowered) of
            (Ok expected, Ok wire) -> do
                let req = MirPass.movesRequest wire
                workerRes <- MirPass.runMovesPassWith (pure (Ok emitter)) req
                (code, singleOut, singleErr) <- Native.runWithInputFull emitter req
                pure $ case (workerRes, code, singleErr) of
                    (Ok actual, ExitSuccess, "") ->
                        let expClean = expected{M.progCaptureStorage = Map.empty}
                            actClean = actual{M.progCaptureStorage = Map.empty}
                         in case compareProgram expClean singleOut of
                                Just d -> Just (label ++ ": single-shot mismatch: " ++ d)
                                Nothing ->
                                    if actClean == expClean
                                        then Nothing
                                        else Just (label ++ ": worker Program mismatch")
                    (Error e, _, _) -> Just (label ++ ": worker error: " ++ e)
                    _ -> Just (label ++ ": single-shot failed: " ++ show (code, take 200 singleErr))
            (Error e, _) -> pure (Just (label ++ ": expected Ok, got: " ++ e))
            (_, Error e) -> pure (Just (label ++ ": wire error: " ++ e))
    checkMoveRefused emitter label source = case elaborateSourceLowered source of
        Error e -> pure (Just (label ++ ": elaborate failed: " ++ e))
        Ok lowered -> case (finishLowered lowered, writeCheckedLowered lowered) of
            (Error expErr, Ok wire) -> do
                let req = MirPass.movesRequest wire
                workerRes <- MirPass.runMovesPassWith (pure (Ok emitter)) req
                (code, singleOut, singleErr) <- Native.runWithInputFull emitter req
                pure $ case (workerRes, code, singleOut) of
                    (Error actErr, ExitSuccess, "1\n")
                        | actErr == expErr && stripTrailingNewline singleErr == expErr -> Nothing
                        | otherwise -> Just (label ++ ": diagnostic mismatch\nEXP: " ++ expErr ++ "\nWORKER: " ++ actErr ++ "\nSINGLE: " ++ singleErr)
                    _ -> Just (label ++ ": expected refusal, got worker=" ++ show (mapResult (const ()) workerRes) ++ " single=" ++ show (code, singleOut, take 160 singleErr))
            (Ok _, _) -> pure (Just (label ++ ": expected Error from Haskell finishLowered"))
            (_, Error e) -> pure (Just (label ++ ": wire error: " ++ e))
    checkLowerLists emitter label source = case elaborateSourceLowered source `bindResult` finishLowered `bindResult` eraseGhosts of
        Error e -> pure (Just (label ++ ": prepare failed: " ++ e))
        Ok erased -> case programData erased of
            Error e -> pure (Just (label ++ ": wire error: " ++ e))
            Ok wire -> do
                let req = MirPass.lowerListsRequest wire
                    expected = (rewriteLists Set.empty erased){M.progCaptureStorage = Map.empty}
                workerRes <- MirPass.runLowerListsPassWith (pure (Ok emitter)) req
                (code, singleOut, singleErr) <- Native.runWithInputFull emitter req
                pure $ case (workerRes, code, singleErr) of
                    (Ok actual, ExitSuccess, "") ->
                        let actClean = actual{M.progCaptureStorage = Map.empty}
                         in case compareProgram expected singleOut of
                                Just d -> Just (label ++ ": single-shot mismatch: " ++ d)
                                Nothing ->
                                    if actClean == expected
                                        then Nothing
                                        else Just (label ++ ": worker Program mismatch")
                    (Error e, _, _) -> Just (label ++ ": worker error: " ++ e)
                    _ -> Just (label ++ ": single-shot failed: " ++ show (code, take 200 singleErr))
    checkMalformed emitter = do
        badMoves <- MirPass.runMovesPassWith (pure (Ok emitter)) "pass moves\nbad\n"
        badLists <- MirPass.runLowerListsPassWith (pure (Ok emitter)) "pass lower-lists\ntersus-mir 3\n"
        pure $ case (badMoves, badLists) of
            (Error e1, Error e2)
                | not (null e1) && "lower-lists:" `isPrefixOf` e2 -> Nothing
            _ -> Just ("malformed pass requests were not refused cleanly: " ++ show (mapResult (const ()) badMoves, mapResult (const ()) badLists))

testMirMoves :: Test
testMirMoves = TestList "testMirMoves"
    [ TestCase "std library modules finishLowered parity" stdModulesParity
    , TestCase "accepted programs finishLowered parity" acceptedProgramsParity
    , TestCase "refused programs exact diagnostic parity" refusedProgramsParity
    , TestCase "examples finishLowered parity" examplesParity
    , TestCase "compiler packages finishLowered parity" compilerPackagesParity
    , TestCase "checkSpawns accepted, refused, and reversed enum order parity" checkSpawnsParity
    , TestCase "malformed command framing and finish-lowered alias" malformedRequestsRefused
    , TestCase "exact >Int64 literal and const-local array index identity parity" largeIndexIdentityParity
    , TestCase "emitter pass moves and pass lower-lists parity (worker and single-shot)" emitterPassesParity
    ]

testMirMovesProof :: Test
testMirMovesProof = TestList "testMirMovesProof"
    [ TestCase "whole-source proof validation of lib/mir/moves (0 refusals, 0 assumptions/axioms/externs)" wholeSourceProofClean
    ]
