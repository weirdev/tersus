module TestMirFusedPasses (testMirFusedPasses) where

import Data.List (isInfixOf, isPrefixOf)
import qualified Data.Map.Strict as Map
import System.Exit (ExitCode (..))

import Bootstrap (cachedSourceEmitter, emitWith, llvmOfOwned, tersusLlvm)
import Link (pruneProgram)
import qualified Mir as M
import MirData (readCheckedLowered, readProgram, writeOwnedProgram, writeOwnedProgramWithGhosts, writeProgram, writeProgramWithGhosts)
import MirHousekeeping (emitFusedPrunedWith, eraseGhosts, expandRefWrites, insertOwnership, verifyProgram)
import MirOwnershipData (ownershipInput, restoreOwnership)
import MirPass (programData, runMonoOwnershipPassWith)
import Native (runWithInputFull)
import Pipeline (compileSource, nativeProgram, ownedOfProgram, ownedSource, validatedSource)
import qualified Syntax as S
import TestHarness
import TestNative (clangAvailable)
import Types (OwnershipFacts (..), Size (..), Type (..))
import Utils

testMirFusedPasses :: Test
testMirFusedPasses = TestList "testMirFusedPasses"
    [ TestCase "pass verify matches standalone verifier for valid, malformed, and boxed-closure programs" verifyParity
    , TestCase "pass erase matches standalone eraser for permissions and Block::cast refusals" eraseParity
    , TestCase "pass prune-expand matches prune followed by expand and refuses malformed MIR3" pruneExpandParity
    , TestCase "pass mono-ownership-emit matches unfused mono, ownership, verify, and emit" monoOwnershipEmitParity
    , TestCase "pass ownership-emit matches unfused ownership, verify, emit, and exit-code separation" ownershipEmitParity
    , TestCase "final prune removes functions kept only by pre-mono proof metadata" postOwnershipPruneParity
    , TestCase "final prune keeps non-generic ghost and contract roots" postOwnershipRetainsMetadata
    , TestCase "pruned CLI emission keeps host capture and ownership-fact checks" prunedHostChecks
    , TestCase "tersusLlvm fused backend matches unfused ownedSource + llvmOfOwned byte-for-byte" endToEndFusedParity
    , TestCase "pass optimize simplifies CFG, early-drops pure temps, elides clones/literals, infers borrows, and verifies" mirOptimizePass
    ]

withSourceEmitter :: (FilePath -> IO TestResult) -> IO TestResult
withSourceEmitter run = do
    available <- clangAvailable
    if not available then pure Nothing else do
        built <- cachedSourceEmitter
        case built of
            Error e -> pure (Just ("stage 1 emitter: " ++ e))
            Ok exe -> run exe

orElse :: TestResult -> TestResult -> TestResult
orElse Nothing other = other
orElse failure _ = failure

verifyParity :: IO TestResult
verifyParity = withSourceEmitter $ \exe -> do
    let okSrc = "fn double(n: Int) -> Int { return n + n; }; return double(21);"
        fakeCapture = unlines
            [ "tersus-mir 1"
            , "struct \"List<Int>\" 4 \"addr\" addr int \"len\" int \"cap\" int \"blk\" block int"
            , "storage \"List\" \"Box\""
            , "function \"body\" params 1 1 returns some int sizeparams 0 typeparams 0 borrowed 1 1"
            , "local 0 none int"
            , "local 1 none named \"List\" 1 type int"
            , "block 0"
            , "assign 0 use const int 0"
            , "return"
            , "end"
            , "main \"main\" params 0 returns some int sizeparams 0 typeparams 0 borrowed 0"
            , "local 0 none int"
            , "local 1 none named \"List\" 1 type int"
            , "local 2 none closure fn 0 int"
            , "block 0"
            , "assign 2 packclosure move 1 const fn \"body\""
            , "assign 0 use const int 0"
            , "return"
            , "end"
            ]
    case compileSource okSrc of
        Error e -> pure (Just e)
        Ok okProg -> do
            rOk <- runWithInputFull exe ("pass verify\n" ++ writeProgram okProg)
            let badProg = okProg{M.progMain = (M.progMain okProg){M.fnBlocks = Map.singleton (M.BlockId 0) (M.BasicBlock [] (M.Goto (M.BlockId 99)))}}
            rBad <- runWithInputFull exe ("pass verify\n" ++ writeProgram badProg)
            rBox <- runWithInputFull exe ("pass verify\n" ++ fakeCapture)
            let refBad = verifyProgram badProg
            pure $ testAssertEq rOk (ExitSuccess, "OK\n", "")
                `orElse` (case (rBad, refBad) of
                    ((ExitSuccess, "1\n", err), Error expected) -> testAssertEq (trimEnd err) expected
                    _ -> Just ("unexpected verify bad result: " ++ show (rBad, refBad)))
                `orElse` testAssertEq rBox (ExitSuccess, "2\n", "boxed capture effects require source provenance\n")

eraseParity :: IO TestResult
eraseParity = withSourceEmitter $ \exe -> do
    let ptrSrc = "(p, b) = Addr::alloc(2); b = Addr::write(p, 0, 5, b); x = Addr::get(p, 0, b); b = Addr::dropValue(p, 0, b); return x + Addr::free(p, b);"
    case validatedSource ptrSrc of
        Error e -> pure (Just e)
        Ok validated -> case eraseGhosts validated of
            Error e -> pure (Just e)
            Ok expected -> do
                rOk <- runWithInputFull exe ("pass erase\n" ++ writeProgramWithGhosts validated)
                let badCast = validated
                        { M.progMain = (M.progMain validated)
                            { M.fnLocals = Map.insert (M.Local 90) (M.LocalDecl (TBlock TInt) Nothing)
                                (Map.insert (M.Local 91) (M.LocalDecl (TBlock (TArrayOf TInt (SizeConst 2))) Nothing) (M.fnLocals (M.progMain validated)))
                            , M.fnBlocks = Map.singleton (M.BlockId 0) (M.BasicBlock [M.Assign (M.Local 91) (M.ListOp M.BlockCast [M.Move (M.Local 90)])] M.Return)
                            }
                        }
                rBad <- runWithInputFull exe ("pass erase\n" ++ writeProgramWithGhosts badCast)
                pure $ testAssertEq rOk (ExitSuccess, writeProgram expected, "")
                    `orElse` (case rBad of
                        (ExitSuccess, "1\n", err) | not (null err) -> Nothing
                        other -> Just ("expected Block::cast refusal, got " ++ show other))

pruneExpandParity :: IO TestResult
pruneExpandParity = withSourceEmitter $ \exe -> do
    let src = unlines
            [ "struct Inner { v: Int };"
            , "struct Outer { inner: Inner, k: Int };"
            , "fn unused(x: Int) -> Int { return x + 1; };"
            , "o = Outer { inner: Inner { v: 1 }, k: 2 };"
            , "r = &mut o;"
            , "(*r).inner.v = 9;"
            , "return o.inner.v + o.k;"
            ]
    case compileSource src of
        Error e -> pure (Just e)
        Ok compiled0 -> do
            let main0 = M.progMain compiled0
                oLocal = head [l | (l, d) <- Map.toList (M.fnLocals main0), M.localName d == Just "o"]
                inject (M.BasicBlock stmts term) = M.BasicBlock
                    (stmts ++ [M.AssignRef oLocal [M.RefField "Outer" "inner", M.RefField "Inner" "v"] (M.Use (M.Const (M.CInt 7)))])
                    term
                compiled = compiled0{M.progMain = main0{M.fnBlocks = Map.adjust inject (M.BlockId 0) (M.fnBlocks main0)}}
            case (programData compiled, pruneProgram compiled `bindResult` expandRefWrites) of
                (Ok mir3, Ok expected) -> do
                    rOk <- runWithInputFull exe ("pass prune-expand\n" ++ mir3)
                    rBad <- runWithInputFull exe "pass prune-expand\nnot-mir\n"
                    pure $ (case rOk of
                        (ExitSuccess, out, "") -> case splitReceipt out of
                            Nothing -> Just ("missing MIR3 receipt in prune-expand output: " ++ take 160 out)
                            Just (receipt, mir2) -> case (readCheckedLowered receipt, readProgram mir2) of
                                (Ok pruned, Ok expanded) -> case restoreOwnership (M.lowProgram pruned) expanded of
                                    Error e -> Just ("restoreOwnership failed: " ++ e)
                                    Ok actual -> testAssertEq actual expected
                                        `orElse` testAssertEq (programData actual) (programData expected)
                                        `orElse` testAssertTrue (not (Map.member "unused" (M.progFunctions actual)))
                                (Error e, _) -> Just ("bad prune-expand receipt: " ++ e)
                                (_, Error e) -> Just ("bad prune-expand MIR2: " ++ e)
                        other -> Just ("unexpected prune-expand output: " ++ show other))
                        `orElse` testAssertEq rBad (ExitSuccess, "1\n", "the input is not full MIR version 3\n")
                (Error e, _) -> pure (Just e)
                (_, Error e) -> pure (Just e)

monoOwnershipEmitParity :: IO TestResult
monoOwnershipEmitParity = withSourceEmitter $ \exe -> do
    let genSrc = unlines
            [ "struct Wrap<T> { x: T };"
            , "fn keep<T>(w: Wrap<T>) -> T { return w.x; };"
            , "xs = [1, 2, 3];"
            , "ys = keep(Wrap<List<Int>> { x: xs });"
            , "return size(ys);"
            ]
        boxSrc = unlines
            [ "fn id<T>(x: T) -> T { return x; };"
            , "xs = id([1, 2]);"
            , "let f: Closure<fn() -> Int> = move fn() -> Int => size(xs);"
            , "return f();"
            ]
    r1 <- checkMonoEmit exe False genSrc
    r2 <- checkMonoEmit exe True boxSrc
    rVerifyFail <- case compileSource genSrc `bindResult` nativeProgram of
        Error e -> pure (Just e)
        Ok lowered ->
            let illTyped = lowered{M.progMain = (M.progMain lowered){M.fnBlocks = Map.singleton (M.BlockId 0) (M.BasicBlock [M.Assign (M.Local 0) (M.Use (M.Const (M.CBool True)))] M.Return)}}
             in case programData illTyped of
                Error e -> pure (Just e)
                Ok badMir3 -> do
                    res <- runWithInputFull exe ("pass mono-ownership-emit verify\n" ++ badMir3)
                    pruned <- runWithInputFull exe ("pass mono-ownership-emit verify-pruned\n" ++ badMir3)
                    pure $ case res of
                        (ExitSuccess, "2\n", err) | "is ill typed" `isInfixOf` err -> testAssertEq pruned res
                        other -> Just ("expected status 2 verify refusal on mono-ownership-emit, got " ++ show other)
    pure (r1 `orElse` r2 `orElse` rVerifyFail)
  where
    checkMonoEmit exe hasPack src = case compileSource src `bindResult` nativeProgram of
        Error e -> pure (Just e)
        Ok lowered -> case (programData lowered, compileSource src `bindResult` ownedOfProgram) of
            (Ok mir3, Ok owned) -> case writeOwnedProgram owned of
                Error e -> pure (Just e)
                Ok mir2 -> do
                    expectedIr <- emitWith exe mir2
                    let mode = if hasPack then "verify-pack" else "verify"
                    rFused <- runWithInputFull exe ("pass mono-ownership-emit " ++ mode ++ "\n" ++ mir3)
                    pruned <- case pruneProgram owned `bindResult` writeOwnedProgram of
                        Error e -> pure (Error e)
                        Ok text -> emitWith exe text
                    rPruned <- runWithInputFull exe ("pass mono-ownership-emit " ++ mode ++ "-pruned\n" ++ mir3)
                    pure $ case (expectedIr, pruned) of
                        (Error e, _) -> Just ("unfused emit failed: " ++ e)
                        (_, Error e) -> Just ("unfused emit after final prune failed: " ++ e)
                        (Ok want, Ok wantPruned) -> testAssertEq rFused (ExitSuccess, want, "")
                            `orElse` testAssertEq rPruned (ExitSuccess, wantPruned, "")
            (Error e, _) -> pure (Just e)
            (_, Error e) -> pure (Just e)

ownershipEmitParity :: IO TestResult
ownershipEmitParity = withSourceEmitter $ \exe -> do
    let plainSrc = unlines
            [ "struct Pair { a: Int, b: Int };"
            , "fn sum(p: Pair) -> Int { return p.a + p.b; };"
            , "return sum(Pair { a: 20, b: 22 });"
            ]
        boxSrc = "x = 40; let f: Closure<fn() -> Int> = move fn() -> Int => x + 2; return f();"
    case compileSource plainSrc `bindResult` nativeProgram of
        Error e -> pure (Just e)
        Ok lowered -> case (writeOwnedProgramWithGhosts (ownershipInput lowered), insertOwnership lowered `bindResult` writeOwnedProgram) of
            (Ok inputMir2, Ok ownedMir2) -> do
                expectedIr <- emitWith exe ownedMir2
                rPlain <- runWithInputFull exe ("pass ownership-emit verify\n" ++ inputMir2)
                let badVerify = lowered{M.progMain = (M.progMain lowered){M.fnBlocks = Map.singleton (M.BlockId 0) (M.BasicBlock [M.Assign (M.Local 0) (M.Use (M.Const (M.CBool True)))] M.Return)}}
                rBadVerify <- case writeOwnedProgramWithGhosts (ownershipInput badVerify) of
                    Error e -> pure (ExitFailure 1, "", e)
                    Ok badMir2 -> runWithInputFull exe ("pass ownership-emit verify\n" ++ badMir2)
                let badEmit = lowered{M.progMain = (M.progMain lowered){M.fnLocals = Map.insert (M.Local 99) (M.LocalDecl (TBlock TInt) Nothing) (M.fnLocals (M.progMain lowered))}}
                rBadEmit <- case writeOwnedProgramWithGhosts (ownershipInput badEmit) of
                    Error e -> pure (ExitFailure 1, "", e)
                    Ok badMir2 -> runWithInputFull exe ("pass ownership-emit\n" ++ badMir2)
                rBoxCheck <- case compileSource boxSrc `bindResult` nativeProgram of
                    Error e -> pure (Just e)
                    Ok boxLowered -> case (writeOwnedProgramWithGhosts (ownershipInput boxLowered), insertOwnership boxLowered `bindResult` writeOwnedProgram) of
                        (Ok bIn, Ok bOwned) -> do
                            bWant <- emitWith exe bOwned
                            bPack <- runWithInputFull exe ("pass ownership-emit verify-pack\n" ++ bIn)
                            pure $ case bWant of
                                Error e -> Just e
                                Ok want -> testAssertEq bPack (ExitSuccess, want, "")
                        (Error e, _) -> pure (Just e)
                        (_, Error e) -> pure (Just e)
                pure $ (case expectedIr of
                    Error e -> Just e
                    Ok want -> testAssertEq rPlain (ExitSuccess, want, ""))
                    `orElse` (case rBadVerify of
                        (ExitSuccess, "2\n", err) | "is ill typed" `isInfixOf` err -> Nothing
                        other -> Just ("expected status 2 verify refusal, got " ++ show other))
                    `orElse` (case rBadEmit of
                        (ExitSuccess, "3\n", err) | "does not support" `isInfixOf` err -> Nothing
                        other -> Just ("expected status 3 emit refusal, got " ++ show other))
                    `orElse` rBoxCheck
            (Error e, _) -> pure (Just e)
            (_, Error e) -> pure (Just e)

postOwnershipPruneParity :: IO TestResult
postOwnershipPruneParity = withSourceEmitter $ \exe -> case fixture `bindResult` pruneProgram of
    Error e -> pure (Just e)
    Ok prepared -> case programData prepared of
        Error e -> pure (Just e)
        Ok input -> do
            owned <- runMonoOwnershipPassWith (pure (Ok exe)) ("pass mono-ownership\n" ++ input)
            case owned `bindResult` pruneProgram `bindResult` writeOwnedProgram of
                Error e -> pure (Just e)
                Ok pruned -> do
                    old <- emitWith exe pruned
                    plain <- emitWith exe ("pass mono-ownership-emit verify\n" ++ input)
                    fused <- runWithInputFull exe ("pass mono-ownership-emit verify-pruned\n" ++ input)
                    let entry = M.progMain prepared
                        broken = prepared{M.progMain = entry{M.fnBlocks = Map.singleton (M.BlockId 0) (M.BasicBlock [] (M.Goto (M.BlockId 1)))}}
                    refusal <- case programData broken of
                        Error e -> pure (Just e)
                        Ok wire -> do
                            result <- runWithInputFull exe ("pass mono-ownership-emit verify-pruned\n" ++ wire)
                            pure (testAssertEq result (ExitSuccess, "1\n", "the ownership tool refused ownership: the ownership input has a negative block id, no block 0, or a jump to a block that is not there\n"))
                    let illTyped fn = fn{M.fnBlocks = Map.singleton (M.BlockId 0)
                            (M.BasicBlock [M.Assign (M.Local 0) (M.Use (M.Const (M.CBool True)))] M.Return)}
                        deadInvalid = prepared{M.progFunctions = Map.adjust illTyped "dead" (M.progFunctions prepared)}
                    verifiedFirst <- case programData deadInvalid of
                        Error e -> pure (Just e)
                        Ok wire -> do
                            result <- runWithInputFull exe ("pass mono-ownership-emit verify-pruned\n" ++ wire)
                            pure $ case result of
                                (ExitSuccess, "2\n", err) | "dead" `isInfixOf` err && "is ill typed" `isInfixOf` err -> Nothing
                                _ -> Just ("expected verifier to reject dead before pruning it, got " ++ show result)
                    pure $ case (old, plain) of
                        (Ok want, Ok unpruned) ->
                            testAssertEq (Map.keys (M.progFunctions prepared)) ["dead", "template"]
                                `orElse` testAssertTrue (not (symbol `isInfixOf` want) && symbol `isInfixOf` unpruned)
                                `orElse` testAssertEq fused (ExitSuccess, want, "")
                                `orElse` refusal `orElse` verifiedFirst
                        (Error e, _) -> Just e
                        (_, Error e) -> Just e
  where
    symbol = "@\"fn.dead\""
    fixture = proofFixture `bindResult` \p ->
        let entry = M.progMain p
            template = (M.progFunctions p Map.! "dead"){M.fnName = "template", M.fnTypeParams = ["T"]}
            withProof b = b{M.blockStatements = proofGhost "template" : M.blockStatements b}
         in Ok p{M.progMain = entry{M.fnBlocks = Map.map withProof (M.fnBlocks entry)}, M.progFunctions = Map.insert "template" template (M.progFunctions p)}

proofFixture :: Result M.Program String
proofFixture = readProgram (unlines ("tersus-mir 2" : body "function" "dead" 17 ++ body "main" "main" 42)) `bindResult` \p ->
    let entry = M.progMain p
        withProof b = b{M.blockStatements = proofGhost "dead" : M.blockStatements b}
     in Ok p{M.progMain = entry{M.fnBlocks = Map.map withProof (M.fnBlocks entry)}}
  where
    body :: String -> String -> Int -> [String]
    body kind n value =
        [ kind ++ " " ++ show n ++ " params 0 returns some int sizeparams 0 typeparams 0 borrowed 0"
        , "local 0 none int", "block 0", "assign 0 use const int " ++ show value, "return", "end"
        ]

proofRef :: String -> S.ValidationStatement
proofRef n = S.AssignProofVar "proof" (S.F (S.Val (S.VFnRef n)) [])

proofGhost :: String -> M.Statement
proofGhost = M.Ghost Map.empty . M.GhostValidation . proofRef

postOwnershipRetainsMetadata :: IO TestResult
postOwnershipRetainsMetadata = withSourceEmitter $ \exe -> case proofFixture of
    Error e -> pure (Just e)
    Ok p -> do
        let entry = M.progMain p
            spec = (M.fnSpec entry){M.specEnsures = [S.ProofAssert (S.FApp (S.CTerm (S.VFnRef "specified")) [])]}
            specified = (M.progFunctions p Map.! "dead"){M.fnName = "specified"}
            withSpec = p{M.progMain = entry{M.fnSpec = spec}, M.progFunctions = Map.insert "specified" specified (M.progFunctions p)}
        case programData withSpec of
            Error e -> pure (Just e)
            Ok input -> do
                owned <- runMonoOwnershipPassWith (pure (Ok exe)) ("pass mono-ownership\n" ++ input)
                case owned `bindResult` pruneProgram `bindResult` writeOwnedProgram of
                    Error e -> pure (Just e)
                    Ok pruned -> do
                        old <- emitWith exe pruned
                        fused <- runWithInputFull exe ("pass mono-ownership-emit verify-pruned\n" ++ input)
                        pure $ case old of
                            Error e -> Just e
                            Ok want -> testAssertTrue (all (`isInfixOf` want) ["@\"fn.dead\"", "@\"fn.specified\""])
                                `orElse` testAssertEq fused (ExitSuccess, want, "")

prunedHostChecks :: IO TestResult
prunedHostChecks = case proofFixture of
    Error e -> pure (Just e)
    Ok p -> do
        let entry = M.progMain p
            pack = M.Assign (M.Local 0) (M.PackClosure (M.Copy (M.Local 0)) "dead")
            badCapture = p{M.progMain = entry{M.fnBlocks = Map.singleton (M.BlockId 0) (M.BasicBlock [pack] M.Return)}}
            uncovered = p{M.progTypes = Map.singleton "Wrapper<Int>" (M.StructDecl []),
                M.progOwnership = Just (Map.singleton "Wrapper" (OwnershipFacts (Just "Copy") Nothing Nothing Nothing))}
            noEmitter = fail "a host refusal must not request the emitter"
        capture <- emitFusedPrunedWith noEmitter badCapture
        facts <- emitFusedPrunedWith noEmitter uncovered
        pure $ testAssertEq capture (Error "Ownership failed: In main: a boxed closure capture cannot contain references or permissions")
            `orElse` testAssertEq facts (Error "Type error: Wrapper<Int> has no checked ownership facts, and its declaration's facts may not apply to it")

splitReceipt :: String -> Maybe (String, String)
splitReceipt out = case break (isPrefixOf "data ") (lines out) of
    (records, header : remaining)
        | take 1 records == ["tersus-mir 3"] -> case words header of
            ["data", digits] -> case reads digits :: [(Integer, String)] of
                [(count, "")] | count >= 0 && show count == digits && header == "data " ++ digits && count <= toInteger (length remaining) ->
                    let (payload, mir2) = splitAt (fromInteger count) remaining
                     in Just (unlines (records ++ header : payload), unlines mir2)
                _ -> Nothing
            _ -> Nothing
    _ -> Nothing

trimEnd :: String -> String
trimEnd = reverse . dropWhile (== '\n') . reverse

endToEndFusedParity :: IO TestResult
endToEndFusedParity = do
    available <- clangAvailable
    if not available then pure Nothing else do
        let sources =
                [ "struct Wrap<T> { x: T }; fn keep<T>(w: Wrap<T>) -> T { return w.x; }; xs = [1, 2, 3]; return size(keep(Wrap<List<Int>> { x: xs }));"
                , "struct Pair { a: Int, b: Int }; fn sum(p: Pair) -> Int { return p.a + p.b; }; return sum(Pair { a: 20, b: 22 });"
                , "fn id<T>(x: T) -> T { return x; }; xs = id([1, 2]); let f: Closure<fn() -> Int> = move fn() -> Int => size(xs); return f();"
                ]
            checkOne src = do
                fused <- tersusLlvm src
                unfused <- case ownedSource src of
                    Error e -> pure (Error e)
                    Ok owned -> llvmOfOwned owned
                pure (testAssertEq fused unfused)
        results <- mapM checkOne sources
        pure (foldr orElse Nothing results)

mirOptimizePass :: IO TestResult
mirOptimizePass = withSourceEmitter $ \exe -> do
    -- 1. Multi-branch string dispatch: read-only string literals become Peek, drop blocks coalesce, passes verify
    let dispatchSrc = unlines
            [ "fn code(s: &String) -> Int {"
            , "    if s = \"alpha\" { return 1; };"
            , "    if s = \"beta\" { return 2; };"
            , "    if s = \"gamma\" { return 3; };"
            , "    return 0;"
            , "};"
            , "return code(\"beta\");"
            ]
        -- 2. Read-only aggregate param promoted to borrowed; mutated param stays owned
        borrowSrc = unlines
            [ "struct Pair { a: Int, b: Int };"
            , "fn readPair(p: Pair) -> Int { return p.a + p.b; };"
            , "fn bumpPair(p: Pair) -> Int { p = Pair { a: p.a + 1, b: p.b }; return p.a + p.b; };"
            , "return readPair(Pair { a: 1, b: 2 }) + bumpPair(Pair { a: 3, b: 4 });"
            ]
        -- 3. Pure clone-to-peek & clone-to-move elision
        cloneSrc = unlines
            [ "fn useClone(s: &String) -> Int {"
            , "    a = clone(s);"
            , "    if size(a) > 0 { return size(a); };"
            , "    return 0;"
            , "};"
            , "return useClone(\"hello\");"
            ]
        -- 4. Custom side-effecting Clone must NOT be elided
        effectCloneSrc = unlines
            [ "struct Mark { n: Int };"
            , "impl Clone for Mark {"
            , "    fn clone(self: &Self) -> Self [{ }] [{ affirm return = self; }] {"
            , "        writeByte(toByte(67));"
            , "        return Mark { n: self.n };"
            , "    };"
            , "};"
            , "fn keep(m: &Mark) -> Int { c = clone(m); return c.n; };"
            , "return keep(Mark { n: 7 });"
            ]
        -- 5. Empty list uses AddrNull (zero AddrAlloc 0), List::drop guards on cap > 0, and push/set on static String literals verify
        staticStrSrc = unlines
            [ "s = \"hello\";"
            , "s = push(s, toByte(33));"
            , "s = set(s, 0, toByte(72));"
            , "xs = [];"
            , "return size(s) + size(xs);"
            ]
        -- 6. Live-range clone-to-peek on a loop-reassigned local (not globally undisturbed)
        loopCloneSrc = unlines
            [ "fn totalLen(n: Int) -> Int [{ affirm n >= 0; }] [{ }] {"
            , "    s = \"a\";"
            , "    acc = 0;"
            , "    i = 0;"
            , "    while i < n [{ affirm i >= 0; affirm i <= n; }] shrinks n - i {"
            , "        tmp = clone(s);"
            , "        acc = acc + size(tmp);"
            , "        s = \"bc\";"
            , "        i = i + 1;"
            , "    };"
            , "    return acc;"
            , "};"
            , "return totalLen(3);"
            ]
        runOpt src = case ownedSource src of
            Error e -> pure (Error e)
            Ok owned -> case writeOwnedProgram owned of
                Error e -> pure (Error e)
                Ok mir1 -> do
                    (code, out, err) <- runWithInputFull exe ("pass optimize\n" ++ mir1)
                    if code /= ExitSuccess || not (null err)
                        then pure (Error ("pass optimize failed: " ++ show (code, err)))
                        else do
                            v <- runWithInputFull exe ("pass verify\n" ++ out)
                            if v /= (ExitSuccess, "OK\n", "")
                                then pure (Error ("optimized MIR failed verify: " ++ show v))
                                else pure (mapResult (\opt -> (owned, opt, out)) (readProgram out))
    r1 <- runOpt dispatchSrc
    r2 <- runOpt borrowSrc
    r3 <- runOpt cloneSrc
    r4 <- runOpt effectCloneSrc
    r5 <- runOpt staticStrSrc
    r6 <- runOpt loopCloneSrc
    pure $ (case r1 of
        Error e -> Just e
        Ok (before, after, text) ->
            let codeBefore = M.progFunctions before Map.! "code"
                codeAfter = M.progFunctions after Map.! "code"
                hasPeekMakeBox = any (\b -> any (\s -> case s of M.Peek _ (M.MakeBox _) -> True; _ -> False) (M.blockStatements b)) (Map.elems (M.fnBlocks codeAfter))
             in testAssertTrue (Map.size (M.fnBlocks codeAfter) < Map.size (M.fnBlocks codeBefore))
                `orElse` testAssertTrue hasPeekMakeBox
                `orElse` testAssertTrue ("tersus-mir 1" `isPrefixOf` text))
        `orElse` (case r2 of
            Error e -> Just e
            Ok (_, after, _) ->
                let rp = M.progFunctions after Map.! "readPair"
                    bp = M.progFunctions after Map.! "bumpPair"
                 in testAssertTrue (M.Local 1 `elem` M.fnBorrowed rp)
                    `orElse` testAssertTrue (M.Local 1 `notElem` M.fnBorrowed bp))
        `orElse` (case r3 of
            Error e -> Just e
            Ok (_, after, _) ->
                let fn = M.progFunctions after Map.! "useClone"
                    hasCloneCall = any (\b -> case M.blockTerminator b of M.Call (M.Const (M.CFn nm)) _ _ _ -> "Clone>::clone" `isInfixOf` nm; _ -> False) (Map.elems (M.fnBlocks fn))
                 in testAssertTrue (not hasCloneCall))
        `orElse` (case r4 of
            Error e -> Just e
            Ok (_, after, _) ->
                let fn = M.progFunctions after Map.! "keep"
                    hasCloneCall = any (\b -> case M.blockTerminator b of M.Call (M.Const (M.CFn nm)) _ _ _ -> "Clone>::clone" `isInfixOf` nm; _ -> False) (Map.elems (M.fnBlocks fn))
                    hasWriteByte = any (\b -> any (\s -> case s of M.Assign _ (M.ListOp M.WriteByte _) -> True; _ -> False) (M.blockStatements b)) (Map.elems (M.fnBlocks fn))
                 in testAssertTrue (hasCloneCall || hasWriteByte))
        `orElse` (case r5 of
            Error e -> Just e
            Ok (_, after, _) ->
                let listNewFns = [fn | (nm, fn) <- Map.toList (M.progFunctions after), "std$core$storage$listNew" `isPrefixOf` nm]
                    hasAllocZero fn = any (\b -> any (\s -> case s of M.Assign _ (M.ListOp M.AddrAlloc [M.Const (M.CInt 0)]) -> True; _ -> False) (M.blockStatements b)) (Map.elems (M.fnBlocks fn))
                    dropFns = [fn | (nm, fn) <- Map.toList (M.progFunctions after), "<std$core$types$List as std$core$ownership$Drop>::drop" `isPrefixOf` nm]
                    hasSwitch fn = any (\b -> case M.blockTerminator b of M.SwitchBool _ _ _ -> True; _ -> False) (Map.elems (M.fnBlocks fn))
                 in testAssertTrue (not (null listNewFns) && not (any hasAllocZero listNewFns))
                    `orElse` testAssertTrue (not (null dropFns) && all hasSwitch dropFns))
        `orElse` (case r6 of
            Error e -> Just e
            Ok (_, after, _) ->
                let fn = M.progFunctions after Map.! "totalLen"
                    hasCloneCall = any (\b -> case M.blockTerminator b of M.Call (M.Const (M.CFn nm)) _ _ _ -> "Clone>::clone" `isInfixOf` nm; _ -> False) (Map.elems (M.fnBlocks fn))
                 in testAssertTrue (not hasCloneCall))
