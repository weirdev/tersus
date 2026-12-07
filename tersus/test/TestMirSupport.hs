module TestMirSupport (testMirSupport) where

import Data.Char (ord)
import Data.List (isInfixOf, isPrefixOf)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

import qualified Interface as I
import Link (linkWithLibraries)
import qualified Mir as M
import MirEval (MirValue (..), runNamedFunction)
import MirMoves (finishLowered)
import qualified Modules as Mod
import qualified PackageCompile as Package
import ParsedFile (ParsedFile (..))
import qualified Syntax as S
import PreludeSource (mirPackageFiles, stdName)
import TestHarness (Test (..), TestResult, testAssertEq, testAssertErrorContains, testCase)
import Types (Type (..), Arg (..), Signature (..))
import Utils (Result (..), bindResult, flatResultMap, mapResult)

testMirSupport :: Test
testMirSupport = TestList "testMirSupport"
    [ TestParallel "actual tool snapshots"
        [ TestList name
            [ testCase label (inspect snapshot inspector)
            | (label, inspector) <- snapshotInspectors
            ]
        | (name, snapshot) <- toolSnapshots
        ]
    , TestList "emitter file boundaries"
        [ testCase "one six-file build unit preserves bare declarations and file imports" (inspect (snd (head toolSnapshots)) emitterFileLayout)
        , TestCase "embedded emitter files match their source files" emitterSourceSnapshot
        , testCase "missing same-module values import is refused" (emitterImportRefusal)
        , testCase "non-entry emitter files cannot execute" (emitterDeclarationRefusal)
        ]
    , TestList "rendering matches pre-extraction outputs"
        ([ testCase label (call (snd (head toolSnapshots)) fn args expected)
         | (fn, label, args, expected) <- renderingCases
         ] ++
         [ testCase (name ++ " local LLVM global escaping") (call snapshot (phasePrefix name ++ "global") [text "fn.", bytes [34, 92, 0, 195, 169]] (text "@\"fn.\\22\\5C\\00\\C3\\A9\""))
         | (name, snapshot) <- take 2 toolSnapshots
         ])
    , TestList "shared declaration and array helpers"
        [ testCase "lookup missing and empty declarations" (firstFailure
            [ callSupport "lookupDecl" [declarations, text "missing"] (MInt (-1))
            , callSupport "lookupDecl" [MList [], text ""] (MInt (-1))
            ])
        , testCase "borrowed declaration names and indices" (firstFailure
            [ callSupport "declName" [decl] (text name)
            | (name, decl) <- namedDeclarations
            ] `orFailure` firstFailure
            [ callSupport "lookupDecl" [declarations, text name] (MInt index)
            | (index, (name, _)) <- zip [0..] namedDeclarations
            ])
        , testCase "variant owner and struct constructor aliases" (firstFailure
            [ callSupport "ownerOf" [declarations, text "Choice::Wide"] (res True "Choice")
            , callSupport "ownerOf" [declarations, text "Pair"] (res True "Pair")
            , callSupport "ownerOf" [declarations, text "missing"] (res False "")
            , callSupport "canonical" [declarations, variant "Choice::Wide"] (named "Choice")
            , callSupport "canonical" [declarations, variant "Pair"] (named "Pair")
            , callSupport "canonical" [declarations, variant "missing"] (variant "missing")
            , callSupport "canonical" [declarations, named "Pair"] (named "Pair")
            ])
        , testCase "variants of structs, enums and missing names" (firstFailure
            [ callSupport "variantsOf" [declarations, text "Pair"] (MList [reader "Variant" [("name", text "Pair"), ("fields", pairFields)]])
            , callSupport "variantsOf" [declarations, text "Choice"] choiceVariants
            , callSupport "variantsOf" [declarations, text "missing"] (MList [])
            , callSupport "variantNamed" [choiceVariants, text "Choice::Wide"] (MBool True)
            , callSupport "variantNamed" [choiceVariants, text "missing"] (MBool False)
            , callSupport "isEnum" [declarations, text "Choice"] (MBool True)
            , callSupport "isEnum" [declarations, text "Pair"] (MBool False)
            , callSupport "isEnum" [declarations, text "missing"] (MBool False)
            ])
        , testCase "declared names retain named instances and resolve variants" (firstFailure
            [ callSupport "declaredName" [declarations, named "Vec<Int, 3>"] (res True "Vec<Int, 3>")
            , callSupport "declaredName" [declarations, variant "Choice::Wide"] (res True "Choice")
            , callSupport "declaredName" [declarations, intType] (res False "")
            ])
        , TestList "array classification"
            [ testCase label (firstFailure
                [ callSupport "sizedArray" [ty] (arrayInfo sized count (if sized then elemType else intType))
                , callSupport "isSizedArray" [ty] (MBool sized)
                , callSupport "isAggregate" [ty] (MBool aggregate)
                ])
            | (label, ty, elemType, sized, count, aggregate) <- arrayCases
            ]
        , testCase "notArray sentinel" (callSupport "notArray" [] (arrayInfo False 0 intType))
        , testCase "simpleLayout fixed-width and fallback" (firstFailure
            [ callSupport "simpleLayout" [byteType] (simple True 1 1)
            , callSupport "simpleLayout" [boolType] (simple True 1 1)
            , callSupport "simpleLayout" [word False 32] (simple True 4 4)
            , callSupport "simpleLayout" [named "Pair"] (simple False 8 8)
            , callSupport "wordLayout" [] (layout 8 8)
            ])
        , testCase "roundUp zero, aligned and nonaligned" (firstFailure
            [ callSupport "roundUp" [MInt n, MInt a] (MInt expected)
            | (n, a, expected) <- [(0, 8, 0), (8, 8, 8), (9, 8, 16), (3, 1, 3), (3, 0, 3)]
            ])
        ]
    , TestList "real phase-local layout controls"
        [ TestList name
            ([ testCase label (call snapshot (phasePrefix name ++ "layoutOf") [declarations, ty] (layout size align))
             | (label, ty, outcomes) <- layoutCases
             , let (size, align) = outcomes !! phase
             ] ++
             [ testCase label (call snapshot (phasePrefix name ++ "fieldsLayout") [declarations, fields] (expectedForPhase phase))
             | (label, fields, expectedForPhase) <- fieldsLayoutCases
             ])
        | (phase, (name, snapshot)) <- zip [0..] toolSnapshots
        ]
    ]

emitterFiles :: [String]
emitterFiles = ["emit", "functions", "helpers", "operations", "types", "values"]

emitterFileLayout :: (Mod.LoadedPackage, Package.CompiledPackage, M.Program) -> TestResult
emitterFileLayout (loaded, compiled, program) = firstFailure
    [ testAssertEq (map Mod.loadedFileStem files) emitterFiles
    , testAssertEq (length [m | m <- Package.compiledModules compiled, Package.compiledModuleId m == entryId]) 1
    , testAssertEq [name | file <- files, S.Assign name (S.Val S.VFunct{}) <- fileBody (Mod.loadedParsed file)]
        [name | file <- files, S.Assign name (S.Val S.VFunct{}) <- fileBody (Mod.loadedParsed file), '$' `notElem` name]
    , testAssertEq (length [() | file <- files, S.Assign _ (S.Val S.VFunct{}) <- fileBody (Mod.loadedParsed file)]) 186
    , firstFailure
        [ testAssertEq [Mod.loadedFileStem file | file <- files, name `elem` Mod.loadedDeclNames file] ["types"]
        | name <- ["ownsHeapWord", "hasDropHelper", "structuralCloneCopiesBoxedOwner", "cloneCandidate", "sharedCloneReceiver"]
        ]
    , testAssertEq (Set.fromList [name | file <- files, S.StructDef name _ _ _ <- fileBody (Mod.loadedParsed file)])
        (Set.fromList ["Held", "EmitResult", "Gen", "Sig", "Ctor", "Ctx", "LT", "LTG", "CtorAt", "FnOut", "Storage"])
    , testAssertEq (all (`Map.member` M.progFunctions program) ["ir", "outline", "bodies", "fieldOffset", "operandValue", "emitStatement", "emitFunction", stringThen]) True
    , firstFailure
        [ testAssertEq (Set.fromList [stem | ri <- Mod.loadedImports file, Mod.resolvedTargetModule ri == entryId, Just stem <- [Mod.resolvedTargetFile ri]]) (Set.fromList expected)
        | (stem, expected) <- [("emit", ["types", "values", "functions", "helpers"]), ("functions", ["types", "values", "operations"]), ("helpers", ["types"]), ("operations", ["types", "values"]), ("types", []), ("values", ["types"])]
        , file <- files, Mod.loadedFileStem file == stem
        ]
    ]
  where
    entryId = Mod.packageEntryModule loaded
    files = [file | m <- Mod.packageModules loaded, Mod.loadedModuleId m == entryId, file <- Mod.loadedModuleFiles m]

phasePrefix :: String -> String
phasePrefix "mir_verify" = "mir$verify$verify$"
phasePrefix "mir_erase" = "mir$erase$erase$"
phasePrefix _ = ""

phaseModuleId :: Mod.LoadedPackage -> Mod.ModuleId
phaseModuleId loaded = case Mod.moduleName (Mod.packageEntryModule loaded) of
    Just "mir_verify" -> Mod.ModuleId "mir" (Just "verify")
    Just "mir_erase" -> Mod.ModuleId "mir" (Just "erase")
    _ -> Mod.packageEntryModule loaded

phaseLocalOwners :: (Mod.LoadedPackage, Package.CompiledPackage, M.Program) -> TestResult
phaseLocalOwners (loaded, _, _) = firstFailure
    [ testAssertEq [Mod.loadedFileStem file | file <- files, name `elem` Mod.loadedDeclNames file]
        (if phase == Just "mir_erase" && name `elem` ["global", "slotsOf"] then [] else [if name `elem` ["EmitResult", "readEmitterInput"] then "emit" else owner])
    | name <- ["layoutOf", "fieldsLayout", "global", "slotsOf"] ++ (if phase == Just "emit" then ["<String>::then", "Held", "EmitResult", "readEmitterInput"] else [])
    ]
  where
    phase = Mod.moduleName (Mod.packageEntryModule loaded)
    owner = case phase of
        Just "emit" -> "types"
        Just "mir_verify" -> "verify"
        Just "mir_erase" -> "erase"
        _ -> maybe "" id phase
    files = [file | m <- Mod.packageModules loaded, Mod.loadedModuleId m == phaseModuleId loaded, file <- Mod.loadedModuleFiles m]

emitterSourceSnapshot :: IO TestResult
emitterSourceSnapshot = do
    actual <- mapM (\stem -> let path = "lib/mir/emit/" ++ stem ++ ".tersus" in do source <- readFile path; pure (path, source)) emitterFiles
    pure (firstFailure [testAssertEq (lookup path mirPackageFiles) (Just source) | (path, source) <- actual])

emitterImportRefusal :: TestResult
emitterImportRefusal = case Mod.loadFromEntry (Mod.resolverFromFiles changed) "lib/mir/emit/emit.tersus" of
    Left err -> Just ("removing the values import unexpectedly failed loading: " ++ err)
    Right (Mod.PackageResult pkg) -> testAssertErrorContains "covering import" (Package.compileModules (Mod.packageSnapshot pkg))
    Right _ -> Just "emitter stopped being a package"
  where
    changed = [(path, if path == "lib/mir/emit/functions.tersus" then unlines (filter (not . isPrefixOf "import mir::emit::values ") (lines source)) else source) | (path, source) <- mirPackageFiles]

emitterDeclarationRefusal :: TestResult
emitterDeclarationRefusal = case Mod.loadFromEntry (Mod.resolverFromFiles changed) "lib/mir/emit/emit.tersus" of
    Left err -> testAssertEq ("modules declare, programs run" `isInfixOf` err) True
    Right _ -> Just "a non-entry emitter file executed"
  where
    changed = [(path, if path == "lib/mir/emit/helpers.tersus" then source ++ "\nreturn 0;\n" else source) | (path, source) <- mirPackageFiles]

snapshotInspectors :: [(String, (Mod.LoadedPackage, Package.CompiledPackage, M.Program) -> TestResult)]
snapshotInspectors =
    [ ("one loaded and compiled support dependency", dependencyGraph)
    , ("shared definitions and Clone implementations have one owner", definitionOwners)
    , ("canonical codec and reader types cross the interface", canonicalTypes)
    , ("borrowed inputs and owned results survive lowering", borrowedMetadata)
    , ("phase layout calls shared symbols directly without forwarding", directCalls)
    , ("support unit identity deduplicates only identical units", supportUnitIdentity)
    , ("phase-local helper declarations retain their real file owner", phaseLocalOwners)
    ]

-- (function, case name, arguments, expected) on the first tool snapshot;
-- support functions are named through supportName, local ones in full.
renderingCases :: [(String, String, [MirValue], MirValue)]
renderingCases =
    [ (supportName "renderSize", "size " ++ label, [value], text expected)
    | (label, value, expected) <- sizeCases
    ]
        ++ [ (supportName "renderType", "type " ++ label, [value], text expected)
           | (label, value, expected) <- typeCases
           ]
        ++ [ (supportName "escaped", "escaped " ++ label, [value], text expected)
           | (label, value, expected) <- escapedCases
           ]
        ++ [ (supportName "noStrings", "noStrings empty", [], MList [])
           , (stringThen, "local String.then concatenates", [text "a", text "b"], text "ab")
           , (supportName "showInt", "showInt zero", [MInt 0], text "0")
           , (supportName "showInt", "showInt minimum signed word", [MInt (-9223372036854775808)], text "-9223372036854775808")
           , (supportName "joinWith", "join empty", [text ", ", MList []], text "")
           , (supportName "joinWith", "join preserves empty elements", [text ", ", MList [text "", text "x", text ""]], text ", x, ")
           , (supportName "beforeAngle", "beforeAngle empty", [text ""], text "")
           , (supportName "beforeAngle", "beforeAngle generic", [text "Vec<List<Int>, 3>"], text "Vec")
           , (supportName "beforeAngle", "beforeAngle plain", [text "Vec"], text "Vec")
           , (supportName "withoutBackticks", "withoutBackticks removes every backtick", [text "`Vec`<`Int`, 3>"], text "Vec<Int, 3>")
           ]
        ++ [ (supportName "hexUpper", "hex " ++ show n, [MInt n], MInt (toInteger (ord digit)))
           | (n, digit) <- zip [0 .. 15] "0123456789ABCDEF"
           ]

-- (case name, fields, expected layout for the phase): the Block row stays
-- phase-conditional, as the phases disagree on what a Block is.
fieldsLayoutCases :: [(String, MirValue, Int -> MirValue)]
fieldsLayoutCases =
    [ ("fieldsLayout padding", pairFields, const (layout 12 4))
    , ("fieldsLayout empty", MList [], const (layout 0 1))
    , ("fieldsLayout follows this phase's Block rule", MList [field "flag" byteType, field "permission" (unary "TBlock" intType), field "tail" byteType], \phase -> if phase == 1 then layout 24 8 else layout 2 1)
    ]

supportId :: Mod.ModuleId
supportId = Mod.ModuleId "mir" (Just "support")

supportName :: String -> String
supportName = ("mir$support$support$" ++)

sharedRecords :: [String]
sharedRecords = ["Res", "ArrayInfo", "Layout", "Simple"]

sharedFunctions :: [String]
sharedFunctions =
    [ "noStrings", "showInt", "joinWith", "beforeAngle", "withoutBackticks", "hexUpper", "escaped"
    , "renderSize", "renderType", "renderTypeWith", "runtimeTypeKey", "declName", "declNamed", "lookupDecl", "variantNamed", "ownerOf"
    , "canonical", "variantsOf", "isEnum", "notArray", "sizedArray"
    , "isSizedArray", "isAggregate", "declaredName", "roundUp", "wordLayout", "simpleLayout"
    ]

toolSnapshots :: [(String, Result (Mod.LoadedPackage, Package.CompiledPackage, M.Program) String)]
toolSnapshots = [(name, snapshot name) | name <- ["emit", "mir_verify", "mir_erase"]]
  where
    snapshot name = case Mod.loadFromEntry (Mod.resolverFromFiles mirPackageFiles) ("lib/mir/" ++ name ++ "/" ++ name ++ ".tersus") of
        Left err -> Error err
        Right (Mod.PackageResult loaded) -> Package.compileModules (Mod.packageSnapshot loaded) `bindResult` \compiled ->
            mapResult (\program -> (loaded, compiled, program)) (Package.lowerCompiledPackage compiled)
        Right _ -> Error "MIR tool snapshot did not load as a package"

inspect :: Result a String -> (a -> TestResult) -> TestResult
inspect (Error err) _ = Just err
inspect (Ok value) check = check value

firstFailure :: [TestResult] -> TestResult
firstFailure results = case [err | Just err <- results] of
    err : _ -> Just err
    [] -> Nothing

orFailure :: TestResult -> TestResult -> TestResult
orFailure Nothing other = other
orFailure failure _ = failure

dependencyGraph :: (Mod.LoadedPackage, Package.CompiledPackage, M.Program) -> TestResult
dependencyGraph (loaded, compiled, _) = firstFailure
    [ testAssertEq (length [() | modu <- Mod.packageModules loaded, Mod.loadedModuleId modu == supportId]) 1
    , testAssertEq (length [() | modu <- Package.compiledModules compiled, Package.compiledModuleId modu == supportId]) 1
    , testAssertEq (deps supportId) (Just (Set.fromList [Mod.ModuleId "data" (Just "codec"), Mod.ModuleId "mir" (Just "reader")]))
    , testAssertEq (deps (Mod.ModuleId "mir" (Just "reader"))) (Just (Set.singleton (Mod.ModuleId "data" (Just "codec"))))
    , testAssertEq (fmap (Set.member supportId) (deps (phaseModuleId loaded))) (Just True)
    , testAssertEq [Mod.loadedFilePath file | modu <- Mod.packageModules loaded, Mod.loadedModuleId modu == supportId, file <- Mod.loadedModuleFiles modu] ["lib/mir/support/support.tersus"]
    ]
  where
    deps id0 = case [Set.fromList [d | d <- Mod.loadedDependencies modu, Mod.modulePackage d /= "std"] | modu <- Mod.packageModules loaded, Mod.loadedModuleId modu == id0] of
        [dependencies] -> Just dependencies
        _ -> Nothing

definitionOwners :: (Mod.LoadedPackage, Package.CompiledPackage, M.Program) -> TestResult
definitionOwners (loaded, compiled, program) = firstFailure
    ([ testAssertEq [Package.compiledModuleId modu | modu <- modules, Map.member (supportName name) (I.ifTypes (Package.compiledInterface modu))] [supportId]
     | name <- sharedRecords
     ] ++
     [ testAssertEq [Package.compiledModuleId modu | modu <- modules, Map.member (supportName name) (I.ifFunctions (Package.compiledInterface modu))] [supportId]
     | name <- sharedFunctions
     ] ++
     [ testAssertEq [Package.compiledModuleId modu | modu <- modules, Set.member (stdName "core/ownership" "Clone", supportName name) (I.ifImpls (Package.compiledInterface modu))] [supportId]
     | name <- sharedRecords
     ] ++
     [ testAssertEq (Map.keysSet (I.ifTypes support)) (Set.fromList (map supportName sharedRecords))
     , testAssertEq (filter (`Map.member` M.progTypes program) (sharedRecords ++ ["Type", "Size", "TypeDecl", "Variant"])) []
     , testAssertEq (filter (`Map.member` M.progFunctions program) sharedFunctions) []
     , testAssertEq (filter (`Map.member` I.ifTypes entry) sharedRecords) []
     , testAssertEq (Map.member "Held" (M.progTypes program)) (Mod.moduleName (Mod.packageEntryModule loaded) == Just "emit")
     , testAssertEq (Map.member "Held" (I.ifTypes entry)) (Mod.moduleName (Mod.packageEntryModule loaded) == Just "emit")
     , testAssertEq (filter (`Map.member` I.ifFunctions support) [supportName "layoutOf", supportName "fieldsLayout", supportName "slotsOf", supportName "global"]) []
     , testAssertEq (all (`Map.member` I.ifFunctions phaseIface) [prefix ++ "layoutOf", prefix ++ "fieldsLayout"]) True
     , testAssertEq (Map.member (prefix ++ "slotsOf") (I.ifFunctions phaseIface)) (Mod.moduleName (Mod.packageEntryModule loaded) /= Just "mir_erase")
     , testAssertEq [Package.compiledModuleId modu | modu <- modules, Map.member stringThen (I.ifFunctions (Package.compiledInterface modu))]
         [Mod.packageEntryModule loaded | Mod.moduleName (Mod.packageEntryModule loaded) == Just "emit"]
     , testAssertEq (all (\name -> Map.member ("<" ++ supportName name ++ " as " ++ stdName "core/ownership" "Clone" ++ ">::clone") (M.progFunctions program)) sharedRecords) True
     ])
  where
    modules = Package.compiledModules compiled
    support = interfaceOf supportId compiled
    entry = interfaceOf (Mod.packageEntryModule loaded) compiled
    phaseIface = interfaceOf (phaseModuleId loaded) compiled
    prefix = maybe "" phasePrefix (Mod.moduleName (Mod.packageEntryModule loaded))

interfaceOf :: Mod.ModuleId -> Package.CompiledPackage -> I.ModuleInterface
interfaceOf id0 compiled = case [Package.compiledInterface modu | modu <- Package.compiledModules compiled, Package.compiledModuleId modu == id0] of
    [iface] -> iface
    _ -> error ("missing compiled interface " ++ show id0)

canonicalTypes :: (Mod.LoadedPackage, Package.CompiledPackage, M.Program) -> TestResult
canonicalTypes (_, compiled, program) = firstFailure
    [ testAssertEq (Map.lookup (supportName "Res") (M.progTypes program)) (Just (M.StructDecl [("ok", TBool), ("text", TNamed (stdName "string" "String") [])]))
    , testAssertEq (Map.lookup (supportName "Layout") (M.progTypes program)) (Just (M.StructDecl [("size", TInt), ("align", TInt)]))
    , testAssertEq (Map.lookup (supportName "ArrayInfo") (M.progTypes program)) (Just (M.StructDecl [("ok", TBool), ("length", TInt), ("elem", TNamed "data$codec$codec$Type" [])]))
    , testAssertEq (Map.lookup (supportName "Simple") (M.progTypes program)) (Just (M.StructDecl [("ok", TBool), ("layout", TNamed (supportName "Layout") [])]))
    , testAssertEq (Map.lookup "data$codec$codec$Type" (I.ifTypes (interfaceOf (Mod.ModuleId "data" (Just "codec")) compiled)) /= Nothing) True
    , testAssertEq (Map.lookup "data$codec$codec$Size" (I.ifTypes (interfaceOf (Mod.ModuleId "data" (Just "codec")) compiled)) /= Nothing) True
    , testAssertEq (Map.lookup "mir$reader$reader$TypeDecl" (I.ifTypes (interfaceOf (Mod.ModuleId "mir" (Just "reader")) compiled)) /= Nothing) True
    , testAssertEq (Map.lookup "mir$reader$reader$Variant" (I.ifTypes (interfaceOf (Mod.ModuleId "mir" (Just "reader")) compiled)) /= Nothing) True
    ]

borrowedMetadata :: (Mod.LoadedPackage, Package.CompiledPackage, M.Program) -> TestResult
borrowedMetadata (loaded, compiled, program) = firstFailure
    [ testAssertEq (Map.member stringThen (I.ifFunctions support)) False
    , if Mod.moduleName (Mod.packageEntryModule loaded) /= Just "emit" then Nothing
      else case Map.lookup stringThen (I.ifFunctions (interfaceOf (Mod.packageEntryModule loaded) compiled)) of
        Nothing -> Just "consumer does not own String.then"
        Just method -> firstFailure
            [ testAssertEq (I.fnSignature method) (Signature [string, TRef string] string [] [] [] [])
            , testAssertEq (I.fnRequires method, I.fnEnsures method) ([], [])
            ]
    ] `orFailure` firstFailure
    [ case (Map.lookup symbol (I.ifFunctions support), Map.lookup symbol (M.progFunctions program)) of
        (Just exported, Just lowered) -> firstFailure
            [ testAssertEq (I.fnSignature exported) (Signature params result [] [] [] [])
            , testAssertEq (M.fnBorrowed lowered) (M.fnParams lowered)
            , testAssertEq (M.fnMutBorrowed lowered, M.fnFrom lowered) ([], [])
            , testAssertEq (M.fnReturns lowered) (Just result)
            ]
        _ -> Just ("missing shared function " ++ symbol)
    | (name, params, result) <-
        [ ("declName", [TRef decl], string)
        , ("declNamed", [TRef decl, TRef string], TBool)
        , ("lookupDecl", [TRef (list decl), TRef string], TInt)
        , ("renderType", [TRef ty], string)
        , ("renderSize", [TRef (TNamed "data$codec$codec$Size" [])], string)
        , ("variantNamed", [TRef (list (TNamed "mir$reader$reader$Variant" [])), TRef string], TBool)
        , ("sizedArray", [TRef ty], TNamed (supportName "ArrayInfo") [])
        ]
    , let symbol = supportName name
    ]
  where
    support = interfaceOf supportId compiled
    string = TNamed (stdName "string" "String") []
    decl = TNamed "mir$reader$reader$TypeDecl" []
    ty = TNamed "data$codec$codec$Type" []
    list inner = TNamed (stdName "core/types" "List") [ArgType inner]

directCalls :: (Mod.LoadedPackage, Package.CompiledPackage, M.Program) -> TestResult
directCalls (loaded, compiled, program) = firstFailure
    [ case Map.lookup (supportName "lookupDecl") (M.progFunctions program) of
        Nothing -> Just "support lookupDecl was not lowered"
        Just fn -> testAssertEq
            [(M.localType local) | local <- Map.elems (M.fnLocals fn), M.localName local == Just "d"]
            [TRef (TNamed "mir$reader$reader$TypeDecl" [])]
    , testAssertEq (Set.fromList (map supportName ["simpleLayout", "sizedArray", "declaredName", "lookupDecl", "wordLayout", "roundUp"]) `Set.isSubsetOf` calls (prefix ++ "layoutOf")) True
    , testAssertEq (Set.member (supportName "roundUp") (calls (prefix ++ "fieldsLayout"))) True
    , testAssertEq (Set.member (prefix ++ "layoutOf") (calls (prefix ++ "fieldsLayout"))) True
    , testAssertEq (Set.member (supportName "declNamed") (calls (supportName "lookupDecl"))) True
    , testAssertEq (Set.member ("<" ++ stdName "string" "String" ++ ">::concat") (calls (supportName "joinWith"))) True
    , testAssertEq (Set.member "data$codec$codec$catStrings" (calls (supportName "joinWith"))) False
    , testAssertEq (Set.member (supportName "renderTypeWith") (calls (supportName "renderType"))) True
    , testAssertEq (Set.member (supportName "renderTypeWith") (calls (supportName "runtimeTypeKey"))) True
    , testAssertEq (Set.member "data$codec$codec$catStrings" (calls (supportName "renderTypeWith"))) True
    , testAssertEq (Set.member "data$codec$codec$catStrings" (calls (supportName "renderSize"))) True
    , testAssertEq (Set.member (if Mod.moduleName (Mod.packageEntryModule loaded) == Just "emit" then stringThen else "<" ++ stdName "string" "String" ++ ">::concat") (calls (prefix ++ "global"))) (Mod.moduleName (Mod.packageEntryModule loaded) /= Just "mir_erase")
    , testAssertEq [name | name <- Map.keys (I.ifFunctions entry), name `elem` sharedFunctions || any (\local -> ("$" ++ local) `isInfixOf` name && not ("<" `isPrefixOf` name)) sharedFunctions] []
    ]
  where
    entry = interfaceOf (Mod.packageEntryModule loaded) compiled
    prefix = maybe "" phasePrefix (Mod.moduleName (Mod.packageEntryModule loaded))
    calls name = case Map.lookup name (M.progFunctions program) of
        Nothing -> Set.empty
        Just fn -> Set.fromList [callee | block <- Map.elems (M.fnBlocks fn), M.Call (M.Const (M.CFn callee)) _ _ _ <- [M.blockTerminator block]]

supportUnitIdentity :: (Mod.LoadedPackage, Package.CompiledPackage, M.Program) -> TestResult
supportUnitIdentity (loaded, compiled, _) = inspect inputs $ \(libs, units, unit@(_, program)) -> firstFailure
    [ case (linkWithLibraries libs (units ++ [unit]), linkWithLibraries libs (units ++ [unit, unit])) of
        (Ok once, Ok twice) -> testAssertEq twice once
        (Error err, _) -> Just err
        (_, Error err) -> Just err
    , testAssertErrorContains "inconsistent units" (linkWithLibraries libs (units ++ [unit, (supportId, program{M.progFunctions = Map.delete (supportName "lookupDecl") (M.progFunctions program)})]))
    ]
  where
    libraries = Ok []
    inputs = libraries `bindResult` \libs ->
        imported `bindResult` \units -> mapResult (\unit -> (libs, units, unit)) (lowerSupportUnit loaded compiled)
    -- The support unit needs the imported frames, not the rest of the emitter's dependency tree.
    dependencies = Map.fromList [(Mod.loadedModuleId modu, Mod.loadedDependencies modu) | modu <- Mod.packageModules loaded]
    reachable = visit Set.empty [supportId]
    visit seen [] = seen
    visit seen (modu : pending)
        | Set.member modu seen = visit seen pending
        | otherwise = visit (Set.insert modu seen) (Map.findWithDefault [] modu dependencies ++ pending)
    imported = flatResultMap (\modu -> mapResult ((,) (Package.compiledModuleId modu)) (Package.compiledLowered modu `bindResult` finishLowered))
        [modu | modu <- Package.compiledModules compiled, let id0 = Package.compiledModuleId modu,
            id0 /= supportId, Mod.modulePackage id0 == "std" || Set.member id0 reachable]

lowerSupportUnit :: Mod.LoadedPackage -> Package.CompiledPackage -> Result (Mod.ModuleId, M.Program) String
lowerSupportUnit loaded compiled =
    case ([m | m <- Mod.packageModules loaded, Mod.loadedModuleId m == supportId], [m | m <- Package.compiledModules compiled, Package.compiledModuleId m == supportId]) of
        ([_], [modu]) -> mapResult ((,) supportId) (Package.compiledLowered modu `bindResult` finishLowered)
        _ -> Error "expected one loaded and compiled support unit"

call :: Result (Mod.LoadedPackage, Package.CompiledPackage, M.Program) String -> String -> [MirValue] -> MirValue -> TestResult
call snapshot name args expected = inspect snapshot $ \(_, _, program) ->
    case runNamedFunction program name args of
        Error err -> Just (name ++ ": " ++ err)
        Ok actual -> testAssertEq actual (Just expected)

callSupport :: String -> [MirValue] -> MirValue -> TestResult
callSupport name = call (snd (head toolSnapshots)) (supportName name)

-- The method String.then, by the name the compiled program gives it
stringThen :: String
stringThen = "<" ++ stdName "string" "String" ++ ">::then"

text :: String -> MirValue
text = bytes . map ord

bytes :: [Int] -> MirValue
bytes values = MData (stdName "string" "String") [("bytes", MList (map (MInt . toInteger) values))]

codec :: String -> [(String, MirValue)] -> MirValue
codec name = MData ("data$codec$codec$" ++ name)

reader :: String -> [(String, MirValue)] -> MirValue
reader name = MData ("mir$reader$reader$" ++ name)

intType, byteType, boolType :: MirValue
intType = codec "Type::TInt" []
byteType = codec "Type::TByte" []
boolType = codec "Type::TBool" []

unary :: String -> MirValue -> MirValue
unary tag inner = codec ("Type::" ++ tag) [(if tag == "TList" then "elem" else "inner", inner)]

word :: Bool -> Integer -> MirValue
word signed bits = codec "Type::TWord" [("signed", MBool signed), ("bits", MInt bits)]

named :: String -> MirValue
named name = codec "Type::TNamed" [("name", text name), ("base", text name), ("argc", MInt 0), ("argTokens", MList [])]

variant :: String -> MirValue
variant name = codec "Type::TVariant" [("name", text name)]

array :: MirValue -> MirValue -> MirValue
array elemType size = codec "Type::TArray" [("elem", elemType), ("size", size)]

constantSize :: Integer -> MirValue
constantSize n = codec "Size::SConst" [("n", MInt n)]

anySize :: MirValue
anySize = codec "Size::SAny" []

parameterSize :: MirValue
parameterSize = codec "Size::SParam" [("name", text "n")]

layout :: Integer -> Integer -> MirValue
layout size align = MData (supportName "Layout") [("size", MInt size), ("align", MInt align)]

res :: Bool -> String -> MirValue
res ok value = MData (supportName "Res") [("ok", MBool ok), ("text", text value)]

arrayInfo :: Bool -> Integer -> MirValue -> MirValue
arrayInfo ok count elemType = MData (supportName "ArrayInfo") [("ok", MBool ok), ("length", MInt count), ("elem", elemType)]

simple :: Bool -> Integer -> Integer -> MirValue
simple ok size align = MData (supportName "Simple") [("ok", MBool ok), ("layout", layout size align)]

field :: String -> MirValue -> MirValue
field name ty = reader "Field" [("name", text name), ("ty", ty)]

pairFields, choiceVariants, declarations :: MirValue
pairFields = MList [field "byte" byteType, field "wide" (word True 32), field "flag" boolType]
choiceVariants = MList
    [ reader "Variant" [("name", text "Choice::Empty"), ("fields", MList [])]
    , reader "Variant" [("name", text "Choice::Wide"), ("fields", MList [field "wide" intType, field "flag" byteType])]
    ]
declarations = MList (map snd namedDeclarations)

namedDeclarations :: [(String, MirValue)]
namedDeclarations =
    [ ("Empty", struct "Empty" (MList []))
    , ("Pair", struct "Pair" pairFields)
    , ("Choice", reader "TypeDecl::DEnum" [("name", text "Choice"), ("variants", choiceVariants)])
    , ("Vec<Int, 3>", struct "Vec<Int, 3>" (MList [field "items" (array intType (constantSize 3))]))
    , ("List<Int>", struct "List<Int>" (MList [field "addr" (unary "TAddr" intType), field "len" intType, field "cap" intType]))
    , ("Box<Int>", struct "Box<Int>" (MList [field "addr" (unary "TAddr" intType)]))
    ]
  where
    struct name fields = reader "TypeDecl::DStruct" [("name", text name), ("fields", fields)]

sizeCases :: [(String, MirValue, String)]
sizeCases =
    [ ("constant", constantSize 0, "0")
    , ("any", anySize, "?")
    , ("parameter", parameterSize, "n")
    , ("variable", codec "Size::SVar" [("n", MInt 17)], "_17")
    ]

typeCases :: [(String, MirValue, String)]
typeCases =
    [ ("Int", intType, "Int")
    , ("Byte", byteType, "Byte")
    , ("Bool", boolType, "Bool")
    , ("list", unary "TList" byteType, "List<Byte>")
    , ("box", unary "TBox" intType, "Box<Int>")
    , ("array", array boolType (constantSize 3), "Array<Bool, 3>")
    , ("unsized array", array intType anySize, "Array<Int, ?>")
    , ("size parameter", array intType parameterSize, "Array<Int, n>")
    , ("borrow", unary "TRef" intType, "&Int")
    , ("update borrow", unary "TMutRef" intType, "&mut Int")
    , ("address", unary "TAddr" byteType, "Addr<Byte>")
    , ("permission", unary "TBlock" intType, "Block<Int>")
    , ("uninitialized", unary "TUninit" byteType, "Uninit<Byte>")
    , ("signed word", word True 16, "I16")
    , ("unsigned word", word False 32, "U32")
    , ("type parameter", codec "Type::TParam" [("name", text "T")], "T")
    , ("forall types before sizes", codec "Type::TForall" [("sizes", MList [text "n"]), ("types", MList [text "T", text "U"]), ("body", intType)], "<T, U, n>Int")
    , ("empty forall", codec "Type::TForall" [("sizes", MList []), ("types", MList []), ("body", intType)], "<>Int")
    , ("function", codec "Type::TFn" [("args", MList [intType, unary "TRef" byteType]), ("ret", boolType)], "fn(Int, &Byte) -> Bool")
    , ("nullary function", codec "Type::TFn" [("args", MList []), ("ret", intType)], "fn() -> Int")
    , ("named generic strips backticks only", codec "Type::TNamed" [("name", text "`Vec`<`Int`, 3>"), ("base", text "deliberatelyDifferent"), ("argc", MInt 9), ("argTokens", MList [])], "Vec<Int, 3>")
    , ("empty named", named "", "")
    , ("variant retains backticks", variant "`Choice`::Wide", "`Choice`::Wide")
    , ("unknown variable", codec "Type::TVar" [("n", MInt 12)], "?")
    ]

escapedCases :: [(String, MirValue, String)]
escapedCases =
    [ ("empty", text "", "")
    , ("ASCII generic", text "Vec<Int, 3>::make", "Vec<Int, 3>::make")
    , ("LLVM delimiters", bytes [34, 92], "\\22\\5C")
    , ("control and ASCII boundaries", bytes [0, 9, 10, 31, 32, 126, 127, 255], "\\00\\09\\0A\\1F ~\\7F\\FF")
    , ("UTF-8 bytes", bytes [195, 169, 228, 184, 173], "\\C3\\A9\\E4\\B8\\AD")
    ]

arrayCases :: [(String, MirValue, MirValue, Bool, Integer, Bool)]
arrayCases =
    [ ("zero sized", array byteType (constantSize 0), byteType, True, 0, True)
    , ("sized", array byteType (constantSize 3), byteType, True, 3, True)
    , ("unsized", array byteType anySize, byteType, False, 0, False)
    , ("parameter sized is not constant or unsized", array byteType parameterSize, byteType, False, 0, False)
    , ("variable sized is not constant or unsized", array byteType (codec "Size::SVar" [("n", MInt 2)]), byteType, False, 0, False)
    , ("legacy list is not array", unary "TList" byteType, byteType, False, 0, False)
    , ("boxed array is not inline", unary "TBox" (array byteType (constantSize 3)), byteType, False, 0, False)
    , ("named container is aggregate", named "List<Int>", intType, False, 0, True)
    , ("variant is aggregate", variant "Choice::Wide", intType, False, 0, True)
    ]

layoutCases :: [(String, MirValue, [(Integer, Integer)])]
layoutCases =
    [ ("Int", intType, same (8, 8))
    , ("Bool", boolType, same (1, 1))
    , ("Byte", byteType, same (1, 1))
    , ("I16", word True 16, same (2, 2))
    , ("U32", word False 32, same (4, 4))
    , ("Block stays phase local", unary "TBlock" intType, [(0, 1), (8, 8), (0, 1)])
    , ("Uninit stays phase local", unary "TUninit" byteType, [(1, 1), (8, 8), (1, 1)])
    , ("legacy TList stays phase local", unary "TList" intType, [(8, 8), (24, 8), (24, 8)])
    , ("legacy boxed sized array stays phase local", unary "TBox" (array intType (constantSize 3)), [(8, 8), (24, 8), (24, 8)])
    , ("legacy boxed unsized array stays phase local", unary "TBox" (array intType anySize), [(8, 8), (24, 8), (24, 8)])
    , ("scalar legacy Box", unary "TBox" intType, same (8, 8))
    , ("named List follows declaration", named "List<Int>", same (24, 8))
    , ("named Box follows declaration", named "Box<Int>", same (8, 8))
    , ("empty struct", named "Empty", same (0, 1))
    , ("padded struct", named "Pair", same (12, 4))
    , ("enum tag and widest payload", named "Choice", same (24, 8))
    , ("enum variant alias", variant "Choice::Wide", same (24, 8))
    , ("struct constructor alias", variant "Pair", same (12, 4))
    , ("named generic instance", named "Vec<Int, 3>", same (24, 8))
    , ("missing declaration fallback", named "missing", same (8, 8))
    , ("zero array retains element alignment", array (word True 32) (constantSize 0), same (0, 4))
    , ("sized inline array", array byteType (constantSize 3), same (3, 1))
    , ("nested inline array", array (array byteType (constantSize 3)) (constantSize 2), same (6, 1))
    , ("array of padded structs", array (named "Pair") (constantSize 2), same (24, 4))
    , ("unsized inline array fallback", array intType anySize, same (8, 8))
    , ("parameter sized array fallback", array byteType parameterSize, same (8, 8))
    ]
  where
    same result = replicate 3 result
