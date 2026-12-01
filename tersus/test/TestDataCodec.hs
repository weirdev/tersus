module TestDataCodec (testDataCodec) where

import Data.List (nub, sort)
import ElaboratorTool (bootstrapLoader)
import qualified Modules as Mod
import qualified PackageCompile
import PreludeSource (toolPackageFiles, parserPackageFiles)
import qualified TersusParser
import qualified MirHousekeeping
import MirData (writeOwnedProgram)
import Seed (compilerSnapshotHash)
import LlvmRuntime (runtimeSource)
import Hash (fingerprint)
import DataCodec (parseLine, tokenize, typeP, typeTokens)
import MirEval (fromMirValue, runProgramEnv, RunEnv (..), Outcome (..))
import Syntax (Value (..))
import Types (Arg (..), FnClause (..), FnClauseToken (..), FnContract (..), Type (..), instanceName)
import TestHarness
import Utils

entries :: [FilePath]
entries =
    [ "lib/ast_reader/ast_reader.tersus"
    , "lib/parser/parser.tersus"
    , "lib/mir/reader/reader.tersus"
    , "lib/mir/mir_reader/mir_reader.tersus"
    , "lib/mir/emit/emit.tersus"
    , "lib/mir/mir_verify/mir_verify.tersus"
    , "lib/mir/mir_erase/mir_erase.tersus"
    ]

sharing :: FilePath -> TestResult
sharing entry = case Mod.loadFromEntry (Mod.resolverFromFiles toolPackageFiles) entry of
    Left err -> Just err
    Right (Mod.PackageResult pkg) ->
        let codecs = [file | modu <- Mod.packageModules pkg, Mod.loadedModuleId modu == Mod.ModuleId "data" (Just "codec"), file <- Mod.loadedModuleFiles modu]
            imported = [ri | modu <- Mod.packageModules pkg, file <- Mod.loadedModuleFiles modu, ri <- Mod.loadedImports file, Mod.resolvedTargetModule ri == Mod.ModuleId "data" (Just "codec")]
            declared = [name | file <- codecs, name <- Mod.loadedDeclNames file, name `elem` shared]
            through = "data$codec$codec" : ["data$codec$codec$" ++ name | name <- shared]
         in if length codecs /= 1 || null imported || any ((`notElem` through) . Mod.resolvedCanonical) imported || sort declared /= sort shared
                then Just "consumer does not use one canonical shared codec"
                else Nothing
    Right _ -> Just "codec consumer is standalone"
  where
    shared = ["Token", "Parsed", "Size", "Type"]

codecRun :: String -> (Outcome -> TestResult) -> IO TestResult
codecRun source check = pure $ case Mod.loadFromEntry (Mod.resolverFromFiles (toolPackageFiles ++ [("lib/codec_test/package.tersus", ""), ("lib/codec_test/main.tersus", source)])) "lib/codec_test/main.tersus" of
    Left err -> Just err
    Right (Mod.PackageResult pkg) ->
        -- The compiler's own code uses the bootstrap loader, not the end-user validation setup.
        case PackageCompile.compileModulesWith bootstrapLoader (Mod.packageSnapshot pkg) `bindResult` PackageCompile.lowerCompiledPackage
                `bindResult` runProgramEnv RunEnv{envArgs = [], envInput = "", envFile = const Nothing} of
        Error err -> Just err
        Ok outcome -> check outcome
    Right _ -> Just "codec fixture is standalone"

readerBounds :: IO TestResult
readerBounds = codecRun (unlines
    [ "import data::codec::codec { parseInt, tokenize, typeAt };"
    , "good = parseInt(\"-9223372036854775808\"); hi = parseInt(\"9223372036854775807\");"
    , "over = parseInt(\"9223372036854775808\"); under = parseInt(\"-9223372036854775809\"); paren = parseInt(\"(1)\");"
    , "escape = tokenize(\"\\\"\\\\x41\\\"\"); bad = tokenize(\"\\\"\\\\xAF\"); lower = tokenize(\"\\\"\\\\xaf\\\"\");"
    , "truncated = tokenize(\"fn 2 int\"); if !truncated.ok || size(truncated.value) <= 0 { return false; }; ty = typeAt(truncated.value, 0);"
    , "return good.ok && good.value = 0 - 9223372036854775807 - 1 && hi.ok && hi.value = 9223372036854775807 && !over.ok && !under.ok && !paren.ok && escape.ok && !bad.ok && !lower.ok && !ty.ok;"
    ]) (\outcome -> testAssertEq (fmap fromMirValue (outValue outcome)) (Just (VBool True)))

writerMetadata :: IO TestResult
writerMetadata = codecRun (unlines
    [ "import data::codec::codec { tokenize, typeAt, printType, printName, printSize, Size };"
    , "tokens = tokenize(\"named \\\"Packet\\\" 2 size p \\\"n\\\" type array byte c 3\");"
    , "if !tokens.ok || size(tokens.value) <= 0 { return 1; }; ty = typeAt(tokens.value, 0); n = printType(ty.value);"
    , "n = printName(\"\\\"\\\\\\n\"); n = printSize(Size::SVar { n: -7 });"
    ]) (\outcome -> firstFailure
        [ testAssertEq (outStdout outcome) " named \"Packet\" 2 size p \"n\" type array byte c 3 \"\\x22\\x5C\\x0A\" v -7"
        , testAssertEq (outStderr outcome) ""
        ])

contractFnType :: Type
contractFnType =
    TFnContract
        [TInt, TBool]
        TInt
        ( FnContract
            ["x", ""]
            [FnClause [FnWord "affirm", FnName "x", FnWord "gt", FnWord "0"]]
            [FnClause [FnWord "affirm", FnWord "return", FnWord "gt", FnWord "0"]]
        )

parsedType :: String -> Result Type String
parsedType text = tokenize text `bindResult` parseLine typeP

haskellContractTypes :: TestResult
haskellContractTypes =
    firstFailure
        [ testAssertEq (typeTokens (TFn [TInt, TBool] TInt)) ["fn", "2", "int", "bool", "int"]
        , testAssertEq (parsedType "fn 2 int bool int") (Ok (TFn [TInt, TBool] TInt))
        , testAssertEq (parsedType (unwords (typeTokens contractFnType))) (Ok contractFnType)
        , testAssertEq (take 1 (typeTokens contractFnType)) ["fnc"]
        , testAssertEq (parsedType (unwords (typeTokens boxedType))) (Ok boxedType)
        , testAssertEq (parsedType "closure fn 0 int") (Ok (TBoxedClosure False (TFn [] TInt)))
        , refused "closure int"
        , refused "closuremut closure fn 0 int"
        , refused "closure fnc 0 int 0 0"
        , refused "fnc 1 int int 2 \"x\" \"y\" 0 0"
        , refused "fnc 2 int int int 2 \"x\" \"x\" 0 0"
        , refused "fnc 1 int int 1 \"x\" 1 0 0"
        , refused "fnc 1 int int 1 \"x\" 1 1 z affirm 0"
        , refused "fnc 1 int"
        , refused "fnc 1 int int 1 \"x\" 0"
        ]
  where
    boxedType = TNamed "Box" [ArgType (TBoxedClosure True (TFn [TBoxedClosure False contractFnType] TInt))]
    refused text = case parsedType text of
        Error _ -> Nothing
        Ok ty -> Just ("accepted a malformed contract function type: " ++ show ty)

tersusContractTypes :: IO TestResult
tersusContractTypes = codecRun (unlines
    [ "import data::codec::codec { tokenize, typeAt, printType };"
    , "old = tokenize(\"fn 1 int int\"); ot = typeAt(old.value, 0); on = printType(ot.value);"
    , "tokens = tokenize(\"fnc 1 int int 1 \\\"x\\\" 1 4 w affirm q \\\"x\\\" w gt w 0 1 4 w affirm w return w gt w 0\");"
    , "if !tokens.ok || size(tokens.value) <= 0 { return false; }; ty = typeAt(tokens.value, 0); n = printType(ty.value);"
    , "badNames = tokenize(\"fnc 1 int int 2 \\\"x\\\" \\\"y\\\" 0 0\"); b1 = typeAt(badNames.value, 0);"
    , "dupNames = tokenize(\"fnc 2 int int int 2 \\\"x\\\" \\\"x\\\" 0 0\"); b2 = typeAt(dupNames.value, 0);"
    , "emptyClause = tokenize(\"fnc 1 int int 1 \\\"x\\\" 1 0 0\"); b3 = typeAt(emptyClause.value, 0);"
    , "badMarker = tokenize(\"fnc 1 int int 1 \\\"x\\\" 1 1 z affirm 0\"); b4 = typeAt(badMarker.value, 0);"
    , "truncated = tokenize(\"fnc 1 int\"); b5 = typeAt(truncated.value, 0);"
    , "return ot.ok && ty.ok && ty.pos = size(tokens.value) && !b1.ok && !b2.ok && !b3.ok && !b4.ok && !b5.ok;"
    ]) (\outcome -> firstFailure
        [ testAssertEq (fmap fromMirValue (outValue outcome)) (Just (VBool True))
        , testAssertEq (outStdout outcome) " fn 1 int int fnc 1 int int 1 \"x\" 1 4 w affirm q \"x\" w gt w 0 1 4 w affirm w return w gt w 0"
        , testAssertEq (outStderr outcome) ""
        ])

boxedKeyParity :: IO TestResult
boxedKeyParity = codecRun (unlines
    ([ "import data::codec::codec { tokenize, typeAt, renderTypeForName };" ] ++ concatMap probe spellings))
    (\outcome -> firstFailure
        [ testAssertEq (lines (outStdout outcome)) (expected ++ [expected !! 1])
        , testAssertEq (outStderr outcome) ""
        , testAssertEq (length (nub expected)) 7
        ])
  where
    thin = TFn [] TInt
    clause = FnClause [FnWord "list", FnWord "0007", FnWord "w", FnName "é"]
    contracted ins outs = TFnContract [] TInt (FnContract [] ins outs)
    owner = TBoxedClosure False
    enclosing ins outs = TFnContract [owner thin] TInt (FnContract [""] ins outs)
    forms = [ TNamed "Closure" [ArgType thin], owner thin, owner (contracted [] [])
            , owner (contracted [clause] []), owner (contracted [] [clause])
            , enclosing [clause] [], enclosing [] [clause]]
    expected = map (\ty -> instanceName "Holder" [ArgType ty]) forms
    wrapped = map (\ty -> unwords (typeTokens (TNamed "Holder" [ArgType ty]))) forms
    spellings = wrapped ++ ["named \"Holder\" 01 type closure fn 00 int"]
    probe text = ["ts = tokenize(" ++ show text ++ "); t = typeAt(ts.value, 0);"
                 ,"if !t.ok { return 1; }; n = renderTypeForName(t.value, 100).print(); writeByte(toByte(10));"]

firstFailure :: [TestResult] -> TestResult
firstFailure results = case [err | Just err <- results] of
    err : _ -> Just err
    [] -> Nothing

testDataCodec :: Test
testDataCodec = TestList "testDataCodec"
    [ TestCase "boxed closure keys agree and distinguish nominal, plain and contracted signatures" boxedKeyParity
    , TestList "canonical shared imports" [testCase entry (sharing entry) | entry <- entries]
    , TestCase "parser cache covers the complete package snapshot" $ do
        producer <- MirHousekeeping.emitterKey
        actual <- TersusParser.parserKey
        let hash files = fingerprint ([compilerSnapshotHash] ++ concatMap (\(path, source) -> [path, source]) files ++ [runtimeSource])
            original = hash parserPackageFiles
            changed target = [(path, source ++ if path == target then "\n" else "") | (path, source) <- parserPackageFiles]
            manifest = testAssertTrue (all (\(path, _) -> hash (changed path) /= original) parserPackageFiles)
        pure $ case (producer, actual, TersusParser.ownedParserProgram) of
            -- (the owned input is written with its checked facts, as MirHousekeeping.prepareProgram writes it)
            (Ok emitter, Ok key, Ok program) -> case writeOwnedProgram program of
                Error e -> Just e
                Ok input -> firstFailure [testAssertEq key (MirHousekeeping.ownedContentKey emitter input []), manifest]
            (Error e, _, _) -> Just e
            (_, Error e, _) -> Just e
            (_, _, Error e) -> Just e
    , TestCase "numeric, escaping and truncated-type refusals" readerBounds
    , TestCase "named type tokens and escaped bytes remain exact" writerMetadata
    , testCase "contract function types round trip and malformed ones are refused (Haskell)" haskellContractTypes
    , TestCase "contract function types round trip and malformed ones are refused (Tersus codec)" tersusContractTypes
    ]
