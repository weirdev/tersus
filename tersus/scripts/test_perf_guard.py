"""Exercise perf_guard.py lint rules without a compiler."""

import argparse
import io
import subprocess
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest.mock import patch

import perf_guard as guard

LIB = "tersus/lib/elaborate/patterns.tersus"
COMPILER = "tersus/compiler/pipeline.tersus"


def lint(rel_path, line):
    return guard.check_line_antipatterns(rel_path, 7, line)


class StdPathLiteralTest(unittest.TestCase):
    def test_flags_comparisons(self):
        for line in [
            '    if ty.name.eqStr("std$core$types$Slice") {',
            '        || v.same("std$core$storage$listLen")',
            '    return nm.startsWith("std$") || nm.endsWith("std$x");',
            '    if !tname.contains("std$core$storage$") { return false; };',
            '    if (*k).eqStr( "std$core$types$Option") { return clone(*k); };',
            '    if name = "std$core$ownership$Send" { return 1; };',
            '    return a && name != "std$core$ownership$Sync";',
            '    if "std$x" = name {',
            '    if "std$x" != name {',
            '    if "std$x".same(name) {',
            '    if "std$x".eqStr(name) {',
            '    a = 1; if name = "std$x" { return 1; };',
        ]:
            for path in (LIB, COMPILER):
                with self.subTest(line=line, path=path):
                    issues = lint(path, line)
                    self.assertEqual(len(issues), 1)
                    self.assertIn(f"{path}:7: mangled", issues[0])

    def test_ignores_bindings_constructors_and_comments(self):
        for line in [
            '    sliceName = String::fromStr("std$core$types$Slice");',
            '    prefix = "std$core$";',
            '    const OPTION: Str = "std$core$types$Option";',
            '    let prefix: Str<\'static> = "std$core$";',
            '    a = 1; prefix = "std$x";',
            '    st.x = "std$core$types$Slice";',
            '    (*st).names[i] = "std$core$types$List";',
            '    if ok { name = "std$core$types$Box"; };',
            '    if ceCalleeMatches(&callee, "std$core$storage$sliceGetByte") {',
            '    x = 1; // was name.eqStr("std$core$types$Slice")',
            '    msg = "hint: avoid .eqStr(\\"std$x\\")";',
            '    if name <= "std$z" { return 1; };',
        ]:
            with self.subTest(line=line):
                self.assertEqual(lint(LIB, line), [])


class DiagnosticSniffTest(unittest.TestCase):
    def test_flags_english_diagnostic_matching(self):
        for line in [
            '    stage = if e.startsWith("Parse error ") { "parse" } else { "check" };',
            '    return msg.startsWith("Type error: ");',
            '    return msg.startsWith("Lowering failed: Move error: ");',
            '    if msg.contains("internal:") { return 1; };',
            '    ok = msg.startsWith("Move error: ") || ok;',
        ]:
            for path in (LIB, COMPILER):
                with self.subTest(line=line, path=path):
                    issues = lint(path, line)
                    self.assertEqual(len(issues), 1)
                    self.assertIn(f"{path}:7: English diagnostic", issues[0])

    def test_ignores_building_diagnostics(self):
        for line in [
            '    return statusErr("Type error: ".concatString(&msg));',
            '    if let Option::Some { value: rest } = reason.stripPrefix("Type error: ") { return rest; };',
            '    if mtag.eqStr("seqExtend") { return 1; };',
        ]:
            with self.subTest(line=line):
                self.assertEqual(lint(COMPILER, line), [])


class ExemptionTest(unittest.TestCase):
    SNIFF = '    if ty.name.eqStr("std$core$types$Slice") && msg.contains("internal:") {'

    def test_both_rules_fire_on_one_line(self):
        self.assertEqual(len(lint(LIB, self.SNIFF)), 2)

    def test_allow_marker(self):
        self.assertEqual(lint(LIB, self.SNIFF + " // perf-lint: allow"), [])
        self.assertEqual(lint(LIB, self.SNIFF + " // restores a moved field; perf-lint: allow"), [])

    def test_allow_marker_must_be_a_comment(self):
        self.assertEqual(len(lint(LIB, self.SNIFF + ' msg = "perf-lint: allow";')), 2)
        self.assertEqual(len(lint(LIB, self.SNIFF + " // perf-lint: allowed?")), 2)

    def test_test_sources(self):
        for path in [
            "tersus/compiler/nativetests.tersus",
            "tersus/compiler/testbatch.tersus",
            "tersus/compiler/testselection.tersus",
            "tersus/compiler/corpus.tersus",
            "tersus/compiler/fixtures/fixtures.tersus",
            "tersus/compiler/testrunner/testrunner.tersus",
            "tersus/lib/std/testing/comparison.tersus",
            "tersus/lib/mir/tests/fixture.tersus",
        ]:
            with self.subTest(path=path):
                self.assertEqual(lint(path, self.SNIFF), [])

    def test_not_test_sources(self):
        for path in [
            "tersus/lib/parser/syntax/tests.tersus",
            "tersus/lib/mir/emit/emit_test.tersus",
            "tersus/compiler/testing.tersus",
            "tersus/compiler/corpus/corpus.tersus",
        ]:
            with self.subTest(path=path):
                self.assertEqual(len(lint(path, self.SNIFF)), 2)

    def test_out_of_scope_paths(self):
        for path in ["tersus/tests/integration/x.tersus", "tersus/examples/x.tersus"]:
            with self.subTest(path=path):
                self.assertEqual(lint(path, self.SNIFF), [])


class DiffScopedLintTest(unittest.TestCase):
    def git(self, *args):
        subprocess.run(
            ["git", "-C", str(self.root), "-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false", *args],
            check=True,
            capture_output=True,
        )

    def test_flags_only_added_lines(self):
        with tempfile.TemporaryDirectory() as tmp:
            self.root = Path(tmp)
            src = self.root / "tersus" / "lib" / "mir" / "encode.tersus"
            src.parent.mkdir(parents=True)
            old = '    if nm.startsWith("std$core$") { return 1; };\n'
            src.write_text("fn f() {\n" + old + "};\n")
            self.git("init", "-q")
            self.git("add", ".")
            self.git("commit", "-q", "-m", "base")
            src.write_text("fn f() {\n" + old + '    if msg.startsWith("Type error: ") { return 2; };\n    if k = LangItem::ListLiteral { return 3; };\n};\n')
            self.git("commit", "-q", "-am", "head")

            out, err = io.StringIO(), io.StringIO()
            with patch.object(guard, "TERSUS_DIR", self.root / "tersus"), redirect_stdout(out), redirect_stderr(err):
                rc = guard.cmd_lint(argparse.Namespace(all=False, base="HEAD~1", strict_base=True))
            self.assertEqual(rc, 1)
            self.assertIn("PERF LINT: 1 anti-pattern(s) found:", err.getvalue())
            self.assertIn("tersus/lib/mir/encode.tersus:3: English diagnostic", err.getvalue())


if __name__ == "__main__":
    unittest.main()
