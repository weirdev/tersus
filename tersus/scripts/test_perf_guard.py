"""Exercise perf_guard.py lint rules without a compiler."""

import argparse
import io
import os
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


class ModelTagDispatchListTest(unittest.TestCase):
    def test_tags_stay_in_sync_with_canonical_defs_table(self):
        import re as _re
        defs = (Path(__file__).resolve().parents[1] / "lib/data/defs/defs.tersus").read_text(encoding="utf-8")
        body = defs[defs.index("fn modelKindFromWord"):]
        body = body[:body.index("\n};")]
        m = _re.search(r'table\s*=\s*"([^"]+)"', body)
        if m:
            canonical = {t for t in m.group(1).split(";") if t}
        else:
            canonical = set(_re.findall(r'eqStr\("(\w+)"\)', body))
        self.assertEqual(guard.MODEL_KIND_TAGS, canonical)

    def test_flags_duplicate_model_tag_lists(self):
        for line in [
            '    if tag.eqStr("seqPush") || tag.eqStr("seqPop") {',
            '    return w.same("boxNew") || w.same("boxUnbox") || w.same("boxDeref");',
            '    return w.sameString("seqGet") || w.sameString("seqFirst");',
            '    if Str::same(tag, "seqPush") || Str::same(tag, "seqPop") { return 1; };',
            '    if "seqPush".eqStr(w) || "seqPop".eqStr(w) { return 1; };',
            '    if "sequence" = tag || "slice" = tag { return 1; };',
            '    if tag != "seqPush" && tag != "seqPop" { return 1; };',
            '    match tag { "sliceGet" | "sliceGetRef" => true, _ => false };',
            '    match tag { "seqPush" => 1, "seqPop" => 2, _ => 0 };',
            '    tags = ["seqLen", "seqGet", "seqFirst"];',
            '    if name = "sequence" || name = "slice" { return 1; };',
        ]:
            for path in (LIB, COMPILER):
                with self.subTest(line=line, path=path):
                    issues = lint(path, line)
                    self.assertEqual(len(issues), 1)
                    self.assertIn("duplicate `ModelKind` string dispatch list", issues[0])

    def test_allows_canonical_table_assignments_single_tag_and_exemptions(self):
        self.assertEqual(
            lint("tersus/lib/data/defs/defs.tersus", '    if w.eqStr("seqPush") || w.eqStr("seqPop") { return 1; };'),
            [],
        )
        self.assertEqual(
            lint("tersus/compiler/testbatch.tersus", '    if w.eqStr("seqPush") || w.eqStr("seqPop") { return 1; };'),
            [],
        )
        for line in [
            '    if mtag.eqStr("seqExtend") { return 1; };',
            '    a = "sequence"; b = "slice";',
            '    st.x = "seqGet"; st.y = "seqGetRef";',
            '    if m { n = "seqGetRef"; } else { n = "seqGet"; };',
            '    if n = "seqPush" { op = "seqPushMut"; };',
            '    AstPrim::Get => { if n = 2 && isList0 { return callRefAndDeref(ls, "seqGetRef", "seqGet", ops, result); }; },',
            '    if tag.eqStr("seqPush") || tag.eqStr("seqPop") { // perf-lint: allow',
        ]:
            with self.subTest(line=line):
                self.assertEqual(lint(LIB, line), [])

    def test_no_backtracking_on_unclosed_bracket_list(self):
        import time
        adversarial = '    k = [' + '"seqPush",' * 400
        t0 = time.monotonic()
        self.assertEqual(lint(LIB, adversarial), [])
        self.assertLess(time.monotonic() - t0, 0.25)


class SilentDepthFuelCutoffTest(unittest.TestCase):
    def test_flags_silent_cutoffs(self):
        for line in [
            '    if depth <= 0 { return false; };',
            '    if fuel = 0 { return clone(ty); };',
            '    if fuel = 0 { return ty.clone(); };',
            '    if rem_depth < 0 { return []; };',
            '    if depth >= 32 { return Option::None; };',
            '    if maxDepth > 64 { return String::new(); };',
            '    if fuel <= 0 { return x; };',
            '    if st.depth > 16 { return true; };',
            '    if ty < 0 || depth > 16 { return true; };',
            '    if (depth <= 0) { return false; };',
            '    if (*st).depth >= 32 { return Option::None; };',
            '    if depth > 64 || id < 0 { return 0 - 1; };',
            '    if depth <= 0 { return Res { ok: true, val: [] }; };',
        ]:
            for path in (LIB, COMPILER):
                with self.subTest(line=line, path=path):
                    issues = lint(path, line)
                    self.assertEqual(len(issues), 1)
                    self.assertIn("silent `depth`/`fuel` cutoff", issues[0])

    def test_allows_fail_closed_non_cutoff_and_exemptions(self):
        self.assertEqual(
            lint("tersus/compiler/testbatch.tersus", '    if depth <= 0 { return false; };'),
            [],
        )
        for line in [
            '    if depth <= 0 { return Result::Err { error: String::fromStr("depth limit") }; };',
            '    if fuel <= 0 { return statusErr(String::fromStr("fuel exhausted")); };',
            '    if depth > 64 { return badTypeResult("too deep"); };',
            '    if depth >= 32 { return Res { ok: false, val: [] }; };',
            '    if depth <= 0 { return "too deep"; };',
            '    if depth <= 0 { return err; };',
            '    if depth <= 0 { return st.err; };',
            '    if depth = 0 { return i; };',
            '    if depth >= 1 { return true; };',
            '    if fuel > 1 { return x; };',
            '    if fuel >= 1 { return true; };',
            '    if depth > 0 { depth = depth - 1; };',
            '    if depth <= 0 { break; };',
            '    if depth <= 0 { return false; }; // perf-lint: allow',
        ]:
            with self.subTest(line=line):
                self.assertEqual(lint(LIB, line), [])


class UnitMarkersInvariantTest(unittest.TestCase):
    def test_valid_and_broken_unit_markers(self):
        with tempfile.TemporaryDirectory() as tmp:
            ok = Path(tmp) / "ok.ll"
            ok.write_text(
                "; @tersus-unit-begin compiler\n; c\n; @tersus-unit-end compiler\n"
                "; @tersus-unit-begin frontend\n; f\n; @tersus-unit-end frontend\n"
                "; @tersus-unit-begin emitter\n; e\n; @tersus-unit-end emitter\n",
                encoding="utf-8",
            )
            self.assertEqual(guard.missing_unit_markers(ok), [])

            for label, body in [
                ("missing", "; @tersus-unit-begin compiler\n; @tersus-unit-end compiler\n"),
                ("swapped", "; @tersus-unit-end compiler\n; @tersus-unit-begin compiler\n"
                            "; @tersus-unit-begin frontend\n; @tersus-unit-end frontend\n"
                            "; @tersus-unit-begin emitter\n; @tersus-unit-end emitter\n"),
                ("duplicate", "; @tersus-unit-begin compiler\n; @tersus-unit-end compiler\n"
                              "; @tersus-unit-begin compiler\n; @tersus-unit-end compiler\n"
                              "; @tersus-unit-begin frontend\n; @tersus-unit-end frontend\n"
                              "; @tersus-unit-begin emitter\n; @tersus-unit-end emitter\n"),
                ("overlapping", "; @tersus-unit-begin compiler\n; @tersus-unit-begin frontend\n"
                                "; @tersus-unit-end compiler\n; @tersus-unit-end frontend\n"
                                "; @tersus-unit-begin emitter\n; @tersus-unit-end emitter\n"),
                ("crlf", "; @tersus-unit-begin compiler\r\n; @tersus-unit-end compiler\r\n"
                         "; @tersus-unit-begin frontend\r\n; @tersus-unit-end frontend\r\n"
                         "; @tersus-unit-begin emitter\r\n; @tersus-unit-end emitter\r\n"),
            ]:
                with self.subTest(label=label):
                    p = Path(tmp) / f"{label}.ll"
                    p.write_bytes(body.encode("utf-8"))
                    self.assertTrue(guard.missing_unit_markers(p))

            # End-to-end cmd_check_ir must fail AND mark the tersus row FAIL when markers are missing.
            u_ll = Path(tmp) / "unit.ll"
            u_ll.write_text("; empty unit\n", encoding="utf-8")
            bad_t = Path(tmp) / "bad-tersus.ll"
            bad_t.write_text("; no markers\n", encoding="utf-8")
            out, err = io.StringIO(), io.StringIO()
            budgets_path = Path(__file__).resolve().parents[1] / "bootstrap" / "perf_budgets.json"
            clean_env = {k: v for k, v in os.environ.items() if k != "GITHUB_STEP_SUMMARY"}
            with patch.dict(os.environ, clean_env, clear=True), redirect_stdout(out), redirect_stderr(err):
                rc = guard.cmd_check_ir(argparse.Namespace(
                    budgets=str(budgets_path),
                    compiler_ll=str(u_ll),
                    frontend_ll=str(u_ll),
                    emitter_ll=str(u_ll),
                    tersus_ll=str(bad_t),
                ))
            self.assertEqual(rc, 1)
            self.assertIn("| `tersus` |", out.getvalue())
            self.assertIn("| FAIL |", out.getvalue())
            self.assertIn("unit-marker invariant failed", err.getvalue())


if __name__ == "__main__":
    unittest.main()
