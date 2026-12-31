#!/usr/bin/env python3
"""Black-box tests for the opt-in proof CLI using a built Tersus compiler."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


BIN = str(Path(sys.argv.pop(1)).resolve())
ROOT = Path(__file__).resolve().parents[2]


class ProofHelperTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="tersus-proof-")
        self.addCleanup(self.tmp.cleanup)
        self.directory = Path(self.tmp.name)
        self.source = self.directory / "proofs.tersus"

    def run_cli(self, *args):
        return subprocess.run(
            [BIN, "--repo-root", str(ROOT), "--std-root", str(ROOT / "lib/std"),
             *map(str, args)],
            text=True, capture_output=True, check=False, timeout=300,
        )

    def explain(self, *args):
        out = self.run_cli("proof", "explain", self.source, *args, "--json")
        self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
        result = json.loads(out.stdout)
        self.assertEqual(result["version"], 1)
        return result

    def test_location_on_accepted_program(self):
        text = "x = 5;\n" "affirm x = 5;\n" "return x;\n"
        self.source.write_text(text)
        checked = self.run_cli("check", self.source)
        self.assertEqual(checked.returncode, 0, checked.stderr)
        explained = self.explain("--at", "2:1")
        self.assertEqual(explained["status"], "mapped")
        self.assertTrue(explained["sites"])
        self.assertTrue(all(site["line"] == 2 for site in explained["sites"]))
        self.assertTrue(all(site["column"] == 1 for site in explained["sites"]))
        self.assertEqual(self.source.read_text(), text)

    def test_first_refusal_stays_a_refusal(self):
        text = "x = 5;\n" "affirm x = 6;\n" "return x;\n"
        self.source.write_text(text)
        explained = self.explain()
        self.assertEqual(explained["status"], "unproved")
        self.assertEqual(len(explained["sites"]), 1)
        self.assertEqual(explained["sites"][0]["line"], 2)
        checked = self.run_cli("check", self.source)
        self.assertEqual(checked.returncode, 1, checked.stdout + checked.stderr)
        self.assertIn("Could not prove", checked.stderr)
        self.assertEqual(self.source.read_text(), text)

    def test_increment_reports_the_missing_bound_not_the_callers_literal(self):
        source = "fn inc(n: Int) -> Int { return n+1; }; return inc(41);\n"
        self.source.write_text(source)
        goal = "checked Int: n + 1 <= 9223372036854775807 (upper bound)"
        checked = self.run_cli("check", self.source)
        self.assertEqual(checked.returncode, 1, checked.stderr)
        self.assertIn("(in inc, block 0, step 2)", checked.stderr)
        self.assertIn(goal, checked.stderr)
        self.assertIn("function declared at line 1:1", checked.stderr)
        text = self.run_cli("proof", "explain", self.source)
        self.assertEqual(text.returncode, 0, text.stderr)
        self.assertIn("inc:1:25:", text.stdout)
        self.assertIn(goal, text.stdout)
        self.assertIn("unproved at the normal budget", text.stdout)
        self.assertIn("9223372036854775806", text.stdout)
        self.assertNotIn("41", text.stdout)
        self.assertNotIn("affirm", text.stdout)
        doc = self.explain()
        self.assertEqual(doc["status"], "unproved")
        site, = doc["sites"]
        self.assertEqual((site["frame"], site["line"], site["column"]), ("inc", 1, 25))
        self.assertIn(goal, site["note"])
        self.assertFalse(site["note"].startswith("check: "))  # Not a replayable affirm.
        visit = site["diagnostic"]["visit"]
        self.assertEqual(visit["default"], "unproved")
        hint = visit["explanation"]
        self.assertEqual(hint["kind"], "integer_offset_bound")
        self.assertEqual(hint["known_bound"], 2**63 - 1)
        self.assertEqual(hint["required_bound"], 2**63 - 2)
        self.assertIn(hint["message"], text.stdout)
        self.assertEqual(self.source.read_text(), source)

    def test_arithmetic_sites_distinguish_bounds_and_divisors(self):
        for kind, expr, expected in (
            ("I8", "n - 1", "n - 1 >= -128 (lower bound)"),
            ("I8", "20i8 * 10i8", "20 * 10 <= 127 (upper bound)"),
            ("Int", "n / d", "n / d requires a nonzero divisor (d != 0)"),
            ("Int", "n % d", "n % d requires a nonzero divisor (d != 0)"),
            ("I8", "-128i8 / -1i8", "-128 / -1 <= 127 (upper bound)"),
            ("U128", "n + 1", f"n + 1 <= {2**128 - 1} (upper bound)"),
        ):
            with self.subTest(expr=expr):
                self.source.write_text(
                    f"fn f(n: {kind}, d: {kind}) -> {kind} {{\n    return {expr};\n}}; return 0;\n"
                )
                doc = self.explain()
                self.assertEqual(doc["status"], "unproved")
                site, = doc["sites"]
                self.assertEqual((site["line"], site["column"]), (2, 5))
                self.assertIn(f"checked {kind}: {expected}", site["note"])
                hint = site["diagnostic"]["visit"]["explanation"]
                if expr == "20i8 * 10i8":
                    self.assertEqual((hint["left_int"], hint["right_int"]), (200, 127))
                elif expr == "n - 1":
                    self.assertFalse(hint["upper"])
                    self.assertEqual((hint["known_bound"], hint["required_bound"]), (-128, -127))
                elif expr in ("n / d", "n % d"):
                    self.assertIsNone(hint)  # Not proving d != 0 does not establish d = 0.

    def test_proved_arithmetic_sites_do_not_claim_failure(self):
        self.source.write_text(
            "fn inc(n: Int) -> Int [{ affirm n < 9223372036854775807; }] {\n"
            "    return n + 1;\n}; return inc(41);\n"
        )
        checked = self.run_cli("check", self.source)
        self.assertEqual(checked.returncode, 0, checked.stderr)
        sites = self.explain("--at", "2:5")["sites"]
        checks = [s for s in sites if "checked Int" in s["note"]]
        self.assertEqual(len(checks), 2)
        for site in checks:
            visit = site["diagnostic"]["visit"]
            self.assertEqual(visit["default"], "proved")
            self.assertIsNone(visit["explanation"])
            self.assertNotIn("unproved", site["note"])

    def test_deep_proof_does_not_admit_a_build(self):
        n = 230
        names = ["x", "y", *[f"a{i}" for i in range(n)], *[f"b{i}" for i in range(n)]]
        params = ", ".join(f"{name}: Int" for name in names)
        facts = ["x === y", *[f"x === a{i}" for i in range(n)], *[f"y === b{i}" for i in range(n)]]
        body = "".join(f"  affirm {fact};\n" for fact in facts)
        text = f"fn hubs({params}) -> Int [{{\n{body}}}] [{{ }}] {{\n  affirm x === y;\n  return 0;\n}};\nreturn 0;\n"
        self.source.write_text(text)
        flags = ("--no-prelude",)
        checked = self.run_cli(*flags, "check", self.source)
        self.assertEqual(checked.returncode, 1, checked.stdout + checked.stderr)
        self.assertIn("slice capped", checked.stderr)
        deep = self.run_cli(*flags, "proof", "explain", self.source, "--budget", "deep", "--json")
        self.assertEqual(deep.returncode, 0, deep.stderr)
        result = json.loads(deep.stdout)
        self.assertEqual(result["status"], "unproved")
        visit = result["sites"][0]["diagnostic"]["visit"]
        self.assertEqual((visit["default"], visit["deep"]), ("unproved", "proved"))
        checked_again = self.run_cli(*flags, "check", self.source)
        self.assertEqual(checked_again.returncode, 1, checked_again.stdout + checked_again.stderr)
        target = self.directory / "hubs"
        built = self.run_cli(*flags, "build", self.source, "-o", target)
        self.assertEqual(built.returncode, 1, built.stdout + built.stderr)
        self.assertFalse(target.exists())
        self.assertEqual(self.source.read_text(), text)

    def test_suggest_replays_a_long_order_chain(self):
        import hashlib

        n = 20
        params = ", ".join(f"a{i}: Int" for i in range(n + 1))
        constraints = "".join(f"  affirm a{i} < a{i+1};\n" for i in range(n))
        text = f"fn chain({params}) -> Int [{{\n{constraints}}}] [{{ }}] {{\n  affirm a0 < a{n};\n  return 0;\n}};\nreturn 0;\n"
        self.source.write_text(text)
        flags = ("--no-prelude",)
        before = self.run_cli(*flags, "check", self.source)
        self.assertEqual(before.returncode, 1, before.stdout + before.stderr)
        self.assertIn(f"a0 < a{n}", before.stderr)
        suggest = self.run_cli(*flags, "proof", "suggest", self.source, "--budget", "deep", "--json")
        self.assertEqual(suggest.returncode, 0, suggest.stderr)
        result = json.loads(suggest.stdout)
        self.assertEqual(result["status"], "verified", result)
        patch = result["patch"]
        source_bytes = self.source.read_bytes()
        self.assertEqual(patch["expected_sha256"], hashlib.sha256(source_bytes).hexdigest())
        self.assertEqual(source_bytes, text.encode())
        self.assertIn(patch["insert"].count("affirm "), (1, 2))
        self.assertTrue("a10" in patch["insert"], patch)
        pos = patch["byte_offset"]
        self.source.write_bytes(source_bytes[:pos] + patch["insert"].encode() + source_bytes[pos:])
        after = self.run_cli(*flags, "check", self.source)
        self.assertEqual(after.returncode, 0, after.stdout + after.stderr)

    def test_goal_probe_checks_only_a_single_affirm(self):
        text = "x = 5;\n" "return x;\n"
        self.source.write_text(text)
        good = self.run_cli("proof", "probe", self.source, "--at", "2:1", "--goal", "x === 5", "--json")
        self.assertEqual(good.returncode, 0, good.stderr)
        self.assertEqual(json.loads(good.stdout)["status"], "verified")
        false = self.run_cli("proof", "probe", self.source, "--at", "2:1", "--goal", "x === 6", "--json")
        self.assertEqual(false.returncode, 0, false.stderr)
        self.assertEqual(json.loads(false.stdout)["status"], "unproved")
        injected = self.run_cli("proof", "probe", self.source, "--at", "2:1", "--goal", "x === 5; assume 0 === 1", "--json")
        self.assertNotEqual(injected.returncode, 0)
        scoped = self.run_cli("proof", "probe", self.source, "--at", "2:1", "--goal", "x >= 0 => x === 5", "--json")
        self.assertEqual(scoped.returncode, 2)
        self.assertEqual(self.source.read_text(), text)

    def test_explain_connects_a_failed_preservation_claim_to_the_write(self):
        example = (ROOT / "examples/frame_facts.tersus").read_text()
        self.source.write_text(example.replace("items.set(2, 99)", "items.set(0, 99)", 1))
        result = self.explain("--budget", "deep")
        site = result["sites"][0]
        assertion = "affirm get(items, 0) = get(beforeSet, 0);"
        assertion_line = example.count("\n", 0, example.index(assertion)) + 1
        self.assertEqual(site["line"], assertion_line)
        hint = site["diagnostic"]["visit"]["explanation"]
        self.assertEqual(hint["kind"], "set_overwrites_read")
        self.assertEqual(hint["index"], 0)
        self.assertEqual((hint["left_int"], hint["right_int"]), (99, 10))
        text = self.run_cli("proof", "explain", self.source)
        self.assertEqual(text.returncode, 0, text.stderr)
        self.assertIn("set writes index 0", text.stdout)
        self.assertIn("99 and 10", text.stdout)
        self.assertNotIn('"stored_facts"', text.stdout)

    def test_abbreviated_output_does_not_attribute_unrelated_equalities_to_set(self):
        text = (ROOT / "examples/frame_facts.tersus").read_text()
        text = text.replace("items.set(2, 99)", "items.set(0, 99)", 1).replace(
            "affirm get(items, 0) = get(beforeSet, 0);", "affirm 99 = 10;", 1)
        self.source.write_text(text)
        hint = self.explain()["sites"][0]["diagnostic"]["visit"]["explanation"]
        self.assertEqual(hint["kind"], "known_integers_differ")
        self.assertEqual((hint["left_int"], hint["right_int"]), (99, 10))

    def test_explain_spells_out_the_missing_non_overwrite_guard(self):
        self.source.write_text(
            "fn firstAfterSet(xs: &List<Int>, idx: Int) -> Int [{\n"
            "    affirm size(xs) > 3; affirm idx >= 0; affirm idx < 3;\n"
            "}] [{ }] {\n"
            "    updated = clone(xs);\n"
            "    updated.set(idx, 99);\n"
            "    affirm get(updated, 0) = get(xs, 0);\n"
            "    return get(updated, 0);\n"
            "};\nreturn 0;\n"
        )
        site = self.explain("--function", "firstAfterSet")["sites"][0]
        hint = site["diagnostic"]["visit"]["explanation"]
        self.assertEqual(hint["kind"], "set_may_overwrite_read")
        self.assertEqual(hint["index"], 0)
        self.assertIn("prove that the write and read indices differ", hint["message"])

    def test_probe_reports_a_single_observed_visit_if_full_check_refuses(self):
        self.source.write_text("x = 5;\naffirm x === 6;\nreturn x;\n")
        probe = self.run_cli("proof", "probe", self.source, "--at", "2:1", "--goal", "x === 5", "--json")
        self.assertEqual(probe.returncode, 0, probe.stderr)
        doc = json.loads(probe.stdout)
        self.assertEqual(doc["status"], "observed_visit_proved_file_refused")
        self.assertIn("an observed path", doc["message"])
        self.assertIn("x === 6", doc["message"])

    def test_probe_does_not_certify_a_goal_proved_on_only_one_path(self):
        self.source.write_text("fn pick(flag: Bool) -> Int {\n    x = 6;\n    if flag { x = 5; };\n    return x;\n};\nreturn pick(false);\n")
        probe = self.run_cli("proof", "probe", self.source, "--at", "4:5", "--goal", "x === 5", "--json")
        self.assertEqual(probe.returncode, 0, probe.stderr)
        doc = json.loads(probe.stdout)
        self.assertEqual(doc["status"], "observed_visit_proved_file_refused")
        self.assertIn("an observed path", doc["message"])
        self.assertIn("Could not prove: x === 5", doc["message"])

        text = self.source.read_text().replace("    return x;", "    affirm x === 5;\n    return x;", 1)
        self.source.write_text(text)
        explain = self.run_cli("proof", "explain", self.source, "--at", "4:5", "--function", "pick")
        self.assertEqual(explain.returncode, 0, explain.stderr)
        self.assertIn("proved on the first observed visit", explain.stdout)
        self.assertIn("Ordinary validation refused this frame", explain.stdout)

    def test_continuation_positions_are_not_statement_boundaries(self):
        self.source.write_text("fn pick(flag: Bool) -> Int {\n    x = if flag { 1 } else { 2 };\n    return x;\n};\nreturn pick(false);\n")
        doc = self.explain("--function", "pick", "--at", "2")
        columns = [site["column"] for site in doc["sites"] if site["note"] == "boundary"]
        self.assertIn(19, columns)
        self.assertEqual(columns.count(30), 1, columns)

    def test_invalid_location_is_usage_error(self):
        self.source.write_text("return 0;\n")
        bad = self.run_cli("proof", "explain", self.source, "--at", "0:1")
        self.assertEqual(bad.returncode, 2)
        self.assertIn("line", bad.stderr)


if __name__ == "__main__":
    unittest.main()
