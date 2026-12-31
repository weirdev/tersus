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

    def test_crowding_attribution_reports_slice_hub_and_origin(self):
        n = 230
        names = ["x", "y", *[f"a{i}" for i in range(n)], *[f"b{i}" for i in range(n)]]
        params = ", ".join(f"{name}: Int" for name in names)
        facts = ["x === y", *[f"x === a{i}" for i in range(n)], *[f"y === b{i}" for i in range(n)]]
        body = "".join(f"  affirm {fact};\n" for fact in facts)
        text = f"fn hubs({params}) -> Int [{{\n{body}}}] [{{ }}] {{\n  affirm x === y;\n  return 0;\n}};\nreturn 0;\n"
        self.source.write_text(text)
        out = self.run_cli("--no-prelude", "proof", "explain", self.source, "--json")
        self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
        doc = json.loads(out.stdout)
        visit = doc["sites"][0]["diagnostic"]["visit"]
        crowding = visit["crowding"]
        self.assertIsNotNone(crowding)
        self.assertIn("slice", crowding["caps_hit"])
        self.assertTrue(crowding["slice"]["capped"])
        self.assertEqual(crowding["slice"]["limit"], 1024)
        self.assertTrue(crowding["slice"]["top_hubs"])
        self.assertTrue(any(h["skipped_by_cap"] and h["weight"] >= 1024 for h in crowding["slice"]["top_hubs"]))
        # B4: Template-free slice-capped failure must not scan past empty template/saturation
        # by_origin arrays into slice.by_origin in plain-text output.
        plain = self.run_cli("--no-prelude", "proof", "explain", self.source)
        self.assertEqual(plain.returncode, 0, plain.stdout + plain.stderr)
        self.assertIn('Crowding caps hit: "slice"', plain.stdout)
        self.assertNotIn("Top template origin:", plain.stdout)
        self.assertNotIn("Top saturation origin:", plain.stdout)

    def test_crowding_attribution_pinpoints_noisy_template_callee(self):
        # Use a guard that stays blocked across every saturation round so the final round
        # genuinely hits the 240-instance cap under PM59 semantics (matching normal.hints).
        ensures = "".join(
            f"       affirm forall k in 0..size(xs): get(xs, k) = 999 => noiseProp(get(xs, k), {i}) >= 0;\n"
            for i in range(1, 35)
        )
        reads = "".join(f"    affirm get(xs, {i}) >= 0;\n" for i in range(9))
        text = (
            "ghost fn noiseProp(x: Int, salt: Int) -> Int [{ }] [{ affirm return >= 0; }] {\n"
            "    if x + salt >= 0 { return x + salt; };\n"
            "    return 0;\n"
            "};\n"
            "ghost fn noisyHelper(xs: &List<Int>) -> ()\n"
            "    [{ affirm size(xs) >= 12; }]\n"
            f"    [{{\n{ensures}    }}]\n"
            "{ return (); };\n"
            "fn caller(xs: &List<Int>, idx: Int) -> Int\n"
            "    [{ affirm size(xs) >= 12; affirm idx >= 0; affirm idx < size(xs);\n"
            "       affirm forall k in 0..size(xs): get(xs, k) >= 0; }]\n"
            "    [{ }]\n"
            "{\n"
            f"{reads}"
            "    noisyHelper(xs);\n"
            "    affirm get(xs, idx) < 0;\n"
            "    return 0;\n"
            "};\nreturn 0;\n"
        )
        self.source.write_text(text)
        doc = self.explain("--function", "caller")
        self.assertEqual(doc["status"], "unproved")
        diag = doc["sites"][0]["diagnostic"]
        self.assertTrue(diag["normal"]["hints"] & 2, diag["normal"])
        crowding = diag["visit"]["crowding"]
        self.assertIsNotNone(crowding)
        self.assertIn("sat", crowding["caps_hit"])
        self.assertTrue(crowding["saturation"]["instances_capped"])
        self.assertEqual(crowding["saturation"]["instance_limit"], 240)
        top_tpl = crowding["templates"]["by_origin"][0]
        self.assertEqual(top_tpl["origin"], "calling noisyHelper")
        self.assertEqual(top_tpl["symbol_name"], "noiseProp")
        self.assertEqual(top_tpl["stored"], 34)
        self.assertGreater(top_tpl["line"], 0)
        top_sat = crowding["saturation"]["by_origin"][0]
        self.assertEqual(top_sat["origin"], "calling noisyHelper")
        self.assertEqual(top_sat["symbol_name"], "noiseProp")
        self.assertGreaterEqual(top_sat["instances"], 200)
        self.assertTrue(any(o.get("origin") == "calling noisyHelper" and o["admitted_cost"] > 0 for o in crowding["slice"]["by_origin"]))
        plain = self.run_cli("proof", "explain", self.source, "--function", "caller")
        self.assertEqual(plain.returncode, 0, plain.stderr)
        self.assertIn("Crowding caps hit:", plain.stdout)
        self.assertIn("calling noisyHelper", plain.stdout)

    def test_crowding_b1_small_rung_proved_has_null_crowding(self):
        # Term x has > 64 weight (25 equalities = 125) while y has weight 5, so
        # `affirm x === y;` proves at rung 64 with slice_capped=True (relative to 64).
        n = 25
        names = ["x", "y", *[f"a{i}" for i in range(n)]]
        params = ", ".join(f"{name}: Int" for name in names)
        facts = ["x === y", *[f"x === a{i}" for i in range(n)]]
        body = "".join(f"  affirm {fact};\n" for fact in facts)
        check_line = len(facts) + 3
        text = f"fn smallRung({params}) -> Int [{{\n{body}}}] [{{ }}] {{\n  affirm x === y;\n  return 0;\n}};\nreturn 0;\n"
        self.source.write_text(text)
        out = self.run_cli("--no-prelude", "proof", "explain", self.source, "--function", "smallRung", "--at", str(check_line), "--json")
        self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
        doc = json.loads(out.stdout)
        check_sites = [s for s in doc["sites"] if s["diagnostic"]["visit"] and s["diagnostic"]["visit"]["goal"] is not None]
        self.assertTrue(check_sites)
        visit = check_sites[0]["diagnostic"]["visit"]
        self.assertEqual(visit["default"], "proved")
        self.assertEqual(visit["trace"]["proved_rung"], 64)
        self.assertTrue(visit["trace"]["slice_capped"])
        self.assertIsNone(visit["crowding"])

    def test_crowding_b2_merges_over_64_steps_without_dropping_orders(self):
        # 70 separate single-step order facts in entry preconditions create > 64
        # distinct per-step SliceOriginGroups (total weight ~700 <= 1024) that must
        # all merge into slice.by_origin without truncating at 64 groups.
        n = 70
        names = ["x", "y", *[f"a{i}" for i in range(n)]]
        params = ", ".join(f"{name}: Int" for name in names)
        reqs = "".join(f"    affirm x <= a{i};\n" for i in range(n))
        text = (
            f"fn manyOrders({params}) -> Int\n"
            f"    [{{\n{reqs}    }}]\n"
            "    [{ }]\n"
            "{\n"
            "    affirm x === y;\n"
            "    return 0;\n"
            "};\nreturn 0;\n"
        )
        self.source.write_text(text)
        out = self.run_cli("--no-prelude", "proof", "explain", self.source, "--function", "manyOrders", "--json")
        self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
        doc = json.loads(out.stdout)
        sl = doc["sites"][0]["diagnostic"]["visit"]["crowding"]["slice"]
        bk = sl["by_kind"]
        bk_total = bk["equalities"] + bk["applications"] + bk["orders"] + bk["different"] + bk["variants"] + bk["differences"]
        self.assertGreaterEqual(bk["orders"], n)
        self.assertLessEqual(len(sl["by_origin"]), 12)
        self.assertEqual(sum(o["facts"] for o in sl["by_origin"]), bk_total)
        self.assertEqual(sum(o["orders"] for o in sl["by_origin"]), bk["orders"])

    def test_crowding_b5_hop0_expanded_hub_not_skipped(self):
        # x (hop-0 seed) has weight ~305 <= 1024 so it expands at hop 0; mid (hop-1
        # frontier) has weight ~1055 > 1024 so it is skipped by cap.
        nx, nm = 60, 210
        names = ["x", "y", "mid", *[f"a{i}" for i in range(nx)], *[f"m{i}" for i in range(nm)]]
        params = ", ".join(f"{name}: Int" for name in names)
        facts = ["x === mid", *[f"x === a{i}" for i in range(nx)], *[f"mid === m{i}" for i in range(nm)]]
        body = "".join(f"  affirm {fact};\n" for fact in facts)
        text = f"fn hopHubs({params}) -> Int [{{\n{body}}}] [{{ }}] {{\n  affirm x === y;\n  return 0;\n}};\nreturn 0;\n"
        self.source.write_text(text)
        out = self.run_cli("--no-prelude", "proof", "explain", self.source, "--json")
        self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
        doc = json.loads(out.stdout)
        cr = doc["sites"][0]["diagnostic"]["visit"]["crowding"]
        self.assertIn("slice", cr["caps_hit"])
        hubs = cr["slice"]["top_hubs"]
        self.assertTrue(any(h["skipped_by_cap"] and h["weight"] >= 1000 for h in hubs), hubs)
        self.assertTrue(any((not h["skipped_by_cap"]) and 250 <= h["weight"] <= 400 for h in hubs), hubs)

    def test_crowding_attribution_reports_row_split_targets(self):
        text = (
            "fn rowProbe(xs: &List<Int>, i: Int, j: Int, k: Int) -> Int\n"
            "    [{ affirm size(xs) > 4; affirm i >= 0; affirm i < size(xs);\n"
            "       affirm j >= 0; affirm j < size(xs); affirm k >= 0; affirm k < size(xs); }]\n"
            "    [{ }]\n"
            "{\n"
            "    ys = clone(xs);\n"
            "    ys.set(i, 1);\n"
            "    ys.set(j, 2);\n"
            "    affirm get(ys, k) = 3;\n"
            "    return 0;\n"
            "};\nreturn 0;\n"
        )
        self.source.write_text(text)
        doc = self.explain("--function", "rowProbe")
        self.assertEqual(doc["status"], "unproved")
        crowding = doc["sites"][0]["diagnostic"]["visit"]["crowding"]
        self.assertIsNotNone(crowding)
        self.assertGreater(crowding["row_splits"]["used"], 0)
        self.assertTrue(crowding["row_splits"]["by_target"])
        self.assertEqual(crowding["row_splits"]["by_target"][0]["kind"], "set")

    def test_crowding_sibling_branch_isolation(self):
        # Branch 1 calls helperA (adding 34 forall templates + order facts and succeeding);
        # Branch 2 calls helperB (adding 34 forall templates + order facts and hitting the
        # saturation cap on a failing check). After rewinding/restoring between sibling
        # branches, Branch 2's crowding must attribute slice, template, and saturation
        # pressure to helperB and never mention sibling helperA.
        ens_a = "".join(
            f"        affirm forall k in 0..size(xs): get(xs, k) = 888 => propA(get(xs, k), {i}) >= 0;\n"
            for i in range(1, 35)
        )
        ens_b = "".join(
            f"        affirm forall k in 0..size(xs): get(xs, k) = 999 => propB(get(xs, k), {i}) >= 0;\n"
            for i in range(1, 35)
        )
        reads = "".join(f"        affirm get(xs, {i}) >= 0;\n" for i in range(9))
        text = (
            "ghost fn propA(x: Int, salt: Int) -> Int [{ }] [{ affirm return >= 0; }] {\n"
            "    if x + salt >= 0 { return x + salt; };\n"
            "    return 0;\n"
            "};\n"
            "ghost fn propB(x: Int, salt: Int) -> Int [{ }] [{ affirm return >= 0; }] {\n"
            "    if x + salt >= 0 { return x + salt; };\n"
            "    return 0;\n"
            "};\n"
            "ghost fn helperA(xs: &List<Int>) -> ()\n"
            "    [{ affirm size(xs) >= 12; }]\n"
            f"    [{{\n{ens_a}    }}]\n"
            "{ return (); };\n"
            "ghost fn helperB(xs: &List<Int>) -> ()\n"
            "    [{ affirm size(xs) >= 12; }]\n"
            f"    [{{\n{ens_b}    }}]\n"
            "{ return (); };\n"
            "fn branchSplit(flag: Bool, xs: &List<Int>, idx: Int) -> Int\n"
            "    [{ affirm size(xs) >= 12; affirm idx >= 0; affirm idx < size(xs);\n"
            "       affirm forall k in 0..size(xs): get(xs, k) >= 0; }]\n"
            "    [{ }]\n"
            "{\n"
            "    if flag {\n"
            "        helperA(xs);\n"
            "        return 0;\n"
            "    } else {\n"
            f"{reads}"
            "        helperB(xs);\n"
            "        affirm get(xs, idx) < 0;\n"
            "        return 1;\n"
            "    };\n"
            "};\nreturn 0;\n"
        )
        self.source.write_text(text)
        doc = self.explain("--function", "branchSplit")
        self.assertEqual(doc["status"], "unproved")
        crowding = doc["sites"][0]["diagnostic"]["visit"]["crowding"]
        self.assertIsNotNone(crowding)
        self.assertIn("sat", crowding["caps_hit"])
        self.assertTrue(
            any(o.get("origin") == "calling helperB" and o["admitted_cost"] > 0 for o in crowding["slice"]["by_origin"]),
            crowding["slice"]["by_origin"],
        )
        self.assertEqual(crowding["templates"]["by_origin"][0]["origin"], "calling helperB")
        self.assertEqual(crowding["saturation"]["by_origin"][0]["origin"], "calling helperB")
        raw_json = json.dumps(crowding)
        self.assertNotIn("helperA", raw_json)
        self.assertNotIn("propA", raw_json)
        plain = self.run_cli("proof", "explain", self.source, "--function", "branchSplit")
        self.assertEqual(plain.returncode, 0, plain.stderr)
        self.assertIn("Crowding caps hit:", plain.stdout)
        self.assertIn("calling helperB", plain.stdout)
        self.assertNotIn("helperA", plain.stdout)
        self.assertNotIn("propA", plain.stdout)

    def test_explain_variant_implication_forwarding(self):
        ok_text = (
            "import std::core::types { Option };\n"
            "fn produce(p: Bool) -> Option<Int> [{ }] [{\n"
            "    affirm p = true => return is Option::Some;\n"
            "}] {\n"
            "    if p { return Option::Some { value: 42 }; };\n"
            "    return Option::None;\n"
            "};\n"
            "fn consume(p: Bool) -> Int [{ affirm p = true; }] [{ }] {\n"
            "    out = produce(p);\n"
            "    affirm out is Option::Some;\n"
            "    return (out as Option::Some).value;\n"
            "};\n"
            "return consume(true);\n"
        )
        self.source.write_text(ok_text)
        checked = self.run_cli("check", self.source)
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        explained = self.explain("--function", "consume", "--at", "10:5")
        self.assertEqual(explained["status"], "mapped")
        self.assertEqual(explained["sites"][0]["diagnostic"]["visit"]["default"], "ok")

        bad_text = ok_text.replace("[{ affirm p = true; }]", "[{ }]", 1)
        self.source.write_text(bad_text)
        explained_bad = self.explain("--budget", "deep")
        self.assertEqual(explained_bad["status"], "unproved")
        self.assertEqual(explained_bad["sites"][0]["frame"], "consume")
        self.assertEqual(explained_bad["sites"][0]["diagnostic"]["normal"]["code"], 1)
        self.assertEqual(explained_bad["sites"][0]["diagnostic"]["visit"]["default"], "unproved")
        explained_bad_at = self.explain("--function", "consume", "--at", "10:5", "--budget", "deep")
        self.assertEqual(explained_bad_at["sites"][0]["line"], 10)
        self.assertEqual(explained_bad_at["sites"][0]["diagnostic"]["visit"]["default"], "unproved")


if __name__ == "__main__":
    unittest.main()
