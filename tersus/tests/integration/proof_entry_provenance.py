#!/usr/bin/env python3
"""Entry coordinates must not pick up named functions from other files."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


BIN = Path(sys.argv.pop(1)).resolve()
ROOT = Path(__file__).resolve().parents[2]


def function(name):
    return f"fn {name}(x: Int) -> Int ~ {{\n  affirm x === x;\n  return x;\n}};\n"


class EntryProvenanceTest(unittest.TestCase):
    def assert_entry_site(self, target, frame, package, stem, at="2:3"):
        result = subprocess.run(
            [str(BIN), "--repo-root", str(ROOT), "--std-root", str(ROOT / "lib/std"),
             "proof", "explain", str(target), "--at", at, "--json"],
            text=True, capture_output=True, check=False, timeout=300,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        explained = json.loads(result.stdout)
        self.assertEqual(explained["status"], "mapped", explained)
        self.assertTrue(explained["sites"], explained)
        for site in explained["sites"]:
            self.assertEqual((site["line"], site["column"]), (2, 3), site)
            self.assertEqual(site["frame"], frame, site)
            self.assertEqual(site["source"], {"package": package, "module": "", "stem": stem})

    def test_exact_file_within_entry_module(self):
        with tempfile.TemporaryDirectory(prefix="tersus-proof-provenance-") as tmp:
            package = Path(tmp) / "example"
            package.mkdir()
            (package / "package.tersus").touch()
            entry = package / "main.tersus"
            sibling = package / "main.extra.tersus"
            entry.write_text(function("fromEntry"))
            sibling.write_text(function("fromSibling"))

            # Both functions have bare names and the same line and column. The
            # resolver also gives both files the same first-dot stem, "main".
            self.assert_entry_site(entry, "fromEntry", "example", "main")
            self.assert_entry_site(sibling, "fromSibling", "example", "main.extra")
            foreign_frame = subprocess.run(
                [str(BIN), "--repo-root", str(ROOT), "--std-root", str(ROOT / "lib/std"),
                 "proof", "explain", str(entry), "--at", "2:3", "--function", "fromSibling", "--json"],
                text=True, capture_output=True, check=False, timeout=300,
            )
            self.assertEqual(foreign_frame.returncode, 0, foreign_frame.stdout + foreign_frame.stderr)
            result = json.loads(foreign_frame.stdout)
            self.assertEqual(result["status"], "unmapped", result)
            self.assertEqual(result["sites"], [])

            crowded = "fn fromSibling(x: Int) -> Int ~ {\n  " + "affirm x === x; " * 65 + "\n  return x;\n};\n"
            sibling.write_text(crowded)
            self.assert_entry_site(entry, "fromEntry", "example", "main", at="2")

    def test_entry_inherent_method_has_source_provenance(self):
        with tempfile.TemporaryDirectory(prefix="tersus-proof-method-") as tmp:
            entry = Path(tmp) / "method.tersus"
            entry.write_text(
                "struct Counter { value: Int };\nimpl Counter {\n"
                "  fn inspect(self: &Self) -> Int ~ {\n"
                "    affirm 1 === 1;\n    return self.value;\n  };\n};\nreturn 0;\n"
            )
            result = subprocess.run(
                [str(BIN), "--repo-root", str(ROOT), "--std-root", str(ROOT / "lib/std"),
                 "proof", "explain", str(entry), "--at", "4:5", "--json"],
                text=True, capture_output=True, check=False, timeout=300,
            )
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            doc = json.loads(result.stdout)
            self.assertEqual(doc["status"], "mapped", doc)
            self.assertTrue(doc["sites"], doc)
            for site in doc["sites"]:
                self.assertTrue(site["frame"].endswith("::inspect"), site)
                self.assertEqual(site["source"]["stem"], "method", site)

    def test_entry_trait_method_has_source_provenance(self):
        with tempfile.TemporaryDirectory(prefix="tersus-proof-trait-method-") as tmp:
            entry = Path(tmp) / "traits.tersus"
            text = (ROOT / "examples/traits.tersus").read_text()
            needle = "        return Self { value: self.value + by };"
            original_line = text[:text.index(needle)].count("\n") + 1
            entry.write_text(text.replace(needle, "        affirm by >= 0;\n" + needle, 1))
            result = subprocess.run(
                [str(BIN), "--repo-root", str(ROOT), "--std-root", str(ROOT / "lib/std"),
                 "proof", "explain", str(entry), "--at", f"{original_line}:9", "--json"],
                text=True, capture_output=True, check=False, timeout=300,
            )
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            doc = json.loads(result.stdout)
            self.assertEqual(doc["status"], "mapped", doc)
            self.assertTrue(doc["sites"], doc)
            for site in doc["sites"]:
                self.assertTrue(site["frame"].endswith("::advance"), site)
                self.assertEqual(site["source"]["stem"], "traits", site)

    def test_renamed_function_in_standalone_entry(self):
        with tempfile.TemporaryDirectory(prefix="tersus-proof-provenance-") as tmp:
            entry = Path(tmp) / "solo.tersus"
            entry.write_text(function("main"))
            self.assert_entry_site(entry, "main#2", "", "solo")


if __name__ == "__main__":
    unittest.main()
