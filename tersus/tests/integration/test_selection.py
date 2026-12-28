#!/usr/bin/env python3
"""Run with python3 tests/integration/test_selection.py ./tersus (Linux)."""

import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
BIN = str(Path(sys.argv.pop(1)).resolve()) if __name__ == "__main__" else str(ROOT / "tersus")


def path_id(path):
    name = str(path.relative_to(ROOT) if path.is_relative_to(ROOT) else path)
    return './' + name if name.startswith('-') else name


def case(name, source="return 1;"):
    return f"CASE {name}\nKIND check-pass\nSOURCE {len(source.encode())}\n{source}\nEND\n"


class TestSelection(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="test selection '")
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name).resolve()
        self.a = self.dir / "a.tests"
        self.b = self.dir / "b.tests"
        self.native = self.dir / "c.tersus"
        self.native.write_text("return 0;")
        self.b.write_text(case("same"))
        self.a.write_text(case("same") + case("same again"))
        self.ids = [f"{path_id(self.a)}::same", f"{path_id(self.a)}::same again",
                    f"{path_id(self.b)}::same", path_id(self.native)]

    def cli(self, *args, code=0, discover=True):
        env = os.environ.copy()
        if discover:
            # Listing and rejection must not need a toolchain or writable cache.
            env["TERSUS_CACHE_DIR"] = str(self.a / "not-a-directory")
        result = subprocess.run([BIN, "test", *args], cwd=ROOT, env=env, capture_output=True,
                                text=True, timeout=300)
        self.assertEqual(result.returncode, code, (args, result.stdout, result.stderr))
        if code == 2:
            self.assertIn("tersus test:", result.stderr)
            self.assertEqual(result.stdout, "")
        return result.stdout

    def listing(self, *args):
        return self.cli("--list", *args).splitlines()

    def test_stable_ids_and_selectors(self):
        self.assertEqual(self.listing(self.dir), self.ids)
        self.assertEqual(self.listing(self.native, self.b, self.a), self.ids)
        self.assertEqual(self.listing(self.dir, "--filter", "same"), self.ids[:3])
        self.assertEqual(self.listing("--filter", "c.tersus", self.dir), self.ids[3:])
        self.assertEqual(self.listing("--skip", "again", self.dir, "--skip", "c.tersus"), self.ids[::2])
        for identity in self.ids:
            self.assertEqual(self.listing(self.dir, "--exact", identity), [identity])
        self.a.write_text(case("new") + case("same again") + case("same"))
        self.assertEqual(self.listing(self.a, "--exact", self.ids[0]), self.ids[:1])

    def test_shard_before_filter_and_skip(self):
        for k in (1, 2):
            self.assertEqual(self.listing(self.dir, "--shard", f"{k}/2"), self.ids[k - 1::2])
        self.assertEqual(self.listing(self.dir, "--shard", "2/2", "--filter", "again"), self.ids[1:2])
        self.assertEqual(self.listing(self.dir, "--shard", "1/2", "--skip", "again"), self.ids[::2])

    def test_bad_arguments_are_never_paths_or_empty_selections(self):
        bad = [("--bogus",), ("-x",), ("--list",), ("--allow-empty",), ("",),
               ("--filter", "x", "--exact", "y"), ("--shard", "1/1", "--shard", "1/2")]
        for flag in ("--filter", "--exact", "--shard", "--skip"):
            bad.extend([(flag,), (flag, ""), (flag, "  "), (flag, "--unknown")])
        for flag in ("--exact", "--filter"):
            bad.append((flag, "x", flag, "y"))
        for shard in ("1", "/1", "1/", "0/1", "1/0", "2/1", "1/2/3", "x/1", "1/2x", "1/999999999999999999999"):
            bad.append(("--shard", shard))
        for args in bad:
            with self.subTest(args=args):
                self.cli(self.a, "--list", "--allow-empty", *args, code=2)

    def test_bad_input_invalidates_entire_inventory(self):
        empty = self.dir / "empty"
        empty.mkdir()
        unsupported = self.dir / "wrong.txt"
        unsupported.write_text(case("unused"))
        for path in (self.dir / "missing.tests", str(self.dir) + "/missing/../a.tests",
                     str(self.a) + "/", unsupported, empty, self.b, self.dir):
            with self.subTest(path=path):
                self.cli("--list", self.b, path, "--allow-empty", code=2)
        alias = self.dir / "alias.tests"
        os.link(self.a, alias)
        self.cli("--list", self.a, alias, "--allow-empty", code=2)
        for text in ("", "not a suite\n", case(""), case(" \t"), case("bad\x00name"),
                     case("dup") + case("dup")):
            self.b.write_text(text)
            with self.subTest(text=text):
                for mode in ([], ["--list"]):
                    self.cli(*mode, self.a, "--exact", self.ids[0], self.b, "--allow-empty", code=2)

    def test_kind_and_entry_are_checked_before_selection(self):
        for fields in ("SOURCE 0\n\n", "KIND unknown\nSOURCE 0\n\n",
                       "KIND check-fail\nKIND check-pass\nSOURCE 0\n\n", "KIND check-pass\n",
                       "KIND pkg-check-fail\n", "KIND pkg-run-eq\nFILE other.tersus 0\n\n"):
            self.b.write_text(f"CASE invalid\n{fields}END\n")
            with self.subTest(fields=fields):
                self.cli("--list", self.b, code=2)
                for mode in ([], ["--list"]):
                    self.cli(*mode, self.dir, "--filter", "same", "--allow-empty", code=2)
        for entry in ("main.tersus", "app/main.tersus"):
            self.b.write_text(f"CASE pkg\nKIND pkg-check-pass\nFILE {entry} 0\n\nEND\n")
            self.assertEqual(self.listing(self.b), [f"{path_id(self.b)}::pkg"])

    def test_empty_is_explicit(self):
        for args in [("--filter", "absent"), ("--exact", "same"), ("--skip", "same"),
                     ("--shard", "3/3"), ("--exact", self.ids[0], "--skip", "same")]:
            with self.subTest(args=args):
                self.cli(self.a, *args, code=2)
                self.cli("--list", self.a, *args, code=2)
                self.assertEqual(self.listing(self.a, *args, "--allow-empty"), [])
                self.assertIn("0 passed, 0 failed", self.cli(self.a, *args, "--allow-empty"))

    def test_real_corpus_default_and_single_file(self):
        ids = self.listing()
        self.assertEqual(len(ids), len(set(ids)))
        sample = "tests/corpus/basics.tests"
        subset = [s for s in ids if s.startswith(sample + "::")]
        self.assertEqual(self.listing(ROOT / sample), subset)
        self.assertEqual(self.listing("./" + sample, "--filter", "testControlFlow / testEvalIf"),
                         [s for s in subset if "testControlFlow / testEvalIf" in s])
        chosen = sample + "::testControlFlow / testEvalIf [run-eq 01]"
        self.assertIn(chosen, subset)
        self.assertEqual(self.listing("--exact", chosen), [chosen])
        self.assertIn("1 passed, 0 failed", self.cli("--exact", chosen, discover=False))

    def test_execution_and_rerun(self):
        name = "can't split :: this $name; `literal`"
        self.a.write_text(case("same") + case(name, "return undefinedName;"))
        identity = f"{path_id(self.a)}::{name}"
        self.assertEqual(self.listing(self.dir, "--exact", identity), [identity])
        self.assertIn("2 passed, 0 failed", self.cli(self.dir, "--skip", "split", "--skip", "c.tersus", discover=False))
        self.assertIn("1 passed, 0 failed", self.cli(self.dir, "--exact", path_id(self.native), discover=False))
        result = subprocess.run([BIN, "--repo-root", str(ROOT), "--freestanding-checked", "test",
                                 self.dir, "--filter", "split", "--shard", "2/2"], cwd=ROOT,
                                text=True, capture_output=True, timeout=300)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn(f"[FAIL] {identity}:", result.stdout)
        command, = [s[len("[RERUN] "):] for s in result.stdout.splitlines() if s.startswith("[RERUN] ")]
        self.assertEqual(shlex.split(command), [BIN, "--repo-root", str(ROOT), "--freestanding-checked",
                                                "test", "--exact", identity, str(self.a)])
        again = subprocess.run(shlex.split(command), cwd=ROOT, text=True, capture_output=True, timeout=300)
        self.assertEqual(again.returncode, 1, again.stdout + again.stderr)
        self.assertIn(f"[FAIL] {identity}:", again.stdout)
        self.assertIn("0 passed, 1 failed", again.stdout)


if __name__ == "__main__":
    unittest.main()
