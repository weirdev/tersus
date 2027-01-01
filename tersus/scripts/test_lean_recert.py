#!/usr/bin/env python3
"""Unit tests for tersus/scripts/lean_recert.py."""

import hashlib
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import lean_recert as lr


class DetectChangedUnitsTest(unittest.TestCase):
    def test_compiler_only(self):
        units, rt, val = lr.detect_changed_units([
            "tersus/compiler/libbuild.tersus",
            "tersus/bootstrap/tersus.sha256",
            "tersus/scripts/run_integration.py",
        ])
        self.assertEqual(units, {"compiler"})
        self.assertFalse(rt)
        self.assertFalse(val)

    def test_frontend_only(self):
        units, rt, val = lr.detect_changed_units([
            "tersus/lib/elaborate/check.tersus",
            "tersus/lib/parser/syntax/expr.tersus",
        ])
        self.assertEqual(units, {"frontend"})
        self.assertFalse(rt)
        self.assertFalse(val)

    def test_mir_touches_compiler_and_emitter(self):
        units, rt, val = lr.detect_changed_units(["tersus/lib/mir/encode/types.tersus"])
        self.assertEqual(units, {"compiler", "emitter"})
        self.assertFalse(rt)
        self.assertFalse(val)

    def test_data_std_or_bootstrap_touches_all_three(self):
        for path in [
            "tersus/lib/data/codec/codec.tersus",
            "tersus/lib/std/map/map.tersus",
            "tersus/bootstrap/entry_fast.ll",
            "tersus/bootstrap/build.sh",
            "tersus/bootstrap/tersus.sha256",
            "tersus/lib/newpkg/foo.tersus",
        ]:
            with self.subTest(path=path):
                units, rt, val = lr.detect_changed_units([path])
                self.assertEqual(units, {"compiler", "frontend", "emitter"})
                self.assertFalse(rt)
                self.assertFalse(val)

    def test_runtime_and_std_sys_flagged(self):
        for path in [
            "tersus/lib/std/sys/runtime.tersus",
            "tersus/lib/std/sys/alloc.tersus",
            "tersus/bootstrap/runtime.sha256",
        ]:
            with self.subTest(path=path):
                units, rt, val = lr.detect_changed_units([path])
                self.assertEqual(units, {"compiler", "frontend", "emitter"})
                self.assertTrue(rt)
                self.assertFalse(val)

    def test_validation_flagged_separately(self):
        units, rt, val = lr.detect_changed_units(["tersus/lib/validation/driver.tersus"])
        self.assertEqual(units, set())
        self.assertFalse(rt)
        self.assertTrue(val)

    def test_zero_seed_paths(self):
        units, rt, val = lr.detect_changed_units([
            "tersus/tests/corpus/control.tests",
            "tersus/scripts/perf_guard.py",
            "AGENTS.md",
            ".github/workflows/ci.yml",
        ])
        self.assertEqual(units, set())
        self.assertFalse(rt)
        self.assertFalse(val)


class ExtractUnitFromSeedTest(unittest.TestCase):
    def test_round_trip_matches_combine_layout(self):
        c_ir = "; @tersus-hdr-begin\n@c1_x = global i64 1\n; @tersus-hdr-end\n"
        f_ir = "; @tersus-hdr-begin\n@f1_x = global i64 2\n; @tersus-hdr-end"
        e_ir = ""
        combined = (
            "; @tersus-unit-begin compiler\n" + c_ir + "\n; @tersus-unit-end compiler\n"
            "; @tersus-unit-begin frontend\n" + f_ir + "\n; @tersus-unit-end frontend\n"
            "; @tersus-unit-begin emitter\n" + e_ir + "\n; @tersus-unit-end emitter\n"
            "; dispatcher\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            seed = Path(tmp) / "tersus.ll"
            seed.write_text(combined, encoding="utf-8")
            for name, expected in [("compiler", c_ir), ("frontend", f_ir), ("emitter", e_ir)]:
                out = Path(tmp) / f"{name}.ll"
                self.assertTrue(lr.extract_unit_from_seed(seed, name, out))
                self.assertEqual(out.read_text(encoding="utf-8"), expected)

    def test_missing_markers_returns_false_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp:
            seed = Path(tmp) / "legacy.ll"
            seed.write_text("; no unit markers\ndefine void @foo() { ret void }\n", encoding="utf-8")
            out = Path(tmp) / "compiler.ll"
            self.assertFalse(lr.extract_unit_from_seed(seed, "compiler", out))
            self.assertFalse(out.exists())


class EndToEndDriverTest(unittest.TestCase):
    def _make_stub_repo(self, root: Path, mode: str = "same") -> tuple[Path, Path, str]:
        tersus = root / "tersus"
        for sub in ("bootstrap", "scripts", "compiler", "lib/validation", "examples"):
            (tersus / sub).mkdir(parents=True, exist_ok=True)
        (tersus / "scripts" / "lean_recert.py").write_text("# placeholder\n")
        (tersus / "scripts" / "perf_guard.py").write_text("import sys; sys.exit(0)\n")
        (tersus / "scripts" / "check_format.py").write_text("import sys; sys.exit(0)\n")
        (tersus / "compiler" / "a.tersus").write_text("fn a() -> Int { return 1; };\n")
        (tersus / "examples" / "hello.tersus").write_text("return 0;\n")
        seed = root / "base.ll"
        seed.write_text(
            "; @tersus-unit-begin compiler\n; SAME compiler\n\n; @tersus-unit-end compiler\n"
            "; @tersus-unit-begin frontend\n; SAME frontend\n\n; @tersus-unit-end frontend\n"
            "; @tersus-unit-begin emitter\n; SAME emitter\n\n; @tersus-unit-end emitter\n"
        )
        rt = root / "runtime.ll"
        rt.write_text("; rt\n")
        base_sha = hashlib.sha256(seed.read_bytes()).hexdigest()
        (tersus / "bootstrap" / "tersus.sha256").write_text(base_sha + "\n")
        if mode == "t2_eq_t3":
            t2_tag, t3_tag = "STAGE2", "STAGE2"
        elif mode == "diverge":
            t2_tag, t3_tag = "STAGE2", "STAGE3"
        else:
            t2_tag, t3_tag = "SAME", "SAME"
        (tersus / "bootstrap" / "build.sh").write_text(
            "#!/bin/sh\nset -eu\n"
            "pin=$(awk '{print $1; exit}' bootstrap/tersus.sha256)\n"
            "act=$(sha256sum \"$TERSUS_SEED_FILE\" | awk '{print $1}')\n"
            "[ \"$pin\" = \"$act\" ] || { echo PIN MISMATCH >&2; exit 1; }\n"
            "cat > \"$1\" <<'BIN'\n"
            "#!/bin/sh\n"
            "if [ \"$1\" = validate-self ]; then echo VALIDATOR_SELF_CHECK_OK; exit 0; fi\n"
            "if [ \"$1\" = check ]; then echo OK; exit 0; fi\n"
            "if [ \"$1\" = bootstrap ] && [ \"$2\" = --emit-unit ]; then\n"
            "  case \"$0\" in\n"
            f"    *t2-tersus) echo \"; {t3_tag} $3\" > \"$4\" ;;\n"
            f"    *t1-tersus) echo \"; {t2_tag} $3\" > \"$4\" ;;\n"
            "    *) echo \"; SAME $3\" > \"$4\" ;;\n"
            "  esac\n"
            "  exit 0\n"
            "fi\n"
            "if [ \"$1\" = bootstrap ] && [ \"$2\" = --combine-seed ]; then\n"
            "  cat \"$3\" \"$4\" \"$5\" > \"$6\"; exit 0\n"
            "fi\n"
            "BIN\nchmod +x \"$1\"\n"
        )
        git = lambda *a: subprocess.run(
            ["git", "-C", str(root), "-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false", *a],
            check=True,
            capture_output=True,
        )
        git("init", "-q")
        git("add", "tersus")
        git("commit", "-q", "-m", "base")
        return seed, rt, base_sha

    def test_refuses_wrong_base_seed_by_default(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            seed, rt, _ = self._make_stub_repo(root)
            wrong = root / "wrong.ll"
            wrong.write_text("; wrong\n")
            with patch.object(lr, "__file__", str(root / "tersus/scripts/lean_recert.py")):
                rc = lr.main(["--base", "HEAD", "--base-seed", str(wrong), "--runtime-seed", str(rt), "--cache-dir", str(root / "c"), "--out-dir", str(root / "o")])
            self.assertEqual(rc, 2)

    def test_restores_pin_on_t2_t3_mismatch(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            seed, rt, base_sha = self._make_stub_repo(root, mode="diverge")
            (root / "tersus/compiler/a.tersus").write_text("fn a() -> Int { return 2; };\n")
            with patch.object(lr, "__file__", str(root / "tersus/scripts/lean_recert.py")):
                rc = lr.main(["--base", "HEAD", "--base-seed", str(seed), "--runtime-seed", str(rt), "--cache-dir", str(root / "c"), "--out-dir", str(root / "o"), "--pin"])
            self.assertEqual(rc, 1)
            self.assertEqual((root / "tersus/bootstrap/tersus.sha256").read_text().strip(), base_sha)

    def test_accepts_and_pins_t2_when_t1_ne_t2_but_t2_eq_t3(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            seed, rt, base_sha = self._make_stub_repo(root, mode="t2_eq_t3")
            (root / "tersus/compiler/a.tersus").write_text("fn a() -> Int { return 2; };\n")
            seen_cmds: list[tuple[str, list[str]]] = []
            real_run = lr.run_cmd

            def spy(cmd, cwd, env, label):
                seen_cmds.append((label, list(cmd)))
                return real_run(cmd, cwd, env, label)

            with patch.object(lr, "__file__", str(root / "tersus/scripts/lean_recert.py")), patch.object(lr, "run_cmd", spy):
                rc = lr.main(["--base", "HEAD", "--base-seed", str(seed), "--runtime-seed", str(rt), "--cache-dir", str(root / "c"), "--out-dir", str(root / "o"), "--pin"])
            self.assertEqual(rc, 0)
            t2_sha = lr.sha256_file(root / "o" / "t2.ll")
            self.assertNotEqual(t2_sha, base_sha)
            self.assertEqual((root / "tersus/bootstrap/tersus.sha256").read_text().strip(), t2_sha)
            # Remaining gates (e.g. check_alloc) must run against t2-tersus, not t1-tersus!
            alloc_cmds = [cmd for lbl, cmd in seen_cmds if lbl == "check_alloc"]
            self.assertEqual(len(alloc_cmds), 1)
            self.assertTrue(alloc_cmds[0][-1].endswith("t2-tersus"))

    def test_untracked_compiler_file_triggers_bootstrap(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._make_stub_repo(root)
            (root / "tersus/compiler/new_untracked.tersus").write_text("fn b() -> Int { return 3; };\n")
            changed = lr.collect_changed_files(root, "HEAD")
            self.assertIn("tersus/compiler/new_untracked.tersus", changed)
            units, _, _ = lr.detect_changed_units(changed)
            self.assertEqual(units, {"compiler"})

    def test_no_pin_flag_fails_when_tree_pin_is_stale(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            seed, rt, base_sha = self._make_stub_repo(root, mode="same")
            (root / "tersus/compiler/a.tersus").write_text("fn a() -> Int { return 2; };\n")
            with patch.object(lr, "__file__", str(root / "tersus/scripts/lean_recert.py")):
                rc = lr.main(["--base", "HEAD", "--base-seed", str(seed), "--runtime-seed", str(rt), "--cache-dir", str(root / "c"), "--out-dir", str(root / "o")])
            self.assertEqual(rc, 1)
            self.assertEqual((root / "tersus/bootstrap/tersus.sha256").read_text().strip(), base_sha)

    def test_validation_only_runs_check_alloc_automatically(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            seed, rt, _ = self._make_stub_repo(root)
            (root / "tersus/lib/validation/v.tersus").write_text("fn v() -> Int { return 1; };\n")
            seen_labels: list[str] = []
            real_run = lr.run_cmd

            def spy(cmd, cwd, env, label):
                seen_labels.append(label)
                return real_run(cmd, cwd, env, label)

            with patch.object(lr, "__file__", str(root / "tersus/scripts/lean_recert.py")), patch.object(lr, "run_cmd", spy):
                rc = lr.main([
                    "--base", "HEAD", "--base-seed", str(seed), "--runtime-seed", str(rt),
                    "--cache-dir", str(root / "c"), "--out-dir", str(root / "o"),
                ])
            self.assertEqual(rc, 0)
            self.assertIn("validate_self", seen_labels)
            self.assertIn("check_alloc", seen_labels)

    def test_changed_corpus_and_integration_tests_run_on_zero_seed_and_bootstrap_paths(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            seed, rt, _ = self._make_stub_repo(root)
            (root / "tersus/scripts/test_run_integration.py").write_text("import sys; sys.exit(0)\n")
            (root / "tersus/scripts/test_integration_worker.py").write_text("import sys; sys.exit(0)\n")
            (root / "tersus/scripts/run_integration.py").write_text(
                "from dataclasses import dataclass\n"
                "@dataclass\nclass S: name: str; argv: list\n"
                "@dataclass\nclass L: suites: list\n"
                "@dataclass\nclass B: lanes: list\n"
                "def manifest(c): return [B([L([S('extra_suite', ['python3', 'tests/integration/extra_check.py', c])])])]\n"
                "if __name__ == '__main__': pass\n"
            )
            (root / "tersus/tests/corpus").mkdir(parents=True, exist_ok=True)
            (root / "tersus/tests/integration").mkdir(parents=True, exist_ok=True)
            (root / "tersus/tests/corpus/sample.tests").write_text("; sample\n")
            (root / "tersus/tests/integration/extra_check.py").write_text("import sys; sys.exit(0)\n")
            seen_cmds: list[tuple[str, list[str]]] = []
            real_run = lr.run_cmd

            def spy(cmd, cwd, env, label):
                seen_cmds.append((label, list(cmd)))
                if label in ("changed_tests", "changed_integration"):
                    return 0.01
                return real_run(cmd, cwd, env, label)

            # 0-seed path: tests-only change MUST run changed corpus + manifest-listed integration suite
            with patch.object(lr, "__file__", str(root / "tersus/scripts/lean_recert.py")), patch.object(lr, "run_cmd", spy):
                rc = lr.main([
                    "--base", "HEAD", "--base-seed", str(seed), "--runtime-seed", str(rt),
                    "--cache-dir", str(root / "c"), "--out-dir", str(root / "o"),
                ])
            self.assertEqual(rc, 0)
            labels = [lbl for lbl, _ in seen_cmds]
            self.assertIn("changed_tests", labels)
            self.assertIn("changed_integration", labels)

            # Unmapped test file (e.g., fixture/helper not in manifest) MUST refuse by default
            (root / "tersus/tests/integration/unmapped_helper.tersus").write_text("return 7;\n")
            with patch.object(lr, "__file__", str(root / "tersus/scripts/lean_recert.py")), patch.object(lr, "run_cmd", spy):
                rc_refused = lr.main([
                    "--base", "HEAD", "--base-seed", str(seed), "--runtime-seed", str(rt),
                    "--cache-dir", str(root / "c"), "--out-dir", str(root / "o"),
                ])
            self.assertEqual(rc_refused, 1)
            (root / "tersus/tests/integration/unmapped_helper.tersus").unlink()

            # Bootstrap path: compiler change + changed tests MUST run check_alloc AND changed tests before pinning
            seen_cmds.clear()
            (root / "tersus/compiler/a.tersus").write_text("fn a() -> Int { return 99; };\n")
            with patch.object(lr, "__file__", str(root / "tersus/scripts/lean_recert.py")), patch.object(lr, "run_cmd", spy):
                rc = lr.main([
                    "--base", "HEAD", "--base-seed", str(seed), "--runtime-seed", str(rt),
                    "--cache-dir", str(root / "c2"), "--out-dir", str(root / "o2"), "--pin",
                ])
            self.assertEqual(rc, 0)
            labels = [lbl for lbl, _ in seen_cmds]
            self.assertIn("check_alloc", labels)
            self.assertIn("changed_tests", labels)
            self.assertIn("changed_integration", labels)


class BuildShBootObjCacheTest(unittest.TestCase):
    def test_boot_obj_cache_hit_tamper_rejection_and_wrapper_invalidation(self):
        import os as _os
        build_sh = Path(__file__).resolve().parent.parent / "bootstrap" / "build.sh"
        lines = build_sh.read_text(encoding="utf-8").splitlines()
        start = next(i for i, l in enumerate(lines) if l == 'BOOT_OBJ_CACHE=""')
        fn_start = next(i for i in range(start, len(lines)) if lines[i] == "compile_cached_obj() {")
        end = next(i for i in range(fn_start, len(lines)) if lines[i] == "}") + 1
        snippet = "\n".join(lines[start:end]) + "\n"

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            fn_sh = root / "fn.sh"
            fn_sh.write_text(snippet, encoding="utf-8")
            src = root / "runtime.ll"
            src.write_text("; dummy ir\n", encoding="utf-8")
            calls = root / "calls"
            clang = root / "fake-clang"

            def write_clang(tag: str):
                clang.write_text(
                    "#!/bin/sh\n"
                    'if [ "$1" = --version ]; then echo "clang version 21.1.7"; echo "Target: x86_64-linux"; exit 0; fi\n'
                    'out=""\n'
                    'while [ $# -gt 0 ]; do [ "$1" = -o ] && out="$2"; shift; done\n'
                    f'echo "obj-{tag}" > "$out"\n'
                    f'echo "{tag}" >> "{calls}"\n',
                    encoding="utf-8",
                )
                clang.chmod(0o755)

            def run_once(out_name: str) -> str:
                env = {
                    "PATH": _os.environ.get("PATH", "/usr/bin:/bin"),
                    "TERSUS_CACHE_DIR": str(root / "cache dir"),
                    "CLANG": str(clang),
                    "PROFILE_BUILD": "0",
                    "PROFILE_CFLAGS": "",
                }
                subprocess.run(
                    ["sh", "-euc", f'. "{fn_sh}"; compile_cached_obj "{src}" "{root / out_name}" runtime'],
                    env=env,
                    check=True,
                )
                return (root / out_name).read_text(encoding="utf-8").strip()

            write_clang("v1")
            self.assertEqual(run_once("o1.o"), "obj-v1")
            self.assertEqual(run_once("o2.o"), "obj-v1")
            self.assertEqual(calls.read_text(encoding="utf-8").splitlines(), ["v1"])

            cached_objs = list((root / "cache dir" / "boot-obj").glob("runtime-*.o"))
            self.assertEqual(len(cached_objs), 1)
            cached_objs[0].write_text("CORRUPT_BYTES\n", encoding="utf-8")
            self.assertEqual(run_once("o3.o"), "obj-v1")
            self.assertEqual(calls.read_text(encoding="utf-8").splitlines(), ["v1", "v1"])

            write_clang("v2")
            self.assertEqual(run_once("o4.o"), "obj-v2")
            self.assertEqual(calls.read_text(encoding="utf-8").splitlines(), ["v1", "v1", "v2"])


if __name__ == "__main__":
    unittest.main()
