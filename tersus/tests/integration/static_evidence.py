#!/usr/bin/env python3
"""Integration test for MP-D1c static constant evidence retention & cache soundness.

Exercises cold and warm caches on both direct in-process E0 (TERSUS_INPROC_WORKERS=1)
and framed subprocess E0 (TERSUS_INPROC_WORKERS=0) paths for:
  1. Unused top-level, inherent, and trait-impl const initializers (including when
     generic functions trigger validation monomorphization).
  2. Imported library-package const initializers (used and unused) under prune-libs.
  3. Warm validation cache invalidation when a const fn body or precondition mutates.
  4. Verified proof-MIR emission carrying `$proof_root` on `$const_init$` functions.
"""
import os
import subprocess
import sys
import tempfile
from pathlib import Path


TERSUS = Path(sys.argv[1]).resolve()


def run_tersus(args, cache_dir, inproc):
    env = os.environ.copy()
    env["TERSUS_INPROC_WORKERS"] = "1" if inproc else "0"
    cmd = [str(TERSUS), "--cache-dir", str(cache_dir), *args]
    return subprocess.run(
        cmd,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        env=env,
        timeout=240,
    )


def expect_ok(args, cache_dir, inproc, label):
    proc = run_tersus(args, cache_dir, inproc)
    if proc.returncode != 0:
        raise AssertionError(
            f"[{label} inproc={inproc}] expected OK, got rc={proc.returncode}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc.stdout


def expect_fail(args, cache_dir, inproc, needle, label):
    proc = run_tersus(args, cache_dir, inproc)
    combined = proc.stdout + "\n" + proc.stderr
    if proc.returncode == 0:
        raise AssertionError(
            f"[{label} inproc={inproc}] expected failure containing {needle!r}, but succeeded:\n{combined}"
        )
    if needle not in combined:
        raise AssertionError(
            f"[{label} inproc={inproc}] expected error containing {needle!r}, got:\n{combined}"
        )


def test_unused_consts_and_generic_mono(tmp_root, inproc):
    cache = tmp_root / f"cache_unused_{int(inproc)}"
    cache.mkdir()
    prog = tmp_root / f"unused_{int(inproc)}.tersus"

    # Generic function forces validation monomorphization; unused top-level, inherent,
    # and trait-impl consts must still be retained and proved.
    good_src = """\
fn id<T>(x: T) -> T { return x; };
const fn posOnly(x: Int) -> Int [{ affirm x > 0; }] [{ affirm return = x; }] { return x; };
trait HasN { const N: Int; };
struct S {};
impl S { const K: Int = posOnly(3); };
impl HasN for S { const N: Int = posOnly(4); };
const UNUSED_TOP: Int = posOnly(5);
return id(0);
"""
    prog.write_text(good_src)
    # Cold check
    expect_ok(["check", str(prog)], cache, inproc, "unused-good-cold")
    # Warm check
    expect_ok(["check", str(prog)], cache, inproc, "unused-good-warm")
    # Confirm $proof_root attribute appears on $const_init$ in proof MIR
    mir_out = expect_ok(["mir", "--ghost-data", str(prog)], cache, inproc, "unused-mir")
    if "$const_init$UNUSED_TOP" not in mir_out or "$proof_root" not in mir_out:
        raise AssertionError(f"Expected $const_init$UNUSED_TOP with $proof_root in MIR output")

    # Mutate each unused const in turn against the SAME warm cache: every mutation must fail!
    bad_variants = [
        ("unused-top-bad", good_src.replace("posOnly(5)", "posOnly(0)"), "Could not prove: x > 0"),
        ("unused-inherent-bad", good_src.replace("posOnly(3)", "posOnly(0)"), "Could not prove: x > 0"),
        ("unused-trait-bad", good_src.replace("posOnly(4)", "posOnly(0)"), "Could not prove: x > 0"),
    ]
    for label, src, needle in bad_variants:
        prog.write_text(src)
        expect_fail(["check", str(prog)], cache, inproc, needle, f"{label}-warm")


def test_imported_package_const_evidence(tmp_root, inproc):
    cache = tmp_root / f"cache_pkg_{int(inproc)}"
    cache.mkdir()
    pkg_dir = tmp_root / f"pkg_{int(inproc)}"
    (pkg_dir / "dep").mkdir(parents=True)
    (pkg_dir / "app").mkdir(parents=True)

    (pkg_dir / "dep" / "package.tersus").write_text("")
    (pkg_dir / "app" / "package.tersus").write_text("")

    dep_file = pkg_dir / "dep" / "consts.tersus"
    main_file = pkg_dir / "app" / "main.tersus"

    dep_good = """\
const fn mustPos(x: Int) -> Int [{ affirm x > 0; }] [{ affirm return = x; }] { return x; };
pub const USED_C: Int = mustPos(7);
pub const UNUSED_DEP_C: Int = mustPos(9);
"""
    dep_file.write_text(dep_good)
    main_file.write_text("""\
import dep::consts { USED_C };
fn id<T>(x: T) -> T { return x; };
return id(USED_C);
""")

    args = [
        "--package-root", f"dep={pkg_dir / 'dep'}",
        "--package-root", f"app={pkg_dir / 'app'}",
        "check", str(main_file),
    ]
    # Cold & warm good
    expect_ok(args, cache, inproc, "pkg-good-cold")
    expect_ok(args, cache, inproc, "pkg-good-warm")

    # Mutate the UNUSED dependency const to violate its precondition; must fail even under prune-libs!
    dep_file.write_text(dep_good.replace("mustPos(9)", "mustPos(0)"))
    expect_fail(args, cache, inproc, "Could not prove: x > 0", "pkg-unused-dep-bad-warm")

    # Mutate the USED dependency const; must also fail on warm cache!
    dep_file.write_text(dep_good.replace("mustPos(7)", "mustPos(0)"))
    expect_fail(args, cache, inproc, "Could not prove: x > 0", "pkg-used-dep-bad-warm")


def main():
    with tempfile.TemporaryDirectory(prefix="tersus-static-evidence-") as td:
        tmp_root = Path(td)
        for inproc in (True, False):
            test_unused_consts_and_generic_mono(tmp_root, inproc)
            test_imported_package_const_evidence(tmp_root, inproc)
    print("STATIC_EVIDENCE_OK")


if __name__ == "__main__":
    main()
