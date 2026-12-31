#!/usr/bin/env python3
"""Run reachable legal controls, symbolic soundness proofs, end-to-end checks,
and Negative Control 1 for D4c (quantified captures and joins)."""
import os
import subprocess
import sys
import tempfile
from pathlib import Path

TERSUS_DIR = Path(__file__).resolve().parents[2]


def main() -> int:
    if len(sys.argv) < 2:
        print(f"usage: {sys.argv[0]} <tersus-bin>", file=sys.stderr)
        return 2
    tersus_bin = str(Path(sys.argv[1]).resolve())
    val_src = TERSUS_DIR / "lib" / "validation"
    fixture = TERSUS_DIR / "tests" / "integration" / "validation_d4c_captures_joins.tersus"

    with tempfile.TemporaryDirectory(prefix="tersus-val-d4c-") as td:
        val_pkg = Path(td) / "validation"
        val_pkg.mkdir()
        for p in val_src.iterdir():
            if p.name == "driver.tersus":
                continue
            (val_pkg / p.name).symlink_to(p)
        entry = val_pkg / "test_driver.tersus"
        entry.symlink_to(fixture)

        base_cmd = [
            tersus_bin,
            "--package-root", f"data={TERSUS_DIR / 'lib' / 'data'}",
        ]
        if os.environ.get("TERSUS_CACHE_DIR"):
            base_cmd += ["--cache-dir", os.environ["TERSUS_CACHE_DIR"]]

        res = subprocess.run(
            base_cmd + ["--freestanding-checked", "run", str(entry)],
            cwd=str(TERSUS_DIR),
            capture_output=True,
            text=True,
        )
        if res.returncode != 0 or res.stdout.strip() != "0":
            print("FAIL: D4c reachable legal control / end-to-end suite failed:", file=sys.stderr)
            print(res.stdout, file=sys.stderr)
            print(res.stderr, file=sys.stderr)
            return 1

        # Negative Control 1: falsify consequent under unchanged reachable antecedent.
        bad_src = fixture.read_text(encoding="utf-8")
        needle = "    wCross = hullWeaken(&bLeftOnlyLo, &bRightOnlyHi);\n    affirm wCross.hasLo === false;"
        replacement = "    wCross = hullWeaken(&bLeftOnlyLo, &bRightOnlyHi);\n    affirm wCross.hasLo === true;"
        assert needle in bad_src
        entry.unlink()
        entry.write_text(bad_src.replace(needle, replacement, 1), encoding="utf-8")
        neg = subprocess.run(
            base_cmd + ["check", str(entry)],
            cwd=str(TERSUS_DIR),
            capture_output=True,
            text=True,
        )
        combined = (neg.stdout + neg.stderr).strip()
        if neg.returncode == 0 or "Could not prove: wCross.hasLo === true" not in combined:
            print("FAIL: negative control 1 did not fail as expected:", file=sys.stderr)
            print(combined, file=sys.stderr)
            return 1

        print("VALIDATION_D4C_CAPTURES_JOINS_OK")
        print(f"NEG_CTRL1: {combined}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
