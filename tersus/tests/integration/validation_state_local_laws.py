#!/usr/bin/env python3
"""Run reachable legal controls and negative control for lib/validation/state.tersus local-binding laws,
and inspect the quantified sequence facts the encoder emits for sequence foralls."""
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

TERSUS_DIR = Path(__file__).resolve().parents[2]


def validator_builtin_tags() -> dict:
    """Wire tags of `ValidatorBuiltin`, read from `validatorBuiltinToTag` so that a reordered or
    renumbered enum cannot leave this test comparing against stale numbers."""
    src = (TERSUS_DIR / "lib" / "data" / "validator" / "validator.tersus").read_text(encoding="utf-8")
    enum_body = src.split("enum ValidatorBuiltin {", 1)[1].split("}", 1)[0]
    names = [re.sub(r"//.*", "", item).strip() for item in enum_body.split(",")]
    names = [n for n in names if n]
    to_tag = src.split("fn validatorBuiltinToTag(", 1)[1].split("\n};", 1)[0]
    tags = {m.group(1): int(m.group(2)) for m in re.finditer(r"ValidatorBuiltin::(\w+) => \{ return (\d+); \}", to_tag)}
    if sorted(tags) != sorted(names) or len(set(tags.values())) != len(tags):
        raise SystemExit(f"validatorBuiltinToTag does not map each ValidatorBuiltin to a distinct tag: {names} vs {tags}")
    return tags


BUILTIN_TAGS = validator_builtin_tags()
FORALL_EQ_RANGE = BUILTIN_TAGS["ForallEqRange"]
FORALL_EQ_CONST = BUILTIN_TAGS["ForallEqConst"]
ADD = BUILTIN_TAGS["Add"]

PAIR_PRE = "fn f(a: List<Int>, b: List<Int>, u: Int) -> Int [{ affirm size(a) = 8; affirm size(b) = 8; affirm forall j in %s: get(a, j) = get(b, j); }] [{ }] { affirm get(a, 3) = get(b, 3); return 0; };"
ROWS_PRE = "fn f(rows: List<List<Int>>, i: Int) -> Int [{ affirm i = 0; affirm size(rows) = 2; affirm forall %s: get(get(rows, %s), %s) = 7; }] [{ }] { affirm get(get(rows, 1), 1) = 7; return 0; };"

# (name, source of f, builtin tag, expected): for ForallEqRange the expected set of
# literal (lo, hi) ranges among f's stored facts, for ForallEqConst whether one is stored.
ENCODED_FACT_CASES = [
    ("unexcluded range", PAIR_PRE % "2..4", FORALL_EQ_RANGE, {(2, 4)}),
    ("literal exclusion above the range", PAIR_PRE % "2..4 where j != 7", FORALL_EQ_RANGE, {(2, 4)}),
    ("literal exclusion below the range", PAIR_PRE % "2..4 where j != 0", FORALL_EQ_RANGE, {(2, 4)}),
    ("literal exclusion inside the range", PAIR_PRE % "2..6 where j != 4", FORALL_EQ_RANGE, {(2, 4), (5, 6)}),
    ("literal exclusion past an empty range", PAIR_PRE % "5..3 where j != 7", FORALL_EQ_RANGE, {(5, 3)}),
    ("symbolic exclusion", PAIR_PRE % "2..6 where j != u", FORALL_EQ_RANGE, set()),
    ("receiver reading the bound index", ROWS_PRE % ("i in 0..2", "i", "i"), FORALL_EQ_CONST, False),
    ("receiver not reading the bound index", ROWS_PRE % ("j in 0..2", "i", "j"), FORALL_EQ_CONST, True),
]


def f_facts(report: dict) -> list:
    out = []
    for site in report.get("sites", []):
        if site.get("frame") == "f":
            facts = ((site.get("diagnostic") or {}).get("visit") or {}).get("stored_facts")
            if facts:
                out.append(facts)
    return out


def literal_value(facts: dict, term: int, seen: frozenset = frozenset()):
    for const in facts.get("constants", []):
        if const[0] == term:
            return const[2]
    if term in seen:
        return None
    for app in facts.get("applications", []):
        if app["term"] == term and app["builtin"] == ADD and len(app["arguments"]) == 2:
            x, y = (literal_value(facts, t, seen | {term}) for t in app["arguments"])
            if x is not None and y is not None:
                return x + y
    return None


def encoded(facts_list: list, builtin: int):
    found = set()
    present = False
    for facts in facts_list:
        for app in facts.get("applications", []):
            if app["builtin"] != builtin:
                continue
            present = True
            if builtin == FORALL_EQ_RANGE:
                lo, hi = (literal_value(facts, t) for t in app["arguments"][2:4])
                found.add((lo, hi))
    return found if builtin == FORALL_EQ_RANGE else present


def check_encoded_sequence_facts(base_cmd: list, td: Path) -> str:
    for name, fn_src, builtin, wanted in ENCODED_FACT_CASES:
        src = td / "encoded_fact.tersus"
        src.write_text(fn_src + "\nreturn 0;\n", encoding="utf-8")
        res = subprocess.run(base_cmd + ["proof", "explain", str(src), "--at", "1", "--function", "f", "--json"],
                             cwd=str(TERSUS_DIR), capture_output=True, text=True)
        if res.returncode != 0:
            return f"proof explain failed for {name}: {res.stdout}{res.stderr}"
        facts = f_facts(json.loads(res.stdout))
        if not facts:
            return f"no stored facts of f for {name}: {res.stdout}"
        got = encoded(facts, builtin)
        if got != wanted:
            return f"{name}: encoded builtin {builtin} facts {got}, expected {wanted}"
        print(f"ENCODED_FACTS: {name}: {got}")
    return ""


def main() -> int:
    if len(sys.argv) < 2:
        print(f"usage: {sys.argv[0]} <tersus-bin>", file=sys.stderr)
        return 2
    tersus_bin = str(Path(sys.argv[1]).resolve())
    val_src = TERSUS_DIR / "lib" / "validation"
    fixture = TERSUS_DIR / "tests" / "integration" / "validation_state_local_laws.tersus"

    with tempfile.TemporaryDirectory(prefix="tersus-val-state-laws-") as td:
        val_pkg = Path(td) / "validation"
        val_pkg.mkdir()
        # Symlink all lib/validation modules except driver.tersus, and run fixture as the entry program.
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

        res = subprocess.run(base_cmd + ["--freestanding-checked", "run", str(entry)], cwd=str(TERSUS_DIR), capture_output=True, text=True)
        if res.returncode != 0 or res.stdout.strip() != "0":
            print("FAIL: reachable legal control failed:", file=sys.stderr)
            print(res.stdout, file=sys.stderr)
            print(res.stderr, file=sys.stderr)
            return 1

        # Negative Control 1: falsify consequent under unchanged reachable antecedent.
        bad_src = fixture.read_text(encoding="utf-8")
        needle = "    // Replacement of key 2 preserves key 1\n    m = bindKeep3(m, 2, 250, 1, 1, 1);\n    affirm lookupLocal(m, 1) === ValueLookup::Found { term: 100 };"
        replacement = "    // Replacement of key 2 preserves key 1\n    m = bindKeep3(m, 2, 250, 1, 1, 1);\n    affirm lookupLocal(m, 1) === ValueLookup::Missing;"
        assert needle in bad_src
        entry.unlink()
        entry.write_text(bad_src.replace(needle, replacement, 1), encoding="utf-8")
        neg = subprocess.run(base_cmd + ["check", str(entry)], cwd=str(TERSUS_DIR), capture_output=True, text=True)
        combined = (neg.stdout + neg.stderr).strip()
        if neg.returncode == 0 or "Could not prove: lookupLocal(m, 1) === ValueLookup::Missing" not in combined:
            print("FAIL: negative control 1 did not fail as expected:", file=sys.stderr)
            print(combined, file=sys.stderr)
            return 1

        failure = check_encoded_sequence_facts(base_cmd, Path(td))
        if failure:
            print(f"FAIL: {failure}", file=sys.stderr)
            return 1

        print("VALIDATION_STATE_LOCAL_LAWS_OK")
        print(f"NEG_CTRL1: {combined}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
