"""Exercise the developer-side JSONL converter without a compiler or test runner."""

import json
from pathlib import Path
import subprocess
import sys
import unittest


SCRIPT = Path(__file__).resolve().parents[2] / "scripts" / "test_weights.py"


def record(name="suite::case", ms=42, status="pass"):
    return json.dumps(
        dict(name=name, status=status, elapsedMs=ms, detail="", rerun="")
    ) + "\n"


def convert(text):
    return subprocess.run(
        [sys.executable, SCRIPT], input=text, encoding="utf-8", capture_output=True
    )


class WeightsTest(unittest.TestCase):
    def test_sorted_repeats_and_escaped_names(self):
        run = convert(
            record("z", 0) + record("a\t雪", 2) + record("z", 10, "skip")
            + record("a\t雪", 3, "fail") + record("ignored", 0, "skip")
        )
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(run.stdout, "3\ta\t雪\n0\tz\n")

    def test_malformed_input_never_prints_partial_weights(self):
        for bad in [
            "not json", "{}", "[]", record(""), record("a\nb"), record("a\rb"),
            record(ms=-1), record(ms=2**63), record(ms=True), record(ms=0.5),
            record(status="unknown"),
        ]:
            with self.subTest(bad=bad):
                run = convert(record() + bad)
                self.assertNotEqual(run.returncode, 0)
                self.assertEqual(run.stdout, "")
                self.assertIn("stdin:2:", run.stderr)


if __name__ == "__main__":
    unittest.main()
