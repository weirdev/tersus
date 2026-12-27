"""Run with python3 -B scripts/testing/test_ir_coverage.py from tersus/."""
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import ir_coverage as cov


class CoverageTest(unittest.TestCase):
    def test_bad_measurements_are_not_zero_coverage(self):
        functions = {'fn.a': ['entry', 'bb0']}
        for data in (b'', b'\0\0', b'\0\1', b'\1\2', b'\1'):
            with self.subTest(data=data), self.assertRaises(ValueError):
                cov.report(functions, data)
        with self.assertRaises(ValueError):
            cov.instrument(['define i64 @main() {\n', 'entry:\n'], io.StringIO())

    def test_runner_times_are_not_test_results(self):
        result = b'[GROUP] foo.tests 1 passed, 0 failed (1s)\nSummary: 1 passed, 0 failed (1s)\n'
        self.assertEqual(cov.test_output(result), cov.test_output(result.replace(b'(1s)', b'(23s)')))
        self.assertNotEqual(cov.test_output(result), cov.test_output(result.replace(b'foo', b'bar')))
        with self.assertRaises(ValueError):
            cov.test_output(b'Summary: 0 passed, 0 failed (1s)\n')

    def test_opposite_paths_and_threshold(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / 'branch.tersus'
            source.write_text('''import std::env { argCount };
@noinline
fn withArg() -> Int { writeByte(65u8); return 1; };
@noinline
fn withoutArg() -> Int { writeByte(66u8); return 2; };
if argCount() = 0 { return withoutArg(); };
return withArg();
''')
            for args, threshold in [([], '0'), (['x'], '100')]:
                proc = subprocess.run([sys.executable, cov.__file__, '--program', source,
                                       '--min-block-percent', threshold, '--', *args],
                                      capture_output=True, timeout=900)
                self.assertEqual(proc.returncode, int(bool(args)), proc.stderr)
                report = json.loads(proc.stdout)
                if args:
                    self.assertIn(b'block coverage below', proc.stderr)
                for fn, called in [('fn.withArg', bool(args)), ('fn.withoutArg', not args)]:
                    row = report['symbols'][fn]
                    self.assertEqual(row['called'], called)
                    self.assertGreater(row['blocks'], 0)
                    self.assertEqual(len(row['missed']) < row['blocks'], called)
                self.assertGreater(report['blocks_hit'], 0)
                self.assertLess(report['blocks_hit'], report['blocks_total'])


if __name__ == '__main__':
    unittest.main()
