"""Run with python3 -B scripts/testing/test_ir_coverage.py from tersus/."""
import io
import json
import os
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

    def test_invalid_workloads_fail_before_compilation(self):
        source = str(cov.ROOT / 'examples/hello.tersus')
        for args in (['--program', '-'], ['--', 'check', '-'], ['--', 'llvm', '-'],
                     ['--', 'check', source, source], ['--', 'llvm'],
                     ['--stdin', source, '--', 'check', source],
                     ['--', 'test', '--shard', '0/16'], ['--', 'test', '--shard', '3/2'],
                     ['--', 'test', '--shard', '1/1000000000000'],
                     ['--', 'test', '--shard', 'a/b'], ['--', 'test', '--filter'],
                     ['--', 'test', '--filter', ''], ['--', 'test', '--filter', '--shard', '1/2'],
                     ['--', 'test', '--filter', 'one', '--filter', 'two'],
                     ['--', 'test', '--unknown'], ['--', 'test', source, source + '.missing'],
                     ['--', 'test', str(cov.ROOT / 'README.md')]):
            with self.subTest(args=args):
                proc = subprocess.run([sys.executable, cov.__file__, *args], input=b'return 42;',
                                      capture_output=True, timeout=10)
                self.assertEqual(proc.returncode, 2, proc.stderr)
                self.assertEqual(proc.stdout, b'')
                self.assertIn(b'error:', proc.stderr)

    def test_opposite_paths_and_threshold(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / 'branch.tersus'
            source.write_text('''import std::env { argCount };
@noinline
fn withArg() -> Int { writeByte(65u8); return 1; };
@noinline
fn withoutArg() -> Int { writeByte(66u8); return 2; };
@noinline
fn choose(n: Int) -> Int {
    if n = 0 { return withoutArg(); };
    return withArg();
};
return choose(argCount());
''')
            compiler = os.environ.get('TERSUS_BIN')
            compiler_args = ['--compiler', compiler] if compiler else []
            missed = []
            for args, threshold in [([], '0'), (['x'], '100')]:
                proc = subprocess.run([sys.executable, cov.__file__, *compiler_args, '--program', source,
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
                branch = report['symbols']['fn.choose']
                self.assertTrue(branch['called'])
                self.assertLess(len(branch['missed']), branch['blocks'])
                missed.append(set(branch['missed']))
                self.assertGreater(report['blocks_hit'], 0)
                self.assertLess(report['blocks_hit'], report['blocks_total'])
            self.assertTrue(missed[0] - missed[1], missed)
            self.assertTrue(missed[1] - missed[0], missed)


if __name__ == '__main__':
    unittest.main()
