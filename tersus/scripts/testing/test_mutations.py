"""Check that infrastructure failures cannot pass as detected faults."""
import io
from contextlib import redirect_stderr
import unittest

from mutations import ROOT, TARGETS, Result, classify, edit, main, select_targets


class MutationTest(unittest.TestCase):
    def test_each_edit_applies_once_to_current_source(self):
        for target in TARGETS:
            root = ROOT if target.package == 'compiler' else ROOT / 'lib'
            text = (root / target.package / target.module).read_text()
            for mutation in target.mutations:
                with self.subTest(name=mutation.name):
                    self.assertNotEqual(edit(text, mutation), text)
                    for bad in ('', text + text):
                        with self.assertRaises(ValueError):
                            edit(bad, mutation)

    def test_controls_survivors_and_specific_kills(self):
        for target in TARGETS:
            expected = {p: result for p, (_, result) in target.probes.items()}
            self.assertEqual(classify(target, None, expected), 'BASELINE')
            for mutation in target.mutations:
                if mutation.kill:
                    name, result = mutation.kill
                    self.assertEqual(classify(target, mutation, expected), 'SURVIVED')
                    self.assertEqual(classify(target, mutation, expected | {name: result}), 'KILLED')
                else:
                    self.assertEqual(classify(target, mutation, expected), 'CONTROL')
            for mutation in (None, *target.mutations):
                for bad in (Result(b'', -9), Result(b'', 1, b'unrelated failure'), Result(b'bad wire')):
                    with self.assertRaises(ValueError):
                        classify(target, mutation, expected | {next(iter(expected)): bad})

    def test_target_selection_and_cli_conflicts(self):
        self.assertEqual([t.entry for t in select_targets('cli_flags')], ['tests/developer/cli_flags.tersus'])
        self.assertEqual([t.package for t in select_targets('compiler')], ['compiler', 'parser'])
        self.assertEqual([t.package for t in select_targets('validator')], ['validation'])
        self.assertEqual(len(select_targets('all')), len(TARGETS))
        with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as ctx:
            main(['--run', 'compiler', '--baseline', 'cli_flags'])
        self.assertEqual(ctx.exception.code, 2)


if __name__ == '__main__':
    unittest.main()
