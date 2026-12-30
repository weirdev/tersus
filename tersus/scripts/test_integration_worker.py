"""Exercise the native runner's integration protocol with the real manifest."""

import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import integration_worker as worker
import run_integration as runner


class IntegrationWorkerTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix='integration worker ')
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        scripts = self.root / 'scripts'
        scripts.mkdir()
        shutil.copyfile(runner.__file__, scripts / 'run_integration.py')
        self.script = scripts / 'integration_worker.py'
        shutil.copyfile(worker.__file__, self.script)
        self.compiler = self.root / 'fake compiler; exit 1'
        self.compiler.write_text(r'''#!/usr/bin/env python3
import json, os, sys
with open('calls', 'a') as log:
    print(json.dumps([sys.argv[1:], os.environ['TERSUS_VAL_WORKERS']]), file=log)
if 'run' in sys.argv:
    if 'tests/integration/os_threads.tersus' in sys.argv:
        sys.stderr.buffer.write(b'x' * 200000 + b'\xff\x00diagnostic\n')
        print('10')
    elif 'tests/integration/native_interfaces.tersus' in sys.argv:
        sys.exit(9)
    elif 'tests/integration/async_fs_freestanding.tersus' in sys.argv:
        print('ASYNC_FS_FREESTANDING_OK\n0')
    else:
        print('0')
''')
        self.compiler.chmod(0o755)
        self.calls = self.root / 'calls'
        # Only the isolated replica may simulate a top-level worker. The real
        # manifest process keeps its recursion guard, including inside --all.
        guard = patch.dict(os.environ, TERSUS_INTEGRATION_WORKER_ACTIVE='')
        guard.start()
        self.addCleanup(guard.stop)

    def cli(self, data=b'', mode='--batch', compiler=None, **env):
        return subprocess.run([sys.executable, self.script, compiler or self.compiler, mode],
                              cwd=self.root.parent, input=data, capture_output=True, timeout=10,
                              env=dict(os.environ, PYTHONOPTIMIZE='1', **env))

    def batch(self, *ids):
        result = self.cli(b''.join(key + b'\n' for key in ids))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stderr, b'')
        stream = io.BytesIO(result.stdout)
        records = []
        for key in ids:
            header = stream.readline()
            self.assertRegex(header, rb'^[PF] [0-9]+ [0-9]+\n\Z')
            status, _, size = header.split()
            self.assertEqual(stream.readline(), key + b'\n')
            detail = stream.read(int(size))
            self.assertEqual(len(detail), int(size))
            records.append((status, detail))
        self.assertEqual(stream.read(), b'')
        return records

    def test_list_is_exact_unique_and_never_executes(self):
        keys = [f'integration::{s.name}\n'.encode() for b in runner.manifest(str(self.compiler))
                for lane in b.lanes for s in lane.suites]
        self.assertEqual(len(keys), len(set(keys)))
        result = self.cli(mode='--list')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, b''.join(keys))
        self.assertFalse(self.calls.exists())

    def test_duplicate_manifest_id_is_an_error(self):
        bucket = runner.manifest(str(self.compiler))[0]
        with patch.object(runner, 'manifest', return_value=[bucket, bucket]):
            with self.assertRaisesRegex(ValueError, 'duplicate'):
                worker.suite_names(str(self.compiler))

    def test_reject_bad_batches_before_execution(self):
        valid = b'integration::os_threads:fast\n'
        for data in (b'', b'\n', valid + b'\n', valid + b'integration::unknown\n',
                     b'integration::os_threads\n', b'os_threads:fast\n', b'\xff\n',
                     valid.replace(b'\n', b'\r\n'), valid * (worker.MAX_BATCH_BYTES // len(valid) + 1)):
            with self.subTest(data=data[:50]):
                result = self.cli(data)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, b'')
                self.assertTrue(result.stderr)
        self.assertFalse(self.calls.exists())

    def test_setup_errors_are_not_suite_failures(self):
        for options in ({'compiler': 'relative'}, {'compiler': self.root / 'missing'},
                        {'mode': '--bat'}, {'TERSUS_INTEGRATION_WORKER_ACTIVE': '1'}):
            with self.subTest(options=options):
                result = self.cli(b'integration::os_threads:fast\n', **options)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, b'')
        self.assertFalse(self.calls.exists())

    def test_order_repeats_binary_tail_and_both_result_contracts(self):
        fast = b'integration::env_time_freestanding:fast'
        first, bad_line, bad_exit, last = self.batch(
            fast, b'integration::os_threads:checked', b'integration::native_interfaces:fast', fast)
        self.assertEqual(first, (b'P', b''))
        self.assertEqual(last, first)
        self.assertEqual(bad_line[0], b'F')
        self.assertEqual(len(bad_line[1]), worker.MAX_DETAIL_BYTES)
        self.assertIn(b'\xff\x00diagnostic\n', bad_line[1])
        self.assertIn(b'Expected final stdout line', bad_line[1])
        self.assertEqual(bad_exit[0], b'F')
        self.assertIn(b'status 9', bad_exit[1])
        calls = [json.loads(line) for line in self.calls.read_text().splitlines()]
        self.assertEqual(calls[::2], [[['check', 'examples/hello.tersus'], '4']] * 4)
        self.assertEqual(calls[1], [['run', 'tests/integration/env_time_freestanding.tersus',
                                     'one', 'two'], '2'])
        self.assertEqual(calls[-1], calls[1])

    def test_flushes_before_starting_next_suite(self):
        key = b'integration::worker_wire\n'
        raw = io.BytesIO()
        seen = []

        def run_suite(compiler, name):
            seen.append(raw.getvalue())
            return 'P', 7, b''

        with patch.object(sys, 'argv', [str(self.script), str(self.compiler), '--batch']), \
                patch.object(sys, 'stdin', io.TextIOWrapper(io.BytesIO(key * 2))), \
                patch.object(sys, 'stdout', io.TextIOWrapper(io.BufferedWriter(raw))), \
                patch.object(worker, 'run_suite', run_suite):
            worker.main()
            self.assertEqual(seen, [b'', b'P 7 0\n' + key])
            self.assertEqual(raw.getvalue(), (b'P 7 0\n' + key) * 2)

    def test_marker_is_required_even_with_zero_return(self):
        missing, present = self.batch(b'integration::positioned_io_freestanding:checked',
                                      b'integration::async_fs_freestanding:checked')
        self.assertEqual(missing[0], b'F')
        self.assertIn(b"Expected stdout to be exactly 'POSITIONED_IO_OK' followed by 0", missing[1])
        self.assertEqual(present, (b'P', b''))

    def test_proof_warmup_assertions_and_lane_environments(self):
        fixtures = self.root / 'tests/integration'
        fixtures.mkdir(parents=True)
        (fixtures / 'proof_helper.py').write_text('''import os, sys
if not __debug__ or 'PYTHONOPTIMIZE' in os.environ:
    sys.exit(1)
assert os.environ['TERSUS_VAL_WORKERS'] == '1'
assert os.environ['TERSUS_BIN'] == sys.argv[1]
assert os.environ['TERSUS_ROOT'] == os.getcwd()
assert os.environ['TERSUS_INTEGRATION_WORKER_ACTIVE'] == '1'
''')
        (fixtures / 'profile_entry.py').write_text('''import os
assert os.environ['TERSUS_VAL_WORKERS'] == '2'
assert os.environ['TERSUS_THINLTO_JOBS'] == '2'
''')
        self.assertEqual(self.batch(b'integration::proof_helper', b'integration::profile_entry'),
                         [(b'P', b''), (b'P', b'')])
        calls = [json.loads(line) for line in self.calls.read_text().splitlines()]
        self.assertEqual([(args[0], workers) for args, workers in calls],
                         [('check', '4'), ('proof', '4'), ('check', '4')])


if __name__ == '__main__':
    unittest.main()
