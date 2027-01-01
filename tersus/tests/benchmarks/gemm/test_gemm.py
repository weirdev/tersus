"""CI: test the inspector on fixed IR, and real generated code against the oracle."""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from bench import audit, build_tersus, require_affinity
from inspect_loop import inspect_loops


VECTOR = '''  %ins = insertelement <4 x double> poison, double %x, i64 0
  %xs = shufflevector <4 x double> %ins, <4 x double> poison, <4 x i32> zeroinitializer
  %y = load <4 x double>, ptr %bp
  %old = load <4 x double>, ptr %c
  %prod = fmul <4 x double> %xs, %y
  %sum = fadd <4 x double> %old, %prod
  store <4 x double> %sum, ptr %c'''
SCALAR = '''  %y = load double, ptr %bp
  %old = load double, ptr %c
  %prod = fmul double %x, %y
  %sum = fadd double %old, %prod
  store double %sum, ptr %c'''


def fixture(update=VECTOR, selector='br label %pre', guard='br label %body', fallback='br label %exit'):
    return f'''define void @fn.gemm(ptr %a, ptr %b, ptr %c, i64 %n) {{
entry:
  {selector}
pre:
  br label %kk
kk:
  %k = phi i64 [ 0, %pre ], [ %next, %step ]
  %ap = getelementptr double, ptr %a, i64 %k
  %x = load double, ptr %ap
  %offset = mul i64 %k, %n
  %bp = getelementptr double, ptr %b, i64 %offset
  {guard}
body:
{update}
  br label %step
step:
  %next = add nuw i64 %k, 1
  %end = icmp eq i64 %next, 32
  br i1 %end, label %exit, label %kk
fallback:
  {fallback}
exit:
  ret void
}}
'''


class InspectorTest(unittest.TestCase):
    def test_tile_update(self):
        self.assertTrue(inspect_loops(fixture())[0]['fast'])

    def test_unrelated_arithmetic(self):
        for unrelated in (fixture().replace('@fn.gemm', '@fn.unrelated'),
                          fixture(VECTOR.replace('%xs, %y', '%old, %y')),
                          fixture(VECTOR.replace('%sum, ptr %c', '%sum, ptr %b'))):
            with self.assertRaises(ValueError):
                inspect_loops(unrelated)

    def test_alias_versioning_before_preheader(self):
        for check in ('%alias = icmp ult ptr %b, %c',
                      '%p = ptrtoint ptr %b to i64\n  %q = ptrtoint ptr %c to i64\n'
                      '  %d = sub i64 %p, %q\n  %alias = icmp ult i64 %d, 256'):
            ir = fixture(selector=check + '\n  br i1 %alias, label %fallback, label %pre')
            loop, = inspect_loops(ir)
            self.assertEqual(loop['overlap_checks'], ['entry'])
            self.assertFalse(loop['fast'])

    def test_inner_guard(self):
        ir = fixture(guard='%bad = icmp uge i64 %k, %n\n  br i1 %bad, label %exit, label %body')
        loop, = inspect_loops(ir)
        self.assertEqual(loop['extra_branches'], ['kk'])
        self.assertFalse(loop['fast'])

    def test_scalar_only(self):
        loop, = inspect_loops(fixture(SCALAR))
        self.assertFalse(loop['packed'])
        self.assertFalse(loop['fast'])

    def test_precheck_with_guarded_fallback(self):
        ir = fixture(selector='%short = icmp ult i64 %n, 32\n  br i1 %short, label %fallback, label %pre',
                     fallback='''br label %slow
slow:
  %i = phi i64 [ 0, %fallback ], [ %inc, %more ]
  %bad = icmp uge i64 %i, %n
  br i1 %bad, label %exit, label %more
more:
  %sa = getelementptr double, ptr %a, i64 %i
  %sb = getelementptr double, ptr %b, i64 %i
  %sx = load double, ptr %sa
  %sy = load double, ptr %sb
  %sc = load double, ptr %c
  %sm = fmul double %sx, %sy
  %ss = fadd double %sm, %sc
  store double %ss, ptr %c
  %inc = add i64 %i, 1
  %done = icmp eq i64 %inc, 32
  br i1 %done, label %exit, label %slow''')
        loops = inspect_loops(ir)
        self.assertEqual({loop['header']: loop['fast'] for loop in loops}, {'kk': True, 'slow': False})

    def test_nested_vector_latch_and_constant_branch(self):
        update = '''  br label %vec
vec:
  %j = phi i64 [ 0, %body ], [ %inc, %vec ]
  %bj = getelementptr double, ptr %bp, i64 %j
  %cj = getelementptr double, ptr %c, i64 %j
''' + VECTOR.replace('ptr %bp', 'ptr %bj').replace('ptr %c', 'ptr %cj') + '''
  %inc = add nuw i64 %j, 4
  %done = icmp eq i64 %inc, 32
  br i1 %done, label %middle, label %vec
middle:
  br i1 true, label %continue, label %fallback
continue:'''
        loop, = inspect_loops(fixture(update))
        self.assertTrue(loop['fast'])

    def test_ignored_affinity(self):
        with patch('os.sched_getaffinity', return_value={0, 1}), self.assertRaises(SystemExit):
            require_affinity(0)


if __name__ == '__main__':
    compiler = Path(sys.argv.pop(1)).resolve()
    suite = unittest.main(exit=False)
    if not suite.result.wasSuccessful():
        raise SystemExit(1)
    with tempfile.TemporaryDirectory(prefix='tersus-gemm-smoke-') as directory:
        audit(build_tersus(compiler, Path(directory)))
