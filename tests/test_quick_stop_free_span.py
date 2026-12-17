import unittest

from research.general.orbits.orbits import EXE
from research.quick_stop.free_span.quick_stop_free_span import LIMIT, check, compile_many


class SpanTests(unittest.TestCase):
    def test_rejected(self):
        for values in ([], [-1], [0, LIMIT+1]):
            with self.assertRaises(ValueError):
                list(compile_many(values))

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_all_lengths(self):
        inputs = dict(compile_many(range(LIMIT+1)))
        fixed = dict(compile_many(range(LIMIT+1), uniform=True))
        self.assertEqual(len(set(fixed.values())), LIMIT+1)
        for n in range(LIMIT+1):
            self.assertEqual(len(inputs[n]), 11*n+5)
            self.assertEqual(len(fixed[n]), 11071)
            self.assertTrue(fixed[n].startswith(inputs[n]))

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_timing(self):
        for index, bits in compile_many([0, 1, 2, 125, 503, 755, 1006]):
            report = check(index, bits)
            self.assertEqual(report.warning, 11*index+5)
            self.assertEqual(report.first, 11*index+32)
