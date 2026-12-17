from pathlib import Path
import unittest

from research.quick_library.steer_standby_tap_bound.quick_library_steer_standby_tap_bound import definitions, generate, verify


class Bound(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.trees = generate()

    def test_certificate(self):
        self.assertEqual(verify(self.trees), 33)
        lean = Path(__file__).resolve().parents[1]/"Rule30"/"QuickLibrarySteerStandbyTapBoundRanks.lean"
        ranks = [s for s in lean.read_text().splitlines() if " : Tree := decode " in s]
        self.assertEqual(definitions(self.trees), ranks)

    def test_bad_ranks(self):
        for index, value in [(0, 0), (1, 0), (2, 1023)]:
            altered = self.trees.copy()
            altered[index] = value
            with self.assertRaises(ValueError):
                verify(altered)
