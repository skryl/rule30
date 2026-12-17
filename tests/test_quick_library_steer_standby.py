from itertools import product
import unittest

from research.quick_library.steer_standby.quick_library_steer_standby import replay


class Standby(unittest.TestCase):
    def test_all_combinations(self):
        for a, b in product(range(8), repeat=2):
            _, event, heard = replay([0, a, b], "1001101101")
            self.assertEqual(event is not None, bool(a or b))
            self.assertEqual(heard is not None, bool(a or b))

    def test_dates(self):
        for mask, want in [(1, 3), (2, 19), (4, 19), (7, 3)]:
            self.assertEqual(replay([0]*30+[mask])[2], 540+want)
        self.assertIsNone(replay([0]*100)[2])

    def test_python(self):
        self.assertEqual(replay([0, 4, 7], "1111000", "python")[1:], ((27, 3), 37))
        with self.assertRaises(ValueError):
            replay([9])
