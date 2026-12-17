import itertools
import unittest

from research.drum.east_roll.drum_east_roll import install, replay


class DrumEastRollTests(unittest.TestCase):
    def test_live(self):
        for a, b in itertools.product(range(2), repeat=2):
            row = install(a, b, 4)
            self.assertEqual((row[209], row[219]), (a, b))
            _, seen, _, flips = replay(a, b, 4)
            self.assertEqual(seen, f"{a}{b}"*2)
            self.assertEqual(flips, 0)

    def test_write(self):
        for a, b in itertools.product(range(2), repeat=2):
            w = f"{1-a}{1-b}"
            _, seen, end, flips = replay(a, b, 4, w, right="1001")
            self.assertEqual(seen, f"{a}{b}"+w)
            self.assertEqual(flips, 2)
            self.assertEqual(end[-1], (1-a, 1-b))

    def test_backend(self):
        self.assertEqual(replay(0, 1, 2, "1")[1:], replay(0, 1, 2, "1", "python")[1:])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay(0, 2)
        with self.assertRaises(ValueError):
            replay(1, 1, 1, "01")
