from itertools import product
import unittest

from research.compass_bell.seven_revise.compass_bell_aperture_seven_revise import replay


class LongIntervention(unittest.TestCase):
    def test_natural(self):
        reports = [replay(14, a, b) for a, b in product(range(2), repeat=2)]
        self.assertEqual([r.first for _, r in reports], [2086, 2149, 2989, 3570])
        for x, y in reports:
            self.assertLess(x.first, y.first)
            self.assertEqual(y.pair, "11")

    def test_suppress(self):
        for a, b in product(range(2), repeat=2):
            x, y = replay(14, a, b, 7)
            self.assertEqual(x.first, None if a and b else 1755)
            self.assertIsNone(y.first)

    def test_request(self):
        for a, b in product(range(2), repeat=2):
            x, y = replay(20, a, b, 8)
            self.assertEqual(x.first, 2175 if a and b else None)
            self.assertEqual(y.first, 2175)


if __name__ == "__main__":
    unittest.main()
