import itertools
import unittest

from research.general.traveling_nand import front


class TravelingFront(unittest.TestCase):
    def test_bank_and_fresh_cells(self):
        front.check()

    def test_untouched_stationary_targets(self):
        for gate, x, y in itertools.product(("nand", "imp"), range(2), range(2)):
            value = 1 - (x & y) if gate == "nand" else x | (1 - y)
            _, _, depths = front.replay(gate, x, y, 4)
            for n in range(4):
                t, site = 1990 + 390*n, -522 - 96*n
                self.assertGreater(min(k - depths[k] for k in range(t)), site)
                self.assertEqual(t - depths[t] == site, bool(value))
