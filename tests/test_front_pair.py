import unittest

from research.general.traveling_pair import front_pair


class TravelingPair(unittest.TestCase):
    def test_isolation_and_both_operators(self):
        front_pair.check()

    def test_nand_shift_at_fixed_sites(self):
        for x in (0, 1):
            for y in (0, 1):
                visits = list(front_pair.replay("NNNNN", x, y))
                for n, (t, site, c, a, b, u, v) in enumerate(visits):
                    self.assertEqual((t, site, c), (687+1560*n, -403*n, 0))
                    self.assertEqual((a, b), (x, y))
                    self.assertEqual((u, v), (1 - (x & y), x))
                    x, y = u, v
