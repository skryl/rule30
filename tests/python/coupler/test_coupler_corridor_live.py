import unittest
from itertools import product

from research.coupler.corridor_live.coupler_corridor_live import P, check


class CorridorLiveTests(unittest.TestCase):
    def test_exhaustive(self):
        for size in range(8):
            for bits in product("01", repeat=size):
                bounds = check("".join(bits))
                self.assertGreaterEqual(bounds.depth, bounds.third)
                self.assertEqual(bounds.commands, 11*size+1+4*bits.count("1"))

    def test_uniform(self):
        self.assertEqual(P, 1 << 74)
        a = check("010110"*4)
        b = check("000000"*4)
        self.assertEqual((a.depth, a.echoes), (b.depth, b.echoes))
        self.assertNotEqual(a.third, b.third)

    def test_small(self):
        self.assertEqual(check("").written, "")
        self.assertEqual(check("1").written, "01000")
        self.assertEqual(check("0").written, "0")


if __name__ == "__main__":
    unittest.main()
