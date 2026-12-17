import unittest
from itertools import product

from research.coupler.fit.coupler_fit import fit, triple
from research.coupler.trail.coupler_trail import prepared
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import load


class FitTests(unittest.TestCase):
    def test_first(self):
        for n in range(9):
            for bits in product("01", repeat=n):
                y = fit("".join(bits))
                self.assertEqual(y.earliest, 33*y.depth+2)
                self.assertEqual(y.delivered, 1-((25*y.age+2) % 33) % 2)
                self.assertGreaterEqual(y.earliest, 1 << 383)
                self.assertLess(y.earliest-y.eligible_gap, 1 << 383)

    def test_matching(self):
        for n in range(4):
            for bits in product("01", repeat=n+2):
                for r in (0, 7):
                    extension = ((1 << (30*n+107+10*r))-(1 << (30*n+100))-28)//66
                    tape, d = prepared("".join(bits), extension)
                    y = fit(tape, r)
                    self.assertEqual(y.depth, d)
                    self.assertEqual(y.delivered, int(bits[0] == bits[1]))

    def test_collision(self):
        for n in (0, 1, 16):
            j = 3*(25*n+26)
            for r in range(33):
                for floor in (0, 17, 1 << (2*j), 15 << (j-3)):
                    a, b, c = triple(n, j, floor, r)
                    self.assertTrue(a == b or b == c)

    def test_not_general(self):
        self.assertEqual(fit(load("00")).delivered, 1)
        self.assertEqual(fit(load("11")).delivered, 1)


if __name__ == "__main__":
    unittest.main()
