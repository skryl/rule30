"""Positive inputs and two-bit carry on one ordinary Rule 30 orbit."""

from itertools import product
import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_west_eight_logic_two as two


class TwoTests(unittest.TestCase):
    def test_projection(self):
        sites = [i for group in two.SITES for i in group]
        self.assertEqual(len(set(sites)), 10)
        for data in product(range(2), repeat=5):
            word = two.word(*data, tail=37)
            self.assertEqual(word >> 512, 37)
            self.assertEqual(word & ((1 << 512)-1) & ~sum(1 << i for i in sites), two.BASE)
            for bit, group in zip(data, two.SITES):
                for i in group:
                    self.assertEqual((word >> i) & 1, bit)

    def test_both_carries(self):
        for x, u, v, g, h in product(range(2), repeat=5):
            _, regs, _ = two.run(x, u, v, g, h, 37, "python")
            total = u+v+(1-x)
            self.assertEqual(1-regs[2], total//2)
            self.assertEqual(1-regs[4], (total+2*g+2*h)//4)


if __name__ == "__main__":
    unittest.main()
