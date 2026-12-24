"""Check all short probe orders and a full four-input physical replay."""

from itertools import product
import unittest

from research.coupler.stripe_select import coupler_stripe_rise_seek as seek
from research.coupler.stripe_select.coupler_stripe_rise_relay import Setup
from research.general.orbits.orbits import EXE, cone


def pairs(d, trail="11"):
    k = (d+1)//2
    return ["11"]*k+(["00"] if d % 2 else ["01"])+[trail]*(24-k)


class Seek(unittest.TestCase):
    def test_decoder(self):
        for a, b, trail in product(range(15, 45), range(15, 45), ("00", "01", "10", "11")):
            k, side, result, signal = seek.decode(pairs(a), pairs(b, trail))
            self.assertEqual(2*k-side, a)
            self.assertEqual(result, "first" if a > b else "second" if a < b else "tie")
            self.assertEqual(signal, a == b+1)

    def test_guard(self):
        g = Setup(2, 19, 1)
        for u, z in product(range(2), repeat=2):
            row = seek.mount(g, 24, u, z, "10110")
            self.assertEqual(cone(row, -29, -18), f"101101000{z}{u}")
            self.assertEqual(cone(row, 0, 1), "0")

    def test_invalid(self):
        g = Setup(2, 19, 1)
        with self.assertRaises(ValueError):
            seek.mount(g, 20, 1, 0, "")
        with self.assertRaises(ValueError):
            seek.mount(g, 24, 0, 1, "101x")
        with self.assertRaises(ValueError):
            seek.decode(["11"]*16, pairs(19))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast")
    def test_all_inputs(self):
        _, g, guard, runs = seek.verify(2, data="0110110010")
        self.assertEqual((g.depth, guard), (19, 24))
        self.assertEqual([row[2].signal for row in runs], [False, False, True, False])
        self.assertEqual(runs[2][2].contact, 31457289)
        self.assertEqual(runs[1][3].comparison, "tie")
