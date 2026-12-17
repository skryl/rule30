"""Tests of [1010,000], including the optional physical first appendant."""

from itertools import product
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.penta_toll_east.strike_grid_order.penta_toll_east_strike_grid_order import U, V, UNIT, PERIOD, check, out, raw, script, slots


class StrikeGridOrder(unittest.TestCase):
    def test_order_matters(self):
        self.assertEqual(out(0, "00011"), V+U)
        self.assertEqual(out(0, "00110"), U+V)
        self.assertFalse(check("00011")[1])
        self.assertTrue(check("00110")[1])
        self.assertEqual(len(check("00110")[0]), 5+7+6)

    def test_all_inputs(self):
        for n in range(9):
            for word in map("".join, product("01", repeat=n)):
                display, reports = check(word)
                size = len(script(word))
                self.assertLessEqual(size, 85*n)
                if reports:
                    self.assertEqual(reports[0], UNIT*size+PERIOD)
                    self.assertLessEqual(len(reports), 7)
                    self.assertLessEqual(len(display), 85*n)
                else:
                    self.assertEqual("".join(b for _, b, _ in display[-30:]), "01"*15)
                self.assertEqual(tuple(z.instruction for z in slots("0"+word)),
                                 tuple(z.instruction for z in slots("1"+word)))

    def test_gate(self):
        self.assertTrue(check("00")[1])
        self.assertFalse(check("10")[1])
        self.assertFalse(tuple(slots("00"))[2].visible)
        self.assertEqual(tuple(slots("10"))[2].head, "1")
        with self.assertRaises(ValueError):
            check("0x")

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_optional_packet(self):
        low = raw("00")[1]
        high = raw("10")[1]
        self.assertEqual([z[1] for z in low], [z[1] for z in high])
        self.assertEqual([z[-1] for z in low], [50, 50])
        self.assertEqual([z[-1] for z in high], [78, 238])


if __name__ == "__main__":
    unittest.main()
