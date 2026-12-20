"""Hamming charges, independent inputs, and the moving predicate."""

from itertools import product
import unittest

from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract_distance as count
from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract_hold as hold
from research.general.grid_revisit.grid_revisit_phase_fork_xor import operand
from research.general.orbits.orbits import EXE


class Distance(unittest.TestCase):
    def test_balanced(self):
        for a, b, c in product(range(2), repeat=3):
            code = count.program(str(a), str(b), c)
            d, charge = 1, 0
            for bit in code:
                charge += 1-d
                d ^= int(bit)
            self.assertEqual((d, charge), (c, 1+8*(a ^ b)))
        with self.assertRaises(ValueError):
            count.program("0", "", 0)

    def test_layout(self):
        a, b = "0101", "0011"
        x = count.install(a, b, 1, 0, 48)
        y = count.install(b, a, 0, 1, 48)
        self.assertEqual((x.start, x.data[:48]), (y.start, y.data[:48]))
        for i in range(len(a)):
            self.assertEqual(x[operand(11*i)], int(a[i]))
            self.assertEqual(x[operand(11*i+1)], int(b[i]))
            self.assertEqual(x[operand(11*i+9)], 1-int(b[i]))
            self.assertEqual(x[operand(11*i+10)], 1-int(a[i]))
        self.assertEqual(x[operand(11*len(a))], 0)

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_moving_zero(self):
        for a, b, c, r in [("", "", 0, 0), ("10", "10", 1, 0), ("10", "10", 0, 1),
                           ("10", "11", 0, 0), ("10", "01", 1, 0), ("1111", "0000", 0, 0)]:
            y = count.replay(a, b, c, r)
            self.assertEqual(y.comparisons, tuple(int(x == z) for x, z in zip(a, b)))
            self.assertEqual(y.live[0], f"0{c}")
            self.assertEqual(y.count, 135*r+sum(x != z for x, z in zip(a, b)))
            if y.count:
                i = (y.count & -y.count).bit_length()-1
                self.assertEqual(y.change, (4, 6, 8)[i]//2+1)
            else:
                self.assertIsNone(y.change)

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_long_and_short_clocks(self):
        for c in (0, 1):
            self.assertEqual(hold.replay(1, c, 16).live,
                             count.replay("1", "1", c, 1, ticks=16).live)


if __name__ == "__main__":
    unittest.main()
