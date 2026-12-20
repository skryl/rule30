"""Prefix parity selects one of two real next handoff markers forever."""

import unittest

from research.general.grid_revisit import grid_revisit_phase_delay_rank as rank
from research.general.orbits.orbits import EXE


class Stock(unittest.TestCase):
    def test_tails(self):
        x = rank.install("1", "1", "0")
        y = rank.install("01", "01", "10")
        self.assertEqual((x.left, x.right), (y.left, y.right))
        self.assertEqual((len(x.left), len(x.right)), (210018, 1246))
        self.assertEqual(len(y.data)-len(x.data), 113386)
        with self.assertRaises(ValueError):
            rank.install("1", "0", "00")
        with self.assertRaises(ValueError):
            rank.replay("1", "1", "1", count=0)


@unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
class Orbit(unittest.TestCase):
    def check(self, report, t, bit, *, flip=False, count=2):
        self.assertEqual(len(report.legs), count)
        for n, leg in enumerate(report.legs):
            self.assertEqual((leg.tick, leg.site), (t+9260*n, -175-3094*n))
            self.assertEqual(leg.report, rank.MARKS[bit ^ (n%2) ^ (flip and n > 0)])
            d = bit ^ (n%2) ^ flip
            self.assertEqual(leg.early, ("01000000100101101", rank.MARKS[0])[d])
            self.assertEqual(leg.late, (rank.MARKS[1], "10001100010001100")[d])
            self.assertEqual(leg.return_bit, str(d))

    def test_payload(self):
        self.check(rank.replay("01", "01", "00"), 398348, 1)
        self.check(rank.replay("01", "01", "10"), 385994, 0)

    def test_later_marker(self):
        # A successful first zero does not suppress later one markers.
        x = rank.install("01", "01", "10")
        self.assertEqual(rank.first(x, rank.MARKS[1], 466961, site=-175)[1], 466961)

    def test_first_and_edit(self):
        for flip in (False, True):
            self.check(rank.replay("1", "1", "1", count=5, flip=flip),
                       3020, 1, count=5, flip=flip)

    def test_silent(self):
        self.assertFalse(rank.replay("1", "0", "1").legs)


if __name__ == "__main__":
    unittest.main()
