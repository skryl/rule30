"""Raw count, serial control and later payload on one ordinary orbit."""

import unittest

from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract_epoch as epoch
from research.general.grid_revisit.grid_revisit_phase_fork_xor import operand
from research.general.lamp_stop.borrow_script import Op, Sub
from research.general.orbits.orbits import EXE


class Epoch(unittest.TestCase):
    def test_distinct_inputs_and_blank_east(self):
        jobs = (Op(5, 0),)
        n, r = 2, 1
        d = epoch.start(n)+8
        offset = epoch.shift(n, d)
        x = epoch.install("01", "11", 0, r, jobs)
        y = epoch.install("10", "00", 1, r, jobs)
        self.assertEqual((x.start, x.data[:14]), (y.start, y.data[:14]))
        self.assertEqual(x.start+len(x.data), epoch.wall(n, r)-offset)
        self.assertEqual(x.right, "0")
        for i, bit in enumerate("01111"):
            j = (0, 1, 11, 12, 22)[i]
            self.assertEqual((x[operand(j)-offset], y[operand(j)-offset]),
                             (int(bit), 1-int(bit)))
        with self.assertRaises(ValueError):
            epoch.install("", "", 1, -1, ())

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_count_and_payload(self):
        for a, b, r, c in [("", "", 0, 0), ("10", "10", 0, 1), ("10", "01", 0, 0),
                           ("1", "0", 1, 1)]:
            expected = tuple(int(x == y) for x, y in zip(a, b))
            k = 135*r+len(a)-sum(expected)
            z = epoch.replay(a, b, c, r)
            self.assertEqual(z.comparisons, expected)
            self.assertEqual(z.remaining, (1,)*k+(0,))
            self.assertEqual(z.states, (int(k > 0),))
            self.assertEqual(z.payload, c)
            self.assertIsNone(z.reports)

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_two_consequences(self):
        jobs = (Op(5, 0), Sub("000"), Op(7, 1))
        for a, b in [("1", "0"), ("0", "0")]:
            for flip in (False, True):
                t = epoch.replay(a, b, 1, jobs=jobs, flip=flip)
                g = int(a != b)
                h = g ^ flip
                self.assertEqual(t.states, (g, 1-h, 1-h, h))
                self.assertEqual(t.remaining, (g, int(flip)) if g else (0,))
                self.assertEqual(t.payload, 1-flip)


if __name__ == "__main__":
    unittest.main()
