"""Check the full arbitrary-word and paired readouts with forward Rule 30."""
from itertools import product
import unittest

from research.track.spool.lanes import arbitrary, place, trial, width
from research.track.spool.track_spool import X
from research.track.spool.window import ANCHOR, tick


class Lanes(unittest.TestCase):
    def test_arbitrary(self):
        for n in range(6):
            for bits in product("01", repeat=n):
                rows = list(trial("".join(bits)))
                self.assertEqual(len(rows), 4)
                self.assertEqual(rows[2][1][1], 4 if n % 2 == 0 else 0)
                self.assertEqual(len(rows[1][1][0]), 12*n + 24*bits.count("1"))

    def test_guard(self):
        for n in range(8):
            raw = "1" * n
            row = place(raw, fenced=True)
            for now in (0, 367, 375, 742, 750):
                self.assertEqual(width(row.run(now), now), n)
            self.assertEqual(arbitrary(row, 0, False), (X[1]*n, 4))

    def test_odd(self):
        word = "101100110"
        row = place(word, fenced=True)
        self.assertEqual(arbitrary(row.run(tick(1, True)), 1, True),
                         list(trial(word))[-1][1])

    def test_pairs(self):
        for n in range(5):
            for bits in product("01", repeat=n):
                rows = list(trial("".join(bits), duplicate=True))
                self.assertEqual(len(rows), 5)
                self.assertEqual(rows[-1][1][1], 4)
                self.assertEqual(rows[-1][1][0], "".join("".join(X)*8 if b == "1" else X[0]
                                                        for b in bits))

    def test_stationary(self):
        for s, first in (("01", 750), ("10", 18750)):
            row = place(s, fenced=False, horizon=first)
            self.assertFalse(row.run(first-1).alarm())
            self.assertTrue(row.run(first).alarm())

    def test_initial_edit_count(self):
        a = place("111", fenced=True)
        b = place("010", fenced=True)
        self.assertEqual((a.bits ^ b.bits).bit_count(), 4)
        self.assertEqual(a[ANCHOR - 2], 1)
        self.assertEqual(b[ANCHOR - 2], 0)


if __name__ == "__main__":
    unittest.main()
