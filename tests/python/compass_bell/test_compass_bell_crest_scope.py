"""Finite backward reads, including silent, short and late windows."""
import random
import unittest

from research.compass_bell.crest_scope import compass_bell_crest_scope as s
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import words


class ScopeTest(unittest.TestCase):
    def test_sweep(self):
        rng = random.Random(600)
        for n in range(5, 128):
            x = rng.getrandbits(n+1)
            expected = None
            if x >> (n-4) in (10, 21):
                y = 0
                for j in range(n, 0, -1):
                    bit = (x >> j & 1) ^ int(bool((y >> j) & 3))
                    y |= bit << (j-1)
                expected = y & ((1 << (n-4))-1)
            self.assertEqual(s.sweep(x, n), expected)

    def test_initial(self):
        for w in words(5):
            row = s.board(w)
            self.assertEqual((len(row.data), row.right), (694+287*len(w), "10"))
            r = s.radius(len(w), 0)
            _, (view,) = sample(row, [(0, -r, 2*r+1)], "python")
            self.assertEqual(s.recover(view), (w, 0))
            self.assertIsNone(s.recover(view[1:-1]))

    def test_contacts(self):
        live = s.replay("000000010", 2, "python")
        self.assertEqual((live.sign, live.alarm), (583, 612))
        self.assertEqual(live.recovered, ("000000010", 2))
        quiet = s.replay("", 3, "python")
        self.assertIsNone(quiet.sign)
        self.assertIsNone(quiet.alarm)
        self.assertEqual(quiet.recovered, ("", 3))
        self.assertEqual(s.replay("101", 1, "python").recovered, ("101", 1))

    def test_bounds(self):
        with self.assertRaises(ValueError):
            s.recover("00")
        with self.assertRaises(ValueError):
            s.replay("01", 1, "python")
        with self.assertRaises(ValueError):
            s.replay("", -1)


if __name__ == "__main__":
    unittest.main()
