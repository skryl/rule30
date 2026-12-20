"""A computed bit persists with one-cell causal tests at later returns."""

from itertools import product
import unittest

from research import REPO_ROOT
from research.general.orbits.orbits import EXE
from research.hidden_tile.follow.hidden_tile_follow_register import (
    background, install, position, replay,
)
from research.hidden_tile.follow.hidden_tile_follow_tap import lean


class Tap(unittest.TestCase):
    def test_certificates(self):
        source = REPO_ROOT/"Rule30/HiddenFollowPhaseTapCheck.lean"
        self.assertEqual(lean(), source.read_text())

    def test_common_background(self):
        self.assertEqual(len(background()), 40596)
        for a, b, c in product(range(2), repeat=3):
            row = install(a, b, c)
            self.assertEqual((row.start, len(row.data)), (-1737, 1781))
            self.assertEqual((row.left, row.right), (background(), "0"))
            self.assertEqual((row[13], row[-133], row[-400]), (a, b, c))

    def test_unmodified_orbits(self):
        for a, b, c in product(range(2), repeat=3):
            d = a | b
            e = d & c
            for backend in ("auto", "packed"):
                self.assertEqual(replay(a, b, c, 5, backend=backend)[1:], ((d, e), (1-e,)*5))

    def test_diagnostic_rewrites(self):
        for flips in ((0,), (1,), (2,), (0, 1, 4)):
            for c in (0, 1):
                expected = tuple((1-c) ^ (sum(k < n for k in flips) % 2) for n in range(6))
                for backend in ("auto", "packed"):
                    self.assertEqual(replay(1, 0, c, 6, flips=flips, backend=backend)[2], expected)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_past_three_periods(self):
        self.assertLess(position(55)[1]-position(55)[0], -1737-3*40596)
        self.assertEqual(replay(0, 1, 1, 56, flips=(18, 40))[2], (0,)*19+(1,)*22+(0,)*15)


if __name__ == "__main__":
    unittest.main()
