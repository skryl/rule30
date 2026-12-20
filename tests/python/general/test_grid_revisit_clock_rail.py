"""Literal activation, online timing control, and an all-tick stationary search."""

import unittest
from itertools import product

from research.general.grid_revisit import grid_revisit_clock_rail as rail
from research.general.orbits.orbits import EXE


class ClockRail(unittest.TestCase):
    def test_idle(self):
        for word in rail.phases():
            cyclic = f"{word:0713b}"*2
            self.assertNotIn(rail.MARKER[-16:], cyclic)
        self.assertEqual(len(rail.MARKER), 557)

    def test_two_cells(self):
        for scale in (1, 2):
            stock = rail.install(0, 0, scale)
            s = 44254*scale+20
            self.assertTrue(all(stock[i] == stock[i+713] for i in range(s-1426, s+1426)))
            for a, b in product(range(2), repeat=2):
                row = rail.install(a, b, scale)
                self.assertEqual((row.left, row.right), (stock.left, stock.right))
                self.assertEqual((row.start, row.data), (s, f"{a}{b}"))

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_pulse(self):
        for a, b in product(range(2), repeat=2):
            normal = rail.replay(a, b)
            self.assertEqual(normal.conjunction, a & b)
            if not (a or b):
                self.assertIsNone(normal.first)
                continue
            edit = rail.replay(a, b, flip=True)
            self.assertEqual(edit.conjunction, a & b)
            self.assertEqual(normal.speed, a & b)
            self.assertEqual(edit.speed, (a & b) ^ 1)
            self.assertEqual(normal.first, 111222 if a & b else 100527)
            self.assertEqual(edit.first, 100527 if a & b else 111222)

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_longer(self):
        self.assertEqual(rail.replay(1, 1, 2).first, 222402)
        self.assertEqual(rail.replay(1, 0, 2).first, 201012)


if __name__ == "__main__":
    unittest.main()
