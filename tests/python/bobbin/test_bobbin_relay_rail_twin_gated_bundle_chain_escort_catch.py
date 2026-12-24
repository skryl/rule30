"""Check the independent paths and physical presence of the stock pin."""

from random import Random
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_catch import (
    View, adjust, beat, install, mark, plan, tap, trial,
)


class TestEscortCatch(TestCase):
    def test_phases(self):
        for g, table in ((6, ((4, 1), None)), (28, ((6, 2), None, (8, 5), None))):
            row = install(g, table, 2)
            self.assertEqual(len(row.left), 181116*g*len(table))
            for r in range(3*len(table)):
                self.assertEqual(row[408-181116*g*r], int(r%len(table) != 0))
            self.assertEqual(row.start, 408+mark(g))

    def test_trials(self):
        for g, table, count in ((6, ((4, 1), None), 1), (6, ((4, 2), None), 6),
                                (28, ((6, 2), None, (8, 5), None), 3)):
            for i in (2, 4, 6, 8):
                cells, predicted = plan(g, table, i, count)
                actual = trial(g, len(table), cells.pop, count)
                self.assertFalse(cells)
                self.assertEqual(actual, predicted)
                self.assertGreater(actual[-1][0].time, 0)

    def test_halt(self):
        cells, target = plan(6, ((4, 1), None), 2, 5)
        self.assertEqual(len(target), 2)
        self.assertEqual(cells[tap(target[-1][0])], 1)
        self.assertEqual(trial(6, 2, cells.pop, 5), target)
        self.assertEqual(cells, {})

    def test_bounds(self):
        rng = Random(91)
        for _ in range(200):
            g = 2+rng.getrandbits(64)
            for sign in (-1, 1):
                for d in (1, g):
                    stride = adjust(g, beat(g, d, 0), sign)
                    self.assertLessEqual(stride.rays, 2*stride.time)
                    self.assertGreaterEqual(stride.rays, 0)
        with self.assertRaises(ValueError):
            adjust(5, View(1, 0), -1)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            plan(6, ((4, 1), None), 1, 2)
        with self.assertRaises(ValueError):
            plan(8, ((5, 1), None), 2, 2)
        with self.assertRaises(ValueError):
            plan(6, ((4, 1), (4, 1)), 2, 2)


if __name__ == "__main__":
    main()
