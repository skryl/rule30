"""Conditional restarts, shared exteriors and the all-tick stationary detector."""

import unittest

from research.general.grid_revisit import grid_revisit_clock_rail_restart as script
from research.general.grid_revisit.grid_revisit_clock_rail_counter import PIN


class CounterRestart(unittest.TestCase):
    def test_geometry(self):
        for program in ("", "+-.", "1?!", "1?1100+!-."):
            g = script.layout(program)
            self.assertEqual(len(script.compile_tape(program)), g.n-3)
            self.assertEqual(g.s+g.r+233, g.n+713*g.k)
            self.assertEqual(g.r+232, g.d+15*g.c+495*g.k)
            self.assertGreaterEqual(g.s, g.n+g.d+232)
            self.assertGreaterEqual(g.k, g.c+36)

    @unittest.skipUnless(PIN.is_file(), "needs hidden_tile_pin")
    def test_one_input(self):
        g, low = script.install("1?!", 0)
        h, high = script.install("1?!", 1)
        self.assertEqual(g, h)
        self.assertEqual((low.left, low.right), ("01", "0"))
        self.assertEqual(low.data[:-3], high.data[:-3])
        self.assertEqual((low[g.s-2], high[g.s-2]), (0, 1))
        self.assertEqual((low.data[-2:], high.data[-2:]), ("00", "00"))

    @unittest.skipUnless(PIN.is_file() and script.EXE.is_file(), "needs native runners")
    def test_decisions(self):
        for a in range(2):
            res = script.replay("1?!", a)
            self.assertEqual(res.controls, ("001", "110")[a])
            self.assertEqual(res.first, (None, (247009, -623))[a])
            trial = script.replay("1?!", a, flip=0)
            self.assertEqual(trial.controls, ("010", "101")[a])
            self.assertEqual(trial.first, ((247009, -623), None)[a])


if __name__ == "__main__":
    unittest.main()
