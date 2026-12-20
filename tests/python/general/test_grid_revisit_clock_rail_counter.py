"""Raw counter attachment to an all-tick stationary detector."""

import unittest
from itertools import product

from research.general.grid_revisit import grid_revisit_clock_rail_counter as counter


class CounterRail(unittest.TestCase):
    def test_layout(self):
        for m, c, extra in product((0, 1, 53, 10**6), (0, 19, 919), (0, 3)):
            g = counter.layout(m, c, extra)
            self.assertEqual(g.s+g.r+233, g.n+713*g.k)
            self.assertEqual(g.r+232, g.d+15*g.c+495*g.k)
            self.assertGreaterEqual(g.s, g.n+g.d+232)
            self.assertGreaterEqual(g.k, g.c+36)
            self.assertEqual((11+g.r) % 15, 8)

    @unittest.skipUnless(counter.PIN.is_file(), "needs hidden_tile_pin")
    def test_literal_programs(self):
        g, one = counter.install("+...", repeat=1)
        h, two = counter.install(".+.-", repeat=1, inhibit=True)
        self.assertEqual(g, h)
        self.assertEqual((one.left, one.right), ("01", "0"))
        self.assertEqual(one.data[:-g.n], two.data[:-g.n])
        self.assertEqual(one.data[-22:], two.data[-22:])
        self.assertNotEqual(one.data, two.data)

    @unittest.skipUnless(counter.PIN.is_file() and counter.EXE.is_file(), "needs native runners")
    def test_cancellation(self):
        for program in ("++--", "+-+-", "...."):
            res = counter.replay(program, repeat=1)
            self.assertEqual((res.zero, res.control, res.first), (1, 0, (36079, -623)))
        self.assertIsNone(counter.replay("++--", repeat=1, inhibit=True).first)

    @unittest.skipUnless(counter.PIN.is_file() and counter.EXE.is_file(), "needs native runners")
    def test_unary_expansion(self):
        pos = counter.replay("+")
        self.assertEqual((pos.zero, pos.control, pos.first), (0, 1, None))
        diag = counter.replay("+", flip=True)
        self.assertEqual((diag.zero, diag.control, diag.first), (0, 1, (382684, -623)))
        zero = counter.replay(".")
        self.assertEqual((zero.zero, zero.control, zero.first), (1, 0, diag.first))


if __name__ == "__main__":
    unittest.main()
