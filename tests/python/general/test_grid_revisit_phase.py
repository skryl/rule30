"""A variable length program conditionally updates a two-bit register."""

import itertools
import unittest

from research.general.grid_revisit import grid_revisit_phase as mux
from research.general.orbits.orbits import EXE


class Setup(unittest.TestCase):
    def test_cycle(self):
        for n in range(8):
            self.assertEqual(mux.spin(n, 34), mux.spin(n+1, 0))

    def test_empty(self):
        result = mux.replay("", "", "", 3, backend="python")
        self.assertEqual((result.panel, result.output), ("001", 1))

    def test_shape(self):
        for n in range(1, 5):
            row = mux.install("1"*n, "0"*n, "1"*n, 1)
            self.assertEqual(row.start, -8650*n-7)
            self.assertEqual(len(row.data), 11472*n+26)
            self.assertEqual((row.left, row.right), ("0", "0"))
        with self.assertRaises(ValueError):
            mux.install("0", "", "0", 0)
        with self.assertRaises(ValueError):
            mux.install("0", "1", "0", 4)

    def test_independence(self):
        seed = mux.install("10", "10", "01", 1)
        left = mux.install("11", "10", "01", 1)
        right = mux.install("10", "11", "11", 1)
        pins = mux.install("10", "10", "01", 0)
        def changed(row):
            return {i for i, (x, y) in enumerate(zip(seed.data, row.data, strict=True)) if x != y}
        a, b, c = map(changed, (left, right, pins))
        self.assertTrue(a and b and c)
        self.assertFalse((a & b) | (a & c) | (b & c))
        self.assertLess(max(c), 6)


@unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
class Operation(unittest.TestCase):
    def test_every_choice_and_pin(self):
        for s, z, u in itertools.product("01", repeat=3):
            for a in range(4):
                p = mux.replay(s, z, u, a)
                q = mux.replay(s, z, u, a ^ 3, edit=a)
                self.assertEqual((p.date, p.panel, p.output), (q.date, q.panel, q.output))
                self.assertNotEqual(p.inputs, q.inputs)

    def test_equal_and_disjoint(self):
        for a, b in (("1100", "1100"), ("1100", "0011"), ("1100", "1110")):
            x = mux.replay(*mux.relation(a, b))
            y = mux.replay(*mux.relation(a, b, disjoint=True))
            self.assertEqual((x.date, y.date), (34600, 34600))
            self.assertEqual(int(x.panel[0]), a == b)
            self.assertEqual(int(y.panel[0]), int(a, 2) & int(b, 2) == 0)


if __name__ == "__main__":
    unittest.main()
