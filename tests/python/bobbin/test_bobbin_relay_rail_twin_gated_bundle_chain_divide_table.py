"""Compiled dispatch and raw two-register output cells."""

import unittest

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_divide_table import (
    Result, commands, compact, front_at, observe,
)


class TestTable(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = [compact(a) for a in (1, 2)]

    def test_select(self):
        for (row, bias), expected in zip(self.cases, (Result(2, (1, 0)), Result(1, (0, 1)))):
            self.assertEqual(observe(row, bias, 1, 3)[1], expected)

    def test_layout(self):
        (x, b), (y, c) = self.cases
        self.assertEqual(b, c)
        self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
        self.assertEqual((len(x.data), len(y.data)), (228008, 228008))
        self.assertEqual(front_at(b, 2, 0, 0), (165703, 189594))

    def test_program(self):
        self.assertEqual(commands((0, 2), (1, 0)), [1, 3, 0, 0, 1, 1])
        self.assertEqual(commands((3,), (12,)), [0, 0, 0, 0, 12])

    def test_multiway(self):
        # Independent abstract interpreter of the compiled words.
        g = (3, 2, 1, 4, 7, 3, 0, 2)
        y = (30, 0, 2, 6, 1, 8, 3, 4)
        program = commands(g, y)
        for r in range(8):
            i, j = 0, 7-r
            for d in program:
                if j:
                    j -= 1
                else:
                    i += 1
                    j = d
            self.assertEqual((i-2, j), (g[r], y[r]))

    def test_bounds(self):
        with self.assertRaises(ValueError):
            commands((), ())
        with self.assertRaises(ValueError):
            commands((1, 2), (1,))
        with self.assertRaises(ValueError):
            commands((-1,), (1,))


if __name__ == "__main__":
    unittest.main()
