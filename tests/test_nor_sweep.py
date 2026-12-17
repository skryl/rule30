"""Small checks on the ordinary orbit and a single diagnostic edit."""

import itertools
import unittest

from research.general.nor_sweeps.nor_sweep import block, gate, histories, read, returns, rows, taps, witness


class TestNorSweep(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = rows(4300, 512)
        cls.positions = taps(cls.data, 4, 512)

    def test_clock_positions(self):
        self.assertEqual(self.positions, [3, 8, 29, 400])

    def test_histories(self):
        for pair in (self.positions[::2], self.positions[1::2]):
            seen = {histories(self.data, s, pair) for s in range(4000, 4016)}
            self.assertEqual(seen, set(itertools.product((0, 1), repeat=2)))

    def test_sweeps(self):
        for k in self.positions:
            for s in range(4000, 4016):
                t, j = s + k // 2 + 1, k % 2 - 2 * s
                c, a, y = gate(self.data, t, j)
                self.assertEqual(c, 1 - read(self.data, t - 1, j))
                self.assertEqual(gate(self.data, t + 1, j - 2)[1], y)

    def test_short_witness(self):
        j, t, u, late, v = witness(self.data)
        self.assertEqual((j, t, u, v), (-8008, 4005, 4009, 4037))
        self.assertEqual(gate(self.data, late, j), (1, 0, 0))
        self.assertEqual(block(self.data, u, j - 1, 3), 1)
        self.assertTrue(returns(self.data, u, v, j - 1, 3))

    def test_direct_edit(self):
        j, t, u, _, v = witness(self.data)
        # Full retained row evolution, independent of the block computation.
        x = self.data[t] ^ (1 << (j + 2*t))
        for r in range(t, v + 2):
            if r in (u, v):
                self.assertEqual((x >> (j - 1 + 2*r)) & 7, 3)
            if r in (u + 1, v + 1):
                self.assertFalse((x >> (j - 1 + 2*r)) & 1)
            x = (x << 2) ^ ((x << 1) | x)

    def test_source_parities(self):
        for s in range(168, 176):
            for p in (0, 1):
                seen = set()
                j, h = p - 2*s, 0
                for t in range(s, s + 56):
                    h ^= 1 - read(self.data, t, j + 1)
                    if read(self.data, t, j) and not read(self.data, t, j + 2):
                        seen.add((gate(self.data, t, j + 1)[2], h))
                self.assertEqual(seen, set(itertools.product((0, 1), repeat=2)))


if __name__ == "__main__":
    unittest.main()
