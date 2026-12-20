"""Simultaneous one-site clears and arbitrarily many dormant neighbors."""

from itertools import product
import unittest

from research.general.orbits.orbits import EXE, sample
from research.hidden_tile.follow.hidden_tile_follow_seek import (
    BASE, PIN, WIDTH, cell, install, replay, stock,
)


class Seek(unittest.TestCase):
    def test_address(self):
        for b in "01":
            block = cell(int(b))
            self.assertEqual((len(block), block[PIN]), (WIDTH, b))
        x = stock("101")
        self.assertEqual((x.start, len(x.left), len(x.right)), (161, 40596, 31671))
        for k in range(3):
            self.assertEqual(x[9090+31671*k], int("101"[k]))
        y = install("101", "011")
        self.assertEqual([i for i, (a, b) in enumerate(zip(x.data, y.data)) if a != b],
                         [2*WIDTH+PIN])
        self.assertEqual(x, install("101", "010"))
        with self.assertRaises(ValueError):
            install("00", "0")

    def test_cold_rows(self):
        row = stock("101")
        center = BASE+PIN
        for k, b in enumerate("101"):
            _, got = sample(row, [(34*t, center+k*WIDTH+34*t, 1) for t in range(4)])
            self.assertEqual(got, [b]*4)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_all_two_slot_probes(self):
        for u, v, a, b in product("01", repeat=4):
            _, tick, _ = replay(u+v, a+b)
            expected = 26782 if u == a == "1" else 119914 if v == b == "1" else None
            self.assertEqual(tick, expected, (u, v, a, b))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_eastern_competition(self):
        _, tick, register = replay("1011", "0111", follow=5)
        self.assertEqual((tick, register), (213046, "11111"))


if __name__ == "__main__":
    unittest.main()
