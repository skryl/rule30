"""Finite checks complementing WatchHeadCanalDuplexVerified.lean."""

import unittest
from itertools import product

from research.watch_head_canal.duplex.watch_head_canal_duplex import check_cell, panel, records, replay, tide, windows
from research.watch_head_canal.dual.watch_head_canal_dual import walk


class DuplexTest(unittest.TestCase):
    def test_local_tables(self):
        check_cell()

    def test_tide_windows(self):
        for p in range(6):
            for flags in product(range(2), repeat=p):
                for n, b in product(range(5), range(2)):
                    tape = tide(flags, n, b)
                    self.assertEqual(len(tape), 14*(p+4*(n+1)+2))
                    pairs = windows(tape)
                    d = sum(flags[1:]) + 14*n + 1
                    actual = [i for i, (x, y) in enumerate(pairs) if x != y]
                    mismatch = flags and flags[0] and not b
                    self.assertEqual(actual, [d] if mismatch else [])

    def test_companion(self):
        # At an arbitrary chosen stage the complete future strip is a
        # companion after a single change. The initial panels can differ
        # on multiple cells before reaching that stage.
        controls = ((1, 1), (0, 1), (1, 0), (0, 0), (1, 1))
        width, base = panel(controls, 1)
        for i in range(len(controls)):
            for j in (0, 1):
                alt = list(controls)
                a, b = alt[i]
                alt[i] = (a ^ (j == 0), b ^ (j == 1))
                _, changed = panel(tuple(alt), 1)
                for h in (1, 2, 37, 0x12345):
                    left = walk(base | (h << width), 9*i)
                    right = walk(changed | (h << width), 9*i)
                    self.assertEqual(left ^ right, 1 << (width-16*i-7+j))

    def test_positive(self):
        pairs = ((1, 1), (0, 0), (1, 1))
        result = replay(1, 0x14, pairs)
        self.assertEqual(result.registers, (1, 1, 1, 1))
        self.assertEqual((result.first_loss, result.first_alarm), (8047, 8048))
        self.assertIsNone(replay(1, 0x14, pairs, head=True).first_loss)
        for edit in product(range(3), range(2)):
            self.assertIsNone(replay(1, 0x14, pairs, change=edit).first_loss)

    def test_high_decoy(self):
        for v in (0, 1):
            pairs = records(windows(tide((1, v), 0, 0)), 3)
            result = replay(1, 0x14, pairs)
            self.assertIsNone(result.first_loss)
            self.assertEqual(result.registers, (1,)*(2+v) + (0,)*(2-v))
            for i, j in product(range(3), range(2)):
                y = replay(1, 0x14, pairs, change=(i, j))
                self.assertEqual(y.first_loss, 8047 if i == 1+v else None)

    def test_common_ray(self):
        rays = set()
        for t in range(4):
            for h in (0, 1):
                z = replay(t, h, ((0, 0),)*(3-t))
                rays.add(z.ray)
                self.assertEqual(z.first_loss, 6166 if h else None)
        self.assertEqual(len(rays), 1)


if __name__ == "__main__":
    unittest.main()
