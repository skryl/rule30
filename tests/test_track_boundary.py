import unittest
from itertools import product

from research.track.boundary.track_boundary import mismatch


class BoundaryTests(unittest.TestCase):
    def test_all_small_cones(self):
        for p, interval in ((1, 1), (1, 2), (2, 1), (2, 2)):
            low = -2*p - interval
            for row in product((0, 1), repeat=1+2*p-low):
                packed = sum(b << j for j, b in enumerate(row))
                field = list(row)
                for _ in range(p):
                    field = [a ^ (b | c) for a, b, c in zip(field, field[1:], field[2:])]
                changes = [low + i for i, v in enumerate(field) if v != row[i]]
                self.assertEqual(mismatch(packed, 0, p, interval), max(changes, default=None))

    def test_alternating(self):
        for p in range(1, 65):
            low = -2*p - 1
            data = sum(1 << (i - low) for i in range(0, low - 1, -2))
            self.assertEqual(mismatch(data, 4, p, 1), -1 if p % 2 else None)

    def test_limits(self):
        for args in ((0, 0, 0, 1), (0, 0, 1, 0), (64, 0, 1, 1), (0, -1, 1, 1)):
            with self.assertRaises(ValueError):
                mismatch(*args)
