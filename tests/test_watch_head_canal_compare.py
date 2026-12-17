from itertools import product
from unittest import TestCase

from research.general.orbits.orbits import cone
from research.watch_head_canal.overview.watch_head_canal import WALL
from research.watch_head_canal.compare.watch_head_canal_compare import PLACEMENT, encode, replay


class Compare(TestCase):
    def test_only_two_edits(self):
        for op, m, n in product(PLACEMENT, (0, 4), (0, 4)):
            x = encode(op, m, n)
            a, b = PLACEMENT[op][:2]
            row = cone(x, 1-533, 1+6*533)
            self.assertEqual({i for i, (u, v) in enumerate(zip(row, WALL[::-1]*7, strict=True),
                                                           1-533) if u != v},
                             {533*m+a, 533*n+b})

    def test_unbounded_positions(self):
        for op, m, n in product(PLACEMENT, (0, 1, 3), (0, 1, 3)):
            with self.subTest(op=op, m=m, n=n):
                ordinary = replay(op, m, n)
                changed = replay(op, m, n, edit=True)
                self.assertEqual(ordinary.pin, changed.pin)
                self.assertNotEqual(ordinary.first is None, changed.first is None)
                self.assertEqual(ordinary.first is not None,
                                 {"eq": m == n, "ne": m != n, "gt": m > n}[op])

    def test_continuation(self):
        a, b = replay("ne", 2, 3), replay("ne", 2, 71)
        self.assertEqual(a.first, 3469)
        self.assertEqual(a, b)

    def test_invalid(self):
        for opts in [("eq", -1, 0), ("gt", 0, -2), ("no", 1, 2)]:
            with self.assertRaises(ValueError):
                encode(*opts)
