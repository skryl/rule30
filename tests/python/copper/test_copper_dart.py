from itertools import product
from unittest import TestCase

from research.copper.dart.copper_dart import clock, ranked, replay


PAIRS = tuple(product((0, 1), repeat=2))


class TestCopperDart(TestCase):
    def test_calendars(self):
        for n in (0, 1, 4, 17):
            fixed, (x, y), _ = clock(n, False)
            shared, (u, v), _ = clock(n, True)
            self.assertEqual(fixed, (640, 640))
            self.assertNotEqual(x, y)
            self.assertEqual(shared, (y, x))
            self.assertEqual(u, v)
            self.assertEqual(x*y, u*640)

    def test_real_dyadic_rays(self):
        for k, expected in ((0, (7, (1, 1))), (1, (6, (4, 3))),
                            (2, (3, (2, 2))), (9, (-11, (3, 8)))):
            tip, gaps, suffix = ranked(k)
            self.assertEqual((tip, gaps), expected)
            for a, b in PAIRS:
                auto = replay(gaps[a], a, b, suffix, setup=2)
                self.assertEqual(auto[1:], replay(gaps[a], a, b, suffix, 2, "python")[1:])
                self.assertEqual(auto[1] is None, bool(a and b))

    def test_all_diagnostics(self):
        for g in (1, 2, 3, 5, 8, 17):
            h = max(0, (g-2)//2)
            due = h+(87 if g == 1 else 74)+129*(h+1)
            for start, target in product(PAIRS, repeat=2):
                result = replay(g, *start, tail="10111000101"*3, retarget=target)
                self.assertEqual(result[1:], (None, None) if all(target) else (due, due+1))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            ranked(-1)
        with self.assertRaises(ValueError):
            replay(0, 0, 0)
        with self.assertRaises(ValueError):
            replay(3, 1, 1, retarget=(2, 1))
