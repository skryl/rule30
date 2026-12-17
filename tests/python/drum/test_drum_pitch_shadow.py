import unittest
from itertools import product

from research.drum.pitch_shadow.drum_pitch_shadow import affine, install, replay


class PitchShadowTests(unittest.TestCase):
    def test_all_inputs_and_controls(self):
        for q, b, r, t in product((0, 1), repeat=4):
            _, count, trace, checks = replay(2, q, b, [(r, t, 1)])
            y, c = q ^ (b & t), b & (q == r)
            self.assertEqual(count, 80)
            self.assertEqual(trace, [("active", q, b), ("waiting", y, c), ("active", y, c)])
            expected = 6 if (q, b) in ((r, 1), (1-r, r)) else 0
            self.assertEqual(checks, expected + (y == r ^ t))

    def test_affine(self):
        routes = tuple(affine(2, 2, [(0, 1, 4), (1, 1, 2)]))
        self.assertEqual(routes, ((0, 1, 5), (1, 1, 237)))
        _, count, trace, checks = replay(2, 0, 1, routes[:1])
        self.assertEqual((count, checks), (240, 11))
        self.assertEqual(trace[1:-1], [("waiting", 1, 1)]*5)

    def test_reuse_and_reference(self):
        routes = [(0, 1, 1), (1, 1, 2)]
        native = replay(2, 0, 1, routes)
        self.assertEqual(native[2][-1], ("active", 0, 1))
        self.assertEqual(native[3], 15)
        slow = replay(2, 0, 1, routes, "python", "101", "11001", trials=False)
        self.assertEqual(slow[1:3], native[1:3])

    def test_initial_difference(self):
        a = install(2, 0, 1, [(1, 0, 1)])
        b = install(2, 1, 0, [(1, 0, 1)])
        self.assertEqual([i for i in range(a.start, 8) if a[i] != b[i]], [-1, 5, 7])

    def test_errors(self):
        for size, routes in [(1, [(0, 0, 2)]), (2, []), (2, [(1, 1, 0)]), (2, [(0, 3, 2)])]:
            with self.assertRaises(ValueError):
                install(size, 0, 0, routes)
        with self.assertRaises(ValueError):
            list(affine(2, 2, [(0, 1, 2)]))
