import unittest
from itertools import product

from research.drum.pitch_carry.drum_pitch_carry import alternating, install, replay


class PitchCarryTests(unittest.TestCase):
    def test_truth_table(self):
        for r, t, q, b in product((0, 1), repeat=4):
            _, count, trace, checks = replay(2, q, b, [(r, t)])
            self.assertEqual(count, 40)
            self.assertEqual(trace, [(q, b), (q ^ (t & b), b & (q == r))])
            self.assertEqual(checks, 7 if (q, b) in ((r, 1), (1-r, r)) else 0)

    def test_repeated_high_and_extinction(self):
        _, count, trace, checks = replay(2, 0, 1, alternating(4))
        self.assertEqual((count, trace, checks),
                         (160, [(0, 1), (1, 1)]*2+[(0, 1)], 28))
        for q, b in ((0, 0), (1, 0), (1, 1)):
            _, _, trace, _ = replay(2, q, b, alternating(3), trials=False)
            self.assertEqual(trace[1:], [(q ^ b, 0)]*3)

    def test_pin_is_independently_writable(self):
        for q in (0, 1):
            a = install(2, q, 0, alternating(2))
            b = install(2, q, 1, alternating(3))
            self.assertEqual([i for i in range(a.start, 8) if a[i] != b[i]], [-1])
        a = install(2, 0, 0, alternating(2))
        b = install(2, 1, 0, alternating(2))
        self.assertEqual([i for i in range(a.start, 8) if a[i] != b[i]], [5, 7])

    def test_mixed_policy_and_exteriors(self):
        policy = [(1, 0), (1, 1), (1, 0)]
        _, _, trace, checks = replay(3, 1, 1, policy, "auto", "101", "11101")
        self.assertEqual(trace, [(1, 1), (1, 1), (0, 1), (0, 0)])
        self.assertEqual(checks, 33)

    def test_reference(self):
        slow = replay(2, 0, 1, alternating(2), "python", "101", "10101")
        fast = replay(2, 0, 1, alternating(2))
        self.assertEqual(slow[1:], fast[1:])

    def test_invalid(self):
        for args in ((0, 0, 0, [(0, 0)]), (2, 2, 0, [(1, 0)]), (2, 0, 0, []),
                     (2, 0, 1, [(1, 2)]), (2, 0, 2, [(1, 1)])):
            with self.assertRaises(ValueError):
                install(*args)
