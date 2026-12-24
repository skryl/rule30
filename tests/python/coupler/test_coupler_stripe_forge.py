import unittest
from itertools import product

from research.coupler.stripe_forge.coupler_stripe_forge import layout, replay


class ForgeTests(unittest.TestCase):
    def test_all_launch_alignments(self):
        for a, b in product(range(2), range(6)):
            with self.subTest(a=a, b=b):
                _, t, answer, _ = replay(a, b)
                self.assertEqual(t % 6, b)
                self.assertEqual(answer[-1], a+b)

    def test_later_spacing(self):
        for a, b in [(0, 0), (3, 6), (5, 12), (12, 5)]:
            _, _, answer, marks = replay(a, b, extra=240)
            self.assertEqual(answer[-1], (a+b)%8)
            self.assertTrue(marks)
            self.assertTrue(all(u > 53 and j >= 2 for u, j in marks))

    def test_unsigned(self):
        for a, b, width in [(-1, 0, 3), (3, -1, 4), (5, 6, 5)]:
            with self.assertRaises(ValueError):
                layout(a, b, width)
