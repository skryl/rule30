import unittest

from research.forward_loom.scale.forward_loom_scale import install, replay


class ScaleTest(unittest.TestCase):
    def test_both_sides(self):
        self.assertEqual(replay("", 0, 0), (1165, 1085, []))
        self.assertEqual(replay("", 1, 1), (1165, 5288, [3887]))
        self.assertEqual(replay("1", 1, 0), (25897, 85451, [84050]))
        self.assertEqual(replay("1", 1, 1), (25897, 85451, []))

    def test_pin_unchanged_lower_field(self):
        x, p, c, t = install("01-11", 2, 0)
        y, *rest = install("01-11", 2, 1)
        self.assertEqual(rest, [p, c, t])
        self.assertEqual(x ^ y, 1 << (p + t))
        self.assertEqual(install("10-00", 2, 0)[1:], (p, c, t))
