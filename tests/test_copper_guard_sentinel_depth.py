from unittest import TestCase

from research.copper_guard.sentinel_depth.copper_guard_sentinel_depth import check, positions


class TestSentinelDepth(TestCase):
    def test_all_short_pairs(self):
        self.assertEqual(check(), 10795)

    def test_endpoints(self):
        self.assertEqual(positions(0), ())
        self.assertEqual(positions(4), (32, 80, 128, 176))
        self.assertEqual(check(0), 0)
        with self.assertRaises(ValueError):
            check(-1)
        with self.assertRaises(ValueError):
            positions(-1)
