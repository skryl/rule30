import unittest

from research.copper_guard.aperture.copper_guard_aperture import blocked, patch
from research.copper_guard.reed.copper_guard_reed import replay


class ApertureTests(unittest.TestCase):
    def test_projection(self):
        self.assertIsNone(blocked(13))
        self.assertEqual(blocked(14), 38)

    def test_full_trace(self):
        expected = (0,)*13 + (15, 10, 15, 10, 15, 10, 15, 7, 9, 0, 13, 14, 7, 7, 1, 8)
        for backend in ("python", "auto"):
            self.assertEqual(replay(patch(), 480, backend)[1:], (expected, 308, 479))

    def test_remote(self):
        for n, right in enumerate(("0", "101", "1")):
            due = 479 + 286*n
            _, words, trigger, alarm = replay(patch(n, right), due+1)
            self.assertEqual(words[:14], (0,)*13 + (15,))
            self.assertEqual((trigger, alarm), (308, due))
