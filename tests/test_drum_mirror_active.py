import unittest

from research.drum.mirror_active.drum_mirror_active import install, replay


class DrumMirrorActiveTests(unittest.TestCase):
    def test_both_starts(self):
        for start in (0, 1):
            _, pins, lamps, revised = replay(start, 24)
            self.assertEqual(lamps, pins[1:])
            self.assertEqual(revised, pins[:-1])

    def test_arbitrary_tails(self):
        for start in (0, 1):
            fast = replay(start, 6)
            scalar = replay(start, 6, "python", "10110", "11101")
            self.assertEqual(fast[1:], scalar[1:])

    def test_common_west(self):
        a = install(0, 9)
        b = install(1, 9)
        c = install(0, 11)
        for i in range(a.start, -3):
            self.assertEqual(a[i], b[i])
            self.assertEqual(a[i], c[i])

    def test_errors(self):
        with self.assertRaises(ValueError):
            replay(0, 0)
        with self.assertRaises(ValueError):
            replay(2, 1)
