import unittest

from research.track.heartbeat.track_heartbeat import horizon
from research.track.heartbeat_slot.track_heartbeat_slot import replay, slot
from research.track.origin.track_origin import dates, initial
from research.track.signal.track_signal import encode
from research.track.clock_repeat.track_clock_repeat import latch


class SlotTests(unittest.TestCase):
    def test_smallest_interval(self):
        left, right = (3, 19, 1500), (13, 78, 143, 1000)
        for d in (0, 1, 4, 9):
            for start in (1, 52, 146):
                found = slot(left, right, -1, 2, 0, 2, 3, d, start)
                for s in range(start, min(left[-1], right[-1])):
                    t = horizon(-1, 2, 0, 2, 3, s)
                    if all(z+d < s or z > t+d for z in left+right):
                        self.assertEqual((s, t), found)
                        break
                else:
                    self.fail("insufficient fixture")

    def test_literal_headers(self):
        f = list(dates("010", "00000", 128))
        g = list(dates("010", "10000", 128))
        for start in (25, max(f[24], g[24])):
            s, t = slot(f, g, -1, 2, 0, 2, 3, 10, start)
            self.assertGreaterEqual(s, start)
            self.assertLess(t+10, min(f[-1], g[-1]))
            self.assertTrue(all(z+10 < s or z > t+10 for z in f+g))
            if start == 25:
                for word in ("00000", "10000"):
                    x = initial(latch("010"), encode(word))
                    _, i, a, b = replay(x, -1, 2, 2, 3, (s, t))
                    self.assertTrue(s <= a < b <= t)
                    self.assertEqual(b-a, {-1: 2, 2: 3}[i])
                    bits = list(x.cone(i, i, b))
                    self.assertNotEqual(bits[a], bits[b])

    def test_prefix_exhausted(self):
        self.assertIsNone(slot([0], [0], 0, 1, 0, 1, 1, 0, 1))
        with self.assertRaises(ValueError):
            slot([2, 1], [0], 0, 1, 0, 1, 1, 0, 1)
