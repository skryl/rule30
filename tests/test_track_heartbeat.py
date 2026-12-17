import unittest

from research.general.rule30.rule30 import words
from research.track.heartbeat.track_heartbeat import deadline, controls, orbit


class TrackHeartbeatTests(unittest.TestCase):
    def test_bounded_search(self):
        for w in words(5):
            if w:
                _, s, t, bound = orbit(w)
                self.assertLess(s, t)
                self.assertLessEqual(t, bound)

    def test_shared_phase(self):
        for a in range(8):
            for b in range(-3, 4):
                x, y, end = controls(a, lambda i: i+2, 0, b, lambda i: 2, lambda i: 0)
                self.assertGreaterEqual(x, b)
                self.assertEqual(y-x, 3)
                self.assertEqual(end, y+16)
        self.assertEqual(deadline(0, 1, 11, 4), 15)

    def test_bad_boundaries(self):
        with self.assertRaises(ValueError):
            deadline(1, 1, 2)
        with self.assertRaises(ValueError):
            controls(1, lambda _: 0, 2, 2, lambda i: 1, lambda i: i)
        with self.assertRaises(ValueError):
            controls(1, lambda i: i, 2, 2, lambda i: 0, lambda i: i)
