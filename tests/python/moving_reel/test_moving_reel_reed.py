import unittest
from itertools import product

from research.moving_reel.reed.moving_reel_reed import frame, frames, orbit, replay
from research.moving_reel.needle.moving_reel_needle import word
from research.two_ray.overview.two_ray import State


class ReedTest(unittest.TestCase):
    def test_all_gates(self):
        slots = list(product((0, 1), repeat=2))+[(1, 0)]*2
        self.assertEqual(orbit(slots, full=True)[1:], ("001011", (305,)))

    def test_raw_labels_and_stutter(self):
        p = (("decX", 0, 1), ("halt",))
        for x in (0, 1, 2):
            s = State(0, x, 0)
            self.assertEqual(frames(p, word(s))[-2:], [2, 3])
            self.assertEqual(frame(p, 3)[:3], "110")
            r = replay(p, s)
            self.assertEqual(r.result, word(s.step(p)))
            self.assertEqual(r.alarms, (8753,) if x == 0 else ())
        s = State(1, 0, 0)
        r = replay(p, s, full=True)
        self.assertEqual(r.result, word(s))
        self.assertEqual(r.alarms, (8753,))

    def test_opposite_exit_and_increments(self):
        p = (("decY", 1, 0), ("halt",), ("incX", 1), ("incY", 0))
        for s in (State(0, 0, 0), State(0, 1, 1), State(2, 0, 0), State(3, 0, 0)):
            r = replay(p, s)
            self.assertEqual(r.result, word(s.step(p)))
            self.assertEqual(bool(r.alarms), s.step(p).pc == 1)
