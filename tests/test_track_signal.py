import unittest

from research.general.rule30.rule30 import words
from research.track.signal.track_signal import body, replay, trace, turn


class TrackSignalTests(unittest.TestCase):
    def test_raw_commands(self):
        for p in words(3):
            if not p:
                continue
            for w in words(4):
                for j, t in trace(p, w, 300):
                    self.assertEqual((body(t) & 16383) == 0, not t)
                    if t and t[0] == "1":
                        self.assertLess(len(t[1:])-len(t[1:].lstrip("0")), 13)
        with self.assertRaises(ValueError):
            list(trace("", "10", 3))

    def test_recurrent_selector(self):
        for s in range(5):
            p = "0"*(2 << s)+"1"+"0"*((3 << s)-1)
            for n in range(6):
                for b in "01":
                    state = False, "1"*(2 << n)+b+"1"*((3 << n)-1)
                    for _ in range(n+2):
                        state = turn(p, state)
                    self.assertEqual(state, (False, p if b == "1" else "0"))
                    for _ in range(s+2):
                        state = turn(p, state)
                    self.assertEqual(state[1], p if b == "1" else "")

    def test_native_or_scalar_projection(self):
        self.assertEqual(replay()[1], 75)
