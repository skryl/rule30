from itertools import product
from unittest import TestCase

from research.copper.anthem.copper_anthem import MACHINE, age, geometric, heartbeat, replay, settings, tape
from research.track.beacon.track_beacon import distance, walk


class TestAnthem(TestCase):
    def test_table(self):
        self.assertEqual(MACHINE.program.rules, (
            "001000000000", "000000010000", "10000000", "01000000",
            "000000100000", "00000001000000100000", "", ""))

    def test_genuine_launch(self):
        for h, n, x, y in product((0, 1, 2, 5), (0, 2, 7), (0, 1), (0, 1)):
            b, count = replay(h, n, x, y)
            self.assertEqual(b, int(not (x and y)))
            self.assertGreaterEqual(count, 3+6*n if b else 0)
            r = 1 << h
            delta = geometric(r)*((x << 1)+(y << (16*r+1)))
            self.assertEqual(age(0, tape(h, x, y)), age(0, tape(h, 0, 0))+delta)

    def test_same_calibration(self):
        for k in range(3, 12):
            pos = distance(k+1)
            state, trace = 3, []
            for _ in range(4 << k):
                trace.append(state >> pos & 1)
                state = walk(state, 1)

            def f(t):
                return trace[t % len(trace)]

            for width, s in product((1, 2, 4, 16), range(2, k+1)):
                w = geometric(width)
                origin, rate = settings(f, k, 1, s, w)
                self.assertGreaterEqual(rate, 3)
                self.assertEqual(rate % 2, 1)
                base = (131591*rate << k)+17
                at = base + (origin-base) % (4 << k)
                for x, y in product((0, 1), repeat=2):
                    self.assertEqual(f(at+rate*w*((x << 1)+(y << s))), int(not (x and y)))

    def test_heartbeat(self):
        for links, high, tail in product((1, 5), (0, 1), ("1", "01000111")):
            due = 73+129*links
            self.assertEqual(heartbeat(links, high, tail)[1:],
                             (due, due+1) if high else (None, None))
