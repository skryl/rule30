"""Arithmetic checks on the long-clock family, without CA materialization."""
from unittest import TestCase

from research.compass_queue.overview.compass_queue import body
from research.compass_queue.flare_growth.compass_queue_flare_growth import (
    P, PROGRAM, decode, generations, replay, schedule, series, steps, tape,
)


class TestQueueFlareGrowth(TestCase):
    def test_boundaries(self):
        for d in range(8):
            items = list(generations(d))
            self.assertEqual(len(items), d+2)
            for (i, x), (j, y) in zip(items, items[1:]):
                self.assertEqual(i+len(x), j)
                actual = "".join(PROGRAM.rules[k % 4] for k, b in enumerate(x) if b == "1")
                self.assertEqual(actual, y)
            self.assertEqual(items[-1][0]+6*3**d+1, steps(d))

    def test_shared_count(self):
        self.assertEqual(P, 1024)
        for d in range(7):
            a, b = [replay(d, bit) for bit in (0, 1)]
            self.assertEqual(a.steps, b.steps)
            self.assertNotEqual(a.opening, b.opening)
            self.assertEqual(a.pin, 159+104*a.opening)
            self.assertEqual(b.positive_alarm, 315+209*b.opening)

    def test_series(self):
        for n in range(128):
            self.assertEqual(series(n), body("10"*n))

    def test_fallback(self):
        for word in ("", "1", "00000000", "100100", "100001", "1000"*3+"0000"):
            self.assertIsNone(schedule(word))
        for d in range(8):
            for b in (0, 1):
                self.assertEqual(decode(tape(d, b)), (d, b))

    def test_write(self):
        for d in range(4):
            word = tape(d, 0)
            for i, (phase, w) in enumerate(PROGRAM.states(word, len(word)+400)):
                if i >= len(word) and not phase:
                    self.assertEqual(w, "10"*(3*(1 << d)+(i-len(word))//4))
