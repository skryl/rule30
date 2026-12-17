import unittest

from research.watch_head_canal.overview.watch_head_canal import verify_safe
from research.watch_head_canal.spindle.watch_head_canal_spindle import (
    A, B, C, WORDS, commands, edits, install, outside, replay, walk,
)


class SpindleTest(unittest.TestCase):
    def test_independent(self):
        self.assertEqual(A & (B | C) | B & C, 0)
        self.assertEqual(len({install(w) for w in WORDS}), 15)
        for w in WORDS:
            x = install(w)
            self.assertEqual(x >> 39, 1)
            self.assertEqual(walk(x, 1) >> 39, 1)
            self.assertEqual([(walk(x, 1 << k) ^ x).bit_length()
                              for k in range(1, 5)], [34, 33, 31, 30])
            for i in range(len(w)):
                y = w[:i]+str(1-int(w[i]))+w[i+1:]
                self.assertEqual(x ^ install(y), (A, B, C)[i])

    def test_dates(self):
        expected = (39, 39, -350, 91, -402, 52, -441, 273, -584, -246,
                    -194, -493, -1689, -441, -441)
        verify_safe()
        dates = set()
        for w, t in zip(WORDS, expected, strict=True):
            a = replay(w)
            hit = next((q for q in commands(w) if q.phase and q.tape[0] == "1"), None)
            if t < 0:
                self.assertEqual(a.first_loss, -t)
                self.assertEqual(a.request, 17+13*a.misses)
                self.assertLess(hit.time, a.first_loss)
                dates.add(hit.time)
            else:
                self.assertIsNone(hit)
                self.assertEqual(a.lock, t)
        self.assertEqual(dates, {3, 17, 33, 65, 77, 83, 331})

    def test_matched_pins(self):
        for w, t, tail in [("100", 83, "10"), ("101", 331, "1010")]:
            trace = list(commands(w))
            self.assertEqual([q.time for q in trace], [0, 65, 71, t])
            self.assertEqual([q.bit for q in trace], [1, 0, 1, 0])
            self.assertEqual([q.site for q in trace], [34, 98, 102, t+30])
            self.assertEqual(trace[-1].tape, tail)
            self.assertEqual((walk(install(w), 83) >> 29) & 1, 0)
            for q in trace[:3]:
                self.assertTrue(outside(w, (q.time, q.site), t))

    def test_interventions(self):
        total = 0
        for w in WORDS:
            for e in edits(w):
                total += 1
                a = replay(w, e)
                if w == "100" and e[0] == 331:
                    self.assertEqual(a, replay(w))
                else:
                    self.assertIsNone(a.first_loss)
                    self.assertIsNotNone(a.lock)
        self.assertEqual(total, 22)

    def test_domain(self):
        with self.assertRaises(ValueError):
            install("0000")
        with self.assertRaises(ValueError):
            install("0x")
        with self.assertRaises(ValueError):
            replay("101", limit=300)
        with self.assertRaises(ValueError):
            replay("101", (331, 360))
