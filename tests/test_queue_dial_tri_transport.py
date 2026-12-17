import unittest

from research.queue_dial.tri.queue_dial_tri import MASKS, PINS, TABLE, source
from research.watch_head_canal.needle.watch_head_canal_needle import age


def launches(mask):
    word = source(mask).tape
    for k in range(10):
        yield word, age(k, word)
        word = word[1:]+(TABLE[k % len(TABLE)] if word[0] == "1" else "")


class DialTriTransportTest(unittest.TestCase):
    def test_fixed_clock(self):
        for base in MASKS:
            initial = age(0, source(base).tape)
            for alt in MASKS:
                dates = [a-initial for _, a in launches(alt)]
                self.assertLess(0, dates[2])
                for i in range(2, 9):
                    self.assertLess(dates[i], dates[i+1])

    def test_ray_rank(self):
        for base in MASKS:
            original = list(launches(base))
            for bit, ((_, rank), start) in enumerate(zip(PINS, (8, 5, 2), strict=True)):
                other = MASKS[int(base, 2) ^ (4 >> bit)]
                alternative = list(launches(other))
                gap = alternative[start][1]-original[start][1]
                self.assertEqual(abs(gap), 1 << rank)
                for k in range(start, 9):
                    x, u = original[k]
                    y, v = alternative[k]
                    self.assertEqual(v-u, gap)
                    self.assertEqual(len(x), len(y))
                    self.assertEqual([i for i in range(len(x)) if x[i] != y[i]], [rank-k-1])
