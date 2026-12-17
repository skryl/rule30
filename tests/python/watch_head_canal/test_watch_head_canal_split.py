from unittest import TestCase

from research.compass_bell.crest_split.compass_bell_crest_split import date, seed
from research.general.orbits.orbits import sample
from research.watch_head_canal.compare.watch_head_canal_compare import encode as board
from research.watch_head_canal.split.watch_head_canal_split import encode, offset, replay, time


class Split(TestCase):
    def test_positions(self):
        self.assertEqual([offset(i) for i in range(3)], [1, 3, 9])
        for h in range(3):
            for m in range(2**h):
                for n in range(2**h+1):
                    k = offset(h)
                    self.assertEqual(encode(seed(h, m, n)), board("gt", k+n, k+m))
                    j = date(h, m, n)
                    t = 206+1677*(k+m)
                    self.assertGreater(time(j, j, t), time(j-1, j, t))
                    self.assertLess(k+2**h, offset(h+1))

    def test_live_heads(self):
        for h, m, n in [(0, 0, 0), (0, 0, 1), (1, 0, 1), (1, 1, 0),
                        (1, 1, 1), (1, 1, 2), (2, 2, 2), (2, 3, 4)]:
            with self.subTest(h=h, m=m, n=n):
                r = replay(h, m, n)
                self.assertEqual(r.alarm, r.candidate if m < n else None)
                self.assertEqual(r.commands, date(h, m, n)+(0 if m < n else 144))
                self.assertEqual(r.visits, r.commands//36+1)

    def test_single_intervention(self):
        for n in (0, 1, 2):
            x = encode(seed(1, 1, n))
            t = 6914
            _, trace = sample(x, [(t-1, 0, 3), (t, 0, 2)], flip=(t-1, 2))
            self.assertEqual(trace[-1], "00" if n == 2 else "01")

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay(1, 2, 1)
        with self.assertRaises(ValueError):
            replay(1, 1, 1, -1)
