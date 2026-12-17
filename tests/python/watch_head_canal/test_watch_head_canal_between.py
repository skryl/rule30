import unittest

from research.watch_head_canal.between.watch_head_canal_between import COLUMNS, replay, solve, stripe


class HiddenStrip(unittest.TestCase):
    def test_lanes(self):
        for n in range(1, 9):
            for i in range(n):
                self.assertEqual(stripe(i, n), sum(((j >> i) & 1) << j for j in range(1 << n)))

    def test_forced(self):
        r = solve()
        self.assertEqual(len(r.free), 16)
        self.assertEqual((r.conflicts[39], r.conflicts[63:]), (0, (65520, 65526)))
        self.assertEqual(len(r.survivors), 10)
        self.assertEqual(r.last_difference, 11)
        normal = sum(((COLUMNS[1] >> (t % 13)) & 1) << i for i, t in enumerate(r.free))
        self.assertEqual({j ^ normal for j in r.survivors}, {0, 1, 2, 3, 24, 25, 26, 27, 30, 31})

    def test_real_strips(self):
        for n in (1, 2, 13, 141):
            self.assertTrue(replay(n, 130))

    def test_refuse_empty(self):
        with self.assertRaises(ValueError):
            replay(0)
