import unittest

from research.general.tapped_mux.tapped_mux import LONG, PERIOD, SEED, replay, selected, six, targets


class TestTappedMux(unittest.TestCase):
    def test_unedited(self):
        x, y = replay()
        self.assertEqual([v.time for v in x],
                         [350340, 351876, 376452, 376478, 376480, 769696])
        self.assertEqual([v.time for v in y], [v.time+LONG//2 for v in x])
        self.assertEqual((targets(x[2]), targets(y[2])), ((0, 0), (1, 1)))
        for u, v in zip(x, y):
            self.assertEqual(u.after(LONG//2), v)

    def test_following(self):
        x, y = replay(1)
        self.assertEqual(x[3].read(-22), 1)
        self.assertEqual(x[4].read(-22), 0)
        self.assertEqual(y[4].read(-22), 1)
        self.assertEqual(x[-1].time, 769696+PERIOD)

    def test_switched_programs(self):
        rows = list(selected())
        self.assertEqual(len(rows), 34)
        for a, b in zip(rows[:17], rows[17:]):
            self.assertEqual((a[1], b[1]), (1, 0))
            self.assertEqual((a[2], a[3]), (b[3], b[2]))
        self.assertEqual(len({r[2] for r in rows[:17]}), 16)

    def test_earlier_switch(self):
        a, b = list(six())
        self.assertEqual((a[0], b[0]), (0xA18, 0xA7B))
        self.assertEqual((a[1][1], b[1][1]), ((3, 1), (1, 1)))

    def test_window_boundary(self):
        for k in range(12):
            self.assertEqual(SEED.after(k).after(1000), SEED.after(k+1000))
