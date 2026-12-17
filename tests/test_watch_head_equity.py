import unittest

from research.general.orbits import orbits
from research.watch_head.equity import watch_head_equity as eq
from research.general.rule30.rule30 import Row
from research.watch_head.equity.watch_head_equity import State, replay


class Equity(unittest.TestCase):
    def test_preparation_and_tails(self):
        p = ('10', '01', '00')
        x = eq.seed(2, 1, p)
        y = eq.seed(0, 0)
        self.assertEqual((x.left, x.right), (y.left, y.right))
        self.assertEqual((len(x.left), len(x.right)), (10096, 372))
        raw = eq.raw(2, p)
        t = State(2, 1, 2).time
        window = (t, x.start-10096, len(x.data)+10096+372)
        _, (actual,) = orbits.sample(raw, [window])
        self.assertEqual(actual, x.left[::-1]+x.data+x.right)

    def test_decoder_needs_no_input(self):
        for u, v in ((0, 0), (1, 0), (2, 2), (4, 3)):
            row = eq.seed(u, v)
            self.assertEqual(eq.decode(row), State(u, v, u))
            larger = Row(row.data+row.right*3, row.start, row.left, row.right)
            self.assertEqual(eq.decode(larger), State(u, v, u))

    def test_countdown_and_choice(self):
        _, t = replay(5, 1, ('00', '11'), steps=8)
        self.assertEqual(t[:5], [State(5, v, 5) for v in range(1, 6)])
        self.assertEqual(t[5:], [State(7, 5, 6), State(7, 6, 6),
                                 State(7, 7, 6), State(8, 7, 7)])
        self.assertEqual([b.time-a.time for a, b in zip(t, t[1:])],
                         [46]*4+[3818, 46, 46, 3818])

    def test_all_pairs(self):
        _, t = replay(0, 0, ('11', '00', '01', '10'), steps=9)
        self.assertEqual([s.u for s in t if not s.gap], [0, 1, 3, 4, 5])

    def test_periodic_continuation(self):
        _, t = replay(0, 0, steps=10)
        self.assertEqual([s.u for s in t if not s.gap], [0, 1, 3, 4, 6])

    def test_last_write(self):
        _, a = replay(1, 0, ('01',), steps=3)
        _, b = replay(1, 0, ('01',), steps=3, flip=(1, 'boost'))
        self.assertEqual(a[:2], b[:2])
        self.assertEqual(a[-1], State(2, 2, 2))
        self.assertEqual(b[-1], State(3, 2, 2))
        self.assertEqual(a[-1].time, b[-1].time)
        self.assertEqual(a[-1].time-a[0].time+2, 3912)

    def test_clear_gain(self):
        _, a = replay(0, 0, ('00',), steps=2)
        _, b = replay(0, 0, ('00',), steps=2, flip=(0, 'suppress'))
        self.assertEqual(a[-1], State(2, 1, 1))
        self.assertEqual(b[-1], State(1, 1, 1))

    def test_early_flag(self):
        _, t = replay(3, 0, ('01', '00'), steps=3, flip=(0, 'bypass'))
        self.assertEqual(t, [State(3, 0, 3), State(1, 0, 4),
                             State(1, 1, 4), State(3, 1, 5)])

    def test_python_cone(self):
        a = replay(0, 0, ('00',), steps=2, backend='python')
        b = replay(0, 0, ('00',), steps=2)
        self.assertEqual(a[1], b[1])

    def test_reject(self):
        for u, v in ((0, 1), (-1, 0), (1, -1)):
            with self.assertRaises(ValueError):
                eq.seed(u, v)
        with self.assertRaises(ValueError):
            eq.seed(1, 0, ('00', '2'))
        for change in ((1, 'boost'), (0, 'bypass'), (0, 'suppress')):
            with self.assertRaises(ValueError):
                replay(0, 0, ('01',), steps=1, flip=change)


if __name__ == '__main__':
    unittest.main()
