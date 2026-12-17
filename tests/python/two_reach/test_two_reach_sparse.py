from itertools import product
from unittest import TestCase

from research.double.live_grid.double_live_grid import Instruction as I, State
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two_reach.pool.two_reach_pool import catalog
from research.two_reach.sparse.two_reach_sparse import ROTATE, cell, overhead, patch, prefix, replay, schedule

COUNTDOWN = I("decX", 0, 1), I("halt")


class OnceTest(TestCase):
    def test_raw(self):
        for x, n, hits in ((0, 6, (247,)), (1, 6, (520,)), (5, 6, ()), (5, 8, (780,))):
            w, ends = schedule(COUNTDOWN, State(0, x, 0), n)
            r = replay(w)
            self.assertEqual(r.commands, w)
            self.assertEqual(r.hits, hits)
            for h, k in enumerate(ends):
                self.assertLessEqual(65*(h+1), 13*k)
                self.assertLessEqual(13*k, 65*(h+1)+overhead(2))
                self.assertEqual(r.packets[k], PACKETS[0 if h > x else 4])

    def test_exhaustive_small_tables(self):
        # Compare the twelve-site probe with the source directly. Every ordinary tick in three full stages is sampled.
        for p in product(catalog(2), repeat=2):
            s = State(0, 1, 0)
            u, ends = schedule(p, s, 3)
            r = replay(u)
            self.assertEqual(r.commands, u)
            self.assertLessEqual(len(r.hits), 1)
            for k in ends:
                self.assertEqual(any(t < 13*k for t in r.hits), p[s.pc].kind == "halt")
                s = s.step(p)

    def test_independent_registers(self):
        p = I("decY", 1, 2), I("decX", 0, 1), I("halt")
        for x, y in product(range(2), repeat=2):
            s = State(0, x, y)
            u, ends = schedule(p, s, 4)
            r = replay(u)
            self.assertEqual(len(r.hits), int(y <= x))
            if y <= x:
                self.assertTrue(13*ends[2*y] <= r.hits[0] < 13*ends[2*y+1])

    def test_prefix_and_patch(self):
        s = State(0, 5, 2)
        w, _ = schedule(COUNTDOWN, s, 8)
        short, _ = schedule(COUNTDOWN, s, 4)
        self.assertEqual(w[:len(short)], short)
        for i in (-411, -201, -95, -94, -10, -1, 0, 7, 8, 25):
            self.assertEqual(cell(COUNTDOWN, s, i), prefix(w)[i])
        # Cutting off after 4 stages misses a later hit. No algorithm
        # choosing a last occupied stage is assumed by the encoder.
        cut = patch(short)
        no_more = short+(ROTATE,)*60
        self.assertEqual(replay(no_more, row=cut, backend="python").hits, ())
        # Y=2 admits an extra hypothetical DEC Y clause at depth 3.
        self.assertEqual(replay(w, row=patch(w)).hits, (910,))
        self.assertEqual(replay(w, row=patch(w)), replay(w))
        self.assertEqual(patch(no_more).data[-len(cut.data):], cut.data)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            schedule(COUNTDOWN, State(0, 0, 0), -1)
        with self.assertRaises(ValueError):
            schedule(COUNTDOWN, State(2, 0, 0), 2)
