import random
import unittest
from itertools import islice

from research.compass_growth.counter_race_bridge.compass_growth_counter_race_bridge import (
    COLLECT, LAST, MORE_X, MORE_Y, PAY, STOP, TABLE, X, Y, Watch, encode,
    replay, scan, tick, ticks,
)
from research.two_ray.overview.two_ray import State, validate


class TestBridge(unittest.TestCase):
    def test_disjoint(self):
        validate(TABLE, State(0, 0, 0))
        for companion in (False, True):
            rows = {(x, y): encode(x, y, 4, companion) for x in range(5) for y in range(5)}
            self.assertEqual(len({r.port for r in rows.values()}), 1)
            for (x, y), r in rows.items():
                cut = r.ray + r.launch
                lo = rows[x, 0]
                hi = rows[0, y]
                self.assertEqual((r.row ^ lo.row) & ((1 << cut)-1), 0)
                self.assertEqual(r.row >> cut, hi.row >> (hi.launch+hi.ray))
                self.assertEqual(r.release, 858*x+1+22*4+6)

    def test_all_visits(self):
        for x in range(5):
            for y in range(x, 7):
                out = replay(x, y, 6, legs=0)
                if x == y:
                    self.assertEqual(out.events[-1].w.pc, STOP)
                    self.assertEqual(out.events[-1].tick, 858*x+2)
                else:
                    q = y-x
                    last = out.events[-1]
                    self.assertEqual((last.w.pc, last.tick), (X, 858*x+286*q+2))
                    self.assertEqual((last.w.left, last.w.reader, last.w.right), (0, 286*q, 286*q))
                    debits = [e for e in out.events if e.w.pc in (LAST, COLLECT)]
                    self.assertEqual([e.read for e in debits], [0]*q+[1])
                    self.assertEqual([e.w.reader for e in debits], [286*i for i in range(q+1)])
                    credits = [e for e in out.events if e.w.pc == PAY]
                    self.assertEqual([e.read for e in credits], [1]*q)
                    self.assertEqual([e.w.reader for e in credits], [286*i+1 for i in range(q)])

    def test_companion(self):
        for x, y in ((0, 1), (1, 2), (2, 7), (5, 10)):
            a, b = encode(x, y), encode(x, y, companion=True)
            _, u, _ = next(islice(ticks(a), a.launch, None))
            _, v, _ = next(islice(ticks(b), b.launch, None))
            self.assertEqual(u ^ v, 1 << a.ray)
            going = replay(x, y)
            stop = replay(x, y, companion=True)
            self.assertEqual(replay(x, y, companion=True, flip=True), going)
            self.assertEqual(replay(x, y, flip=True), stop)
            first = next(e for e in going.events if e.w.pc == LAST)
            second = next(e for e in stop.events if e.w.pc == LAST)
            self.assertEqual(first.w, second.w)
            self.assertEqual((first.tick, first.next_pc, second.next_pc), (a.launch, PAY, STOP))

    def test_growth(self):
        result = replay(3, 7, legs=14)
        bonuses = [e for e in result.events if e.w.pc in (MORE_X, MORE_Y)]
        self.assertEqual([e.w.pc for e in bonuses], [MORE_Y, MORE_X]*7)
        self.assertEqual([e.w.right-e.w.left for e in bonuses], [286*i for i in range(4, 18)])
        w = result.events[-1].w
        self.assertEqual((w.pc, w.reader, w.right-w.left), (X, w.right, 286*18))
        # A carry cannot move a pebble that is not at the reader.
        for act in (-2, 2):
            u = Watch(PAY, act, 1, 5, 1, 7)
            v = tick(u, None)
            self.assertEqual((v.left, v.right), (1, 7))
            self.assertEqual(abs(v.reader-u.reader), 1)

    def test_transit(self):
        rng = random.Random(797)
        for x, y in ((0, 0), (1, 1), (1, 2), (2, 5)):
            for flip in (False, True):
                bit, reports = scan(encode(x, y, 8), flip, east=lambda _: rng.getrandbits(97))
                self.assertEqual(bit, int(x == y) ^ flip)
                self.assertIsNone(reports)

    def test_full_trace(self):
        # The X=0 physical installation also accepts arbitrary Y fields.
        # Budget 0 omits the common padded-width bound and keeps the direct
        # stationary replay short.
        layout = encode(0, 3, 0, full=True)
        self.assertEqual(scan(layout), (0, ()))
        self.assertEqual(scan(layout, True, east=lambda t: 7331*t), (1, (82479,)))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            encode(4, 5, 3)
        with self.assertRaises(ValueError):
            replay(3, 2)
        with self.assertRaises(ValueError):
            replay(4, 4, companion=True)
        with self.assertRaises(ValueError):
            replay(1, 2, legs=-1)


if __name__ == "__main__":
    unittest.main()
