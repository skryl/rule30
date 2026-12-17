import random
import unittest

from research.compass_growth.counter_race_march.compass_growth_counter_race_march import (
    COLLECT, EAST, FIRST_WEST, HALF, STOP, TABLE, WEST, replay as old_replay,
)
from research.compass_growth.counter_race_stride.compass_growth_counter_race_stride import (
    Column, Watch, endpoint, move, panel, replay, route, tick,
)
from research.forward_loom.weave.forward_loom_weave import step
from research.two_ray.overview.two_ray import State, validate


class TestStride(unittest.TestCase):
    def test_panel(self):
        rng = random.Random(5302)
        for width in (0, 1, 2, 7, 8, 9, 45, 137, 389, 523):
            row = rng.getrandbits(width)
            screen = panel(row)
            for _ in range(20):
                self.assertEqual(screen, panel(row))
                row, screen = step(row), move(screen)

    def test_input_order(self):
        validate(TABLE, State(0, 0, 0))
        for x in range(4):
            for y in range(5):
                out = replay(x, y)
                if y <= x:
                    self.assertEqual(out.reports, (858*y+26,))
                    self.assertEqual(out.first, out.reports[0])
                    self.assertEqual(out.breaks[:2], (858*y+13, 858*y+15))
                    self.assertEqual(out.events[-1].next_pc, STOP)
                    self.assertEqual(out.events[-1].tick+1, out.first)
                else:
                    self.assertEqual(out.reports, ())
                    self.assertIsNone(out.first)
                    self.assertEqual(out.breaks[0], 858*x+51)
                    self.assertNotIn(out.breaks[0]+2, out.breaks)
                    self.assertLess(out.breaks[-1], out.breaks[0]+20)
                    scans = [e for e in out.events if e.w.pc == COLLECT]
                    self.assertEqual([e.bit for e in scans], [0]*(y-x-1)+[1])
                    self.assertEqual([e.site+25 for e in scans], [286*i for i in range(1, y-x+1)])

    def test_one_coordinate(self):
        x, y, j = 1, 3, 3
        out = replay(x, y, j)
        seen = []
        for e in out.events:
            if e.w.pc in (WEST, FIRST_WEST):
                self.assertEqual(e.w.u == 0, e.next_pc == EAST)
                self.assertIsNone(e.bit)
            if e.w.pc == EAST and e.bit == 0:
                seen.append(e)
            self.assertEqual(e.w.u, 3*e.site+max(0, e.tick-(858*x+52))-2)
        self.assertEqual([e.tick for e in seen], [endpoint(x, y-x, i) for i in range(j+1)])
        self.assertEqual([e.w.u for e in seen], [1144*((y-x) << i) for i in range(j+1)])
        self.assertTrue(all(e.site == 0 for e in seen))
        for a, b in zip(out.events, out.events[1:]):
            lag = route(a.w.pc, a.w.fresh, a.w.u == 0, a.bit)[-1]
            self.assertEqual(b.tick-a.tick, lag)
            self.assertLessEqual(abs(b.site-a.site), lag)
            self.assertTrue(1 <= lag <= 831)

    def test_same_program(self):
        for x, y, j in ((0, 0, 0), (2, 1, 0), (0, 1, 2), (1, 3, 1)):
            for flip in (False, True) if x < y else (False,):
                old, new = old_replay(x, y, j, flip), replay(x, y, j, flip)
                self.assertEqual([(e.w.pc, e.next_pc) for e in old.events],
                                 [(e.w.pc, e.next_pc) for e in new.events])

    def test_edit(self):
        for x, y, j in ((0, 1, 0), (0, 3, 1), (1, 4, 2)):
            a, b = replay(x, y, j), replay(x, y, j, True)
            t = endpoint(x, y-x, j)
            self.assertEqual(b.change, t)
            self.assertEqual([e for e in a.events if e.tick < t], list(b.events[:-2]))
            normal = next(e for e in a.events if e.tick == t)
            hot, last = b.events[-2:]
            self.assertEqual((normal.w, normal.bit, normal.next_pc), (hot.w, 0, WEST))
            self.assertEqual((hot.bit, hot.next_pc), (1, HALF))
            self.assertEqual((last.tick, last.bit, last.next_pc), (t+1, 1, STOP))
            self.assertEqual(b.breaks[len(a.breaks)], t+2)
            self.assertEqual((b.first, b.reports), (t+16, (t+2,)))
            self.assertEqual((a.first, a.reports), (None, ()))

    def test_sensor(self):
        # An arbitrary eleven-bit background with two disagreements. No date
        # or phase is provided to the detector. Check both wakeup paths.
        for lag in range(11):
            for delays, expected in (((0, 2), 13), ((0, 3, 19, 46), 46)):
                sensor = Column()
                values = [int(b) for b in "11000101000"]
                first = 38+lag
                emitted = []
                for t in range(200):
                    if t >= 11:
                        values.append(values[t-11] ^ (t-first in delays))
                    if sensor.feed(values[t])[1]:
                        emitted.append(t)
                self.assertEqual(emitted, [first+expected])

    def test_bounds(self):
        for pc in range(len(TABLE)):
            for fresh in (False, True):
                for u in (-5, 0, 23):
                    for bit in (0, 1):
                        v, lane = tick(Watch(pc, fresh, wait=0, u=u), bit)
                        self.assertTrue(0 <= v.wait <= 830)
                        self.assertEqual(v.u-u, lane)
        with self.assertRaises(ValueError):
            replay(1, 1, flip=True)
        with self.assertRaises(ValueError):
            replay(0, 3, -1)


if __name__ == "__main__":
    unittest.main()
