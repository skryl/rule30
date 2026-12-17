import unittest

from research.compass_growth.counter_race_rebound.compass_growth_counter_race_rebound import (
    BACK, BEGIN, CREDIT, D0, D1, D2, DRAIN, GROW, HOT, REFILL, STOP, TABLE,
    Change, Watch, encode, observe, replay, route, tick,
)
from research.compass_growth.counter_race_bridge.compass_growth_counter_race_bridge import periodic
from research.two_ray.overview.two_ray import State, validate


class TestRebound(unittest.TestCase):
    def test_split(self):
        depth = 16000
        mask = (1 << (depth+12))-1
        for x in (0, 1, 4):
            for y in (0, 1, 7):
                row = encode(x, y, depth)
                self.assertEqual(row & mask, encode(x, 0, depth) & mask)
                self.assertEqual(row & ~mask, encode(0, y, depth) & ~mask)
                self.assertEqual(row >> (depth+11) & 1, int(x > 0))
                end = depth+13+429*y
                self.assertEqual(row >> end, 7)
                if not x:
                    self.assertEqual(row, periodic(12-depth, end) | (7 << end))

    def test_x_contacts(self):
        validate(TABLE, State(0, 0, 0))
        for x in range(1, 16):
            a, b = replay(x, 0), replay(x, 3)
            self.assertEqual(a, b)
            probes = [e for e in a.events if DRAIN <= e.w.pc < GROW]
            self.assertEqual([e.tick for e in probes], [424+11*i for i in range(x)])
            self.assertEqual([e.bit for e in probes], [0]*(x-1)+[1])
            hot = (x-1) % 13 in HOT
            self.assertEqual([e.control for e in probes], [0]*(x-1)+[int(hot)])
            self.assertEqual(probes[-1].next_pc, STOP if hot else GROW)
            self.assertEqual(a.first, 444+11*(x-1) if hot else None)

    def test_quotients(self):
        for y in (*range(10), 14, 27):
            out = replay(0, y)
            self.assertEqual(out.first, 858*y+26)
            self.assertEqual(out.events[-1].tick+1, out.first)
            self.assertEqual(out.events[-1].next_pc, STOP)
            m = y
            visits, debits, credits, returns = [], [], [], []
            while True:
                t = 858*(y-m)
                visits.append((t+25, int(m > 0)))
                if not m:
                    break
                for i in range(1, m+1):
                    debits.append((t+286*i+7, 286*i+11, D0+i % 3, int(i == m)))
                    if i % 3 == 2 and i < m:
                        credits.append((t+286*i+8, 286*i+12, 1))
                q = m//3
                for i in range(q+1):
                    returns.append((t+858*(m-2*q+i)+24, 858*(q-i)-1, BEGIN if i == q else REFILL))
                m = q
            self.assertEqual([(e.tick, e.bit) for e in out.events if e.w.pc == BEGIN], visits)
            self.assertEqual([(e.tick, e.w.j+29, e.w.pc, e.bit) for e in out.events
                              if D0 <= e.w.pc <= D2], debits)
            self.assertEqual([(e.tick, e.w.j+29, e.bit) for e in out.events
                              if e.w.pc == CREDIT], credits)
            self.assertEqual([(e.tick, e.w.j, e.next_pc) for e in out.events
                              if e.w.pc == BACK], returns)
            for a, b in zip(out.events, out.events[1:]):
                pc, lag, dist = route(a.w.pc, a.w.j == -1, a.bit, a.control)
                self.assertEqual((b.w.pc, b.tick-a.tick, b.w.j-a.w.j), (pc, lag, dist))

    def test_late_cut(self):
        for y, k, i in ((9, 0, 1), (9, 0, 3), (9, 0, 5), (27, 2, 2)):
            before = replay(0, y)
            after = replay(0, y, ((k, i),))
            shorter = replay(0, i)
            t = 858*(y-y//3**k)
            at = t+286*i+7
            self.assertEqual(after.changes, (Change(at, 286*i+11, k, i),))
            self.assertEqual(after.first, t+shorter.first)
            self.assertEqual([e for e in before.events if e.tick < at],
                             [e for e in after.events if e.tick < at])
            old = next(e for e in before.events if e.tick == at)
            new = next(e for e in after.events if e.tick == at)
            self.assertEqual((old.w, old.bit), (new.w, 0))
            self.assertNotEqual(old.next_pc, BACK)
            self.assertEqual((new.bit, new.next_pc), (1, BACK))
            self.assertEqual([e._replace(tick=e.tick-t) for e in after.events if e.tick >= at],
                             [e for e in shorter.events if e.tick >= at-t])

    def test_two_cuts(self):
        original = replay(0, 24)
        first = replay(0, 24, ((0, 17),))
        both = replay(0, 24, ((0, 17), (1, 2)))
        self.assertEqual((original.first, first.first, both.first), (20618, 14612, 12038))
        self.assertEqual(both.changes, (Change(4869, 4873, 0, 17), Change(10875, 583, 1, 2)))
        self.assertEqual([e for e in first.events if e.tick < 10875],
                         [e for e in both.events if e.tick < 10875])
        self.assertFalse(any(e.tick == 10875 for e in original.events))
        self.assertEqual([e.tick for e in both.events if e.w.pc == BEGIN], [25, 10321, 12037])
        self.assertEqual([e.tick for e in both.events if e.w.pc == CREDIT],
                         [286*i+8 for i in range(2, 17, 3)])

    def test_speed_and_bounds(self):
        for pc in range(len(TABLE)):
            for j in (-1, 0, 99):
                for bit in (0, 1):
                    for ctl in (0, 1):
                        nxt, lag, d = route(pc, j == -1, bit, ctl)
                        self.assertTrue(1 <= lag <= 1161)
                        self.assertLessEqual(abs(d), lag)
                        w = Watch(pc, j)
                        for _ in range(lag):
                            v = tick(w, bit, ctl)
                            self.assertLessEqual(abs(v.j-w.j), 1)
                            self.assertLessEqual(abs(v.rest), v.wait)
                            w = v
                        self.assertEqual(w, Watch(nxt, j+d))

    def test_invalid(self):
        for cuts in (((0, 0),), ((0, 3),), ((1, 2),), ((0, 2), (0, 1))):
            with self.assertRaises(ValueError):
                replay(0, 3, cuts)
        with self.assertRaises(ValueError):
            replay(1, 4, ((0, 2),))
        with self.assertRaises(ValueError):
            replay(-1, 3)
        with self.assertRaises(ValueError):
            observe(0, 1, 0)


if __name__ == "__main__":
    unittest.main()
