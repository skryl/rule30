import unittest

from research.compass_growth.counter_race_division.compass_growth_counter_race_division import encode, labels, machine, plan, replay, times, visit
from research.compass_growth.counter_race_cancel.compass_growth_counter_race_cancel import meet
from research.compass_growth.counter_stop.compass_growth_counter_stop import LEFT
from research.general.orbits.orbits import EXE
from research.two_ray.overview.two_ray import State, validate


DIGITS = {1, 3, 7, 8, 11, 12}


class TestDivision(unittest.TestCase):
    def test_table(self):
        for p in range(5):
            table = machine(p)
            validate(table, State(0, 0, 0))
            self.assertEqual(len(table), 36+p)
            self.assertEqual({op for op, *_ in table}, {"decX", "decY", "incX", "incY", "halt"})

    def test_schedule(self):
        for y in range(60):
            intervals = tuple(plan(y))
            self.assertEqual(intervals[-1].count, 0)
            self.assertEqual(intervals[-1].stride, 1)
            self.assertTrue(all(w.origin % 13 == 2 for w in intervals))
            timeline = times(0, intervals)
            self.assertTrue(all(t+45 <= visit(0, w.origin) for t, w in zip(timeline, intervals)))
            for i in range(0, len(intervals)-1, 2):
                d, x, nxt = intervals[i:i+3]
                self.assertEqual((d.stride, x.stride), (1, 13))
                self.assertEqual(d.count//13, x.count)
                self.assertEqual(x.count, nxt.count)
                self.assertEqual(x.end % 13, 2)

    def test_fields_and_crop(self):
        a, b, c = encode(0, 0, 13), encode(0, 1, 13), encode(0, 0, 2)
        self.assertEqual(a.left, LEFT)
        self.assertEqual(a.right, "0")
        self.assertEqual(a.data[:-a.start], b.data[:-b.start])
        self.assertEqual(a.data[-a.start:], c.data[-c.start:])
        small = encode(0, 0, 13, lo=-2500)
        self.assertEqual(small.start, -2500)
        self.assertEqual(small.data, a.data[small.start-a.start:])
        self.assertEqual(replay(0, 0, 2, full=True), replay(0, 0, 2))

    def test_mismatch(self):
        for p, x in ((0, 2), (2, 0), (1, 3), (4, 2)):
            a = replay(p, x, 26)
            self.assertEqual(a.first, meet(min(p, x))+(23 if x < p else 34))
            self.assertEqual(a.sockets, ())
            self.assertEqual(a.events[-1].result, State(p+19, max(0, x-p-1), 26))

    def test_digit_law(self):
        table = machine(1)
        for y in list(range(14))+[26, 28, 31, 54, 65, 84, 90, 110, 130, 164, 171]:
            a = replay(1, 1, y, backend="python")
            self.assertIsNone(a.edit)
            self.assertTrue(all(e.state.step(table) == e.result for e in a.events))
            self.assertEqual(a.events[0].state, State(0, 1, y))
            slots = tuple(plan(y))
            i, q = 0, y
            while q and q % 13 not in DIGITS:
                i += 2
                q //= 13
            self.assertEqual(len(a.sockets), i+1)
            self.assertTrue(all(pins == "0101" for _, pins in a.sockets[:-1]))
            self.assertEqual(a.sockets[-1][1], "1101" if q else "0101")
            self.assertEqual(a.first, visit(1, slots[i].end)+20 if q else None)

    def test_repeated_return(self):
        p = 1
        a, b = replay(p, p, 169), replay(p, p, 338, legs=2)
        self.assertEqual(a.first, 5625)
        self.assertEqual(len(a.events), 232)
        self.assertEqual(len(a.sockets), 5)
        self.assertEqual(a.sockets[-1], (5605, "1101"))
        self.assertEqual([e.state.y for e in a.events if e.state.pc == labels(p)[0]], [169, 13, 1])
        self.assertIsNone(b.first)
        self.assertEqual(len(b.sockets), 7)
        self.assertEqual(b.events[-1].result, State(p+20, 3, 0))

    def test_interventions(self):
        for y in (2, 13, 26, 169):
            a = replay(1, 1, y)
            for i, (t, pins) in enumerate(a.sockets):
                if pins == "0101":
                    edit = replay(1, 1, y, flip=(i, 8))
                    self.assertEqual(edit.first, t+31)
                    self.assertEqual(edit.edit, (t+15, 8))
                else:
                    edit, delay = (replay(1, 1, y, flip=(i, j)) for j in (4, 5))
                    self.assertEqual(edit.first, t+17)
                    self.assertTrue(delay.first is None or t+20 < delay.first)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            encode(0, 0, -1)
        for opts in ({"flip": (0, 3)}, {"legs": -1}, {"flip": (1, 8)}):
            with self.assertRaises(ValueError):
                replay(0, 0, 0, **opts)

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_native(self):
        for y, opts in ((26, {"legs": 1}), (169, {}), (13, {"flip": (1, 8)})):
            a = replay(1, 1, y, backend="python", **opts)
            b = replay(1, 1, y, backend="scalar", **opts)
            self.assertEqual((a.first, a.events, a.sockets), (b.first, b.events, b.sockets))
