import unittest

from research.compass_growth.counter_race.compass_growth_counter_race import bit
from research.compass_growth.counter_race_cancel.compass_growth_counter_race_cancel import meet, replay as compare
from research.compass_growth.counter_race_feedback.compass_growth_counter_race_feedback import encode, machine, replay, start, visit
from research.compass_growth.counter_stop.compass_growth_counter_stop import LEFT
from research.general.orbits.orbits import EXE, sample
from research.two_ray.overview.two_ray import State, validate


HOT = {0, 1, 3, 5, 9, 10}


class TestFeedback(unittest.TestCase):
    def test_fields(self):
        a, b, c = encode(1, 1, 2), encode(1, 4, 2), encode(1, 1, 7)
        self.assertEqual(a.start, start(1, 2))
        self.assertEqual(a.left, LEFT)
        self.assertEqual(a.right, "0")
        self.assertEqual(a.data[:-a.start], b.data[:-b.start])
        self.assertEqual(a.data[-a.start:], c.data[-c.start:])

    def test_transport(self):
        for y in range(13):
            row = encode(0, 0, y, alone=True)
            t = visit(0, y)
            self.assertEqual(row[4-t], 0)
            self.assertEqual(row[5-t], 1-bit(17-t))
            _, (pins, target) = sample(row, [(t, 4, 2), (t+11, 6, 11)], "python")
            self.assertEqual(pins, str(int(y in HOT))+"1")
            self.assertEqual(target, "010101000"+str(int(y not in HOT))+"1")

    def test_mismatch(self):
        for p, x in ((0, 1), (1, 0), (1, 4), (4, 2)):
            for y in (0, 5, 8):
                r = replay(p, x, y, backend="python")
                self.assertEqual(len(r.events), min(p, x)+1)
                self.assertEqual(r.first, meet(min(p, x))+(34 if p < x else 23))
                self.assertEqual(r.events[-1].result, State(p+15, max(0, x-p-1), y))
                self.assertEqual(r.markers, 0)

    def test_ordinary(self):
        for p in (0, 1, 2):
            table = machine(p)
            self.assertEqual(len(table), 32+p)
            validate(table, State(0, 0, 0))
            for y in range(13):
                r = replay(p, p, y, backend="python")
                self.assertEqual(r.first, visit(p, y)+20 if y in HOT else None)
                self.assertEqual(r.markers, 12+y)
                self.assertIsNone(r.edit)
                self.assertEqual(r.events[0].state, State(0, p, y))
                self.assertTrue(all(e.state.step(table) == e.result for e in r.events))
                self.assertEqual(len(r.events), p+y+2+(y not in HOT))
                self.assertEqual(r.events[p].pins, "10001001")
                self.assertTrue(all(e.pins == "0001" for e in r.events[p+1:p+1+y]))
                self.assertEqual(r.events[p+y+1].pins, "1101" if y in HOT else "0101")

    def test_individually_quiet(self):
        self.assertIsNone(compare(1, 1, legs=1).first)
        for y in (0, 2, 13, 23, 40):
            a = replay(1, 1, y, alone=True, legs=1)
            b = replay(1, 1, y)
            self.assertGreater(a.through, visit(1, y)+100)
            self.assertIsNone(a.first)
            self.assertEqual(b.first, visit(1, y)+20 if y % 13 in HOT else None)

    def test_interventions(self):
        for p, y in ((0, 0), (1, 3), (1, 31), (2, 40)):
            a = replay(p, p, y)
            b = replay(p, p, y, flip=4)
            c = replay(p, p, y, flip=5)
            self.assertEqual(b.first, a.first-3)
            self.assertTrue(c.first is None or a.first < c.first)
            self.assertEqual(c.edit, (visit(p, y), 5))

    def test_growth(self):
        r = replay(1, 1, 28, legs=2)
        self.assertIsNone(r.first)
        self.assertEqual(r.events[31].result, State(17, 1, 0))
        self.assertEqual(r.events[-1].result, State(17, 3, 0))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay(1, 1, -1)
        for opts in ({"flip": 4}, {"legs": -1}, {"flip": 3}):
            with self.assertRaises(ValueError):
                replay(2, 1, 0, **opts)

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_native(self):
        for y, opts in ((2, {"legs": 1}), (3, {"alone": True}), (3, {"flip": 4}), (13, {})):
            a = replay(1, 1, y, backend="python", **opts)
            b = replay(1, 1, y, backend="scalar", **opts)
            self.assertEqual((a.events, a.first, a.markers), (b.events, b.first, b.markers))
