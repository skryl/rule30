from itertools import product
from unittest import TestCase
from unittest.mock import patch

from research.double.live_grid.double_live_grid import Instruction as I, State
from research.two.column.two_column import IDLE, prescribe, replay, wire
from research.two.column_machine.two_column_machine import capacity, cell, complete_pair, layout, pair_schedule, schedule
from research.two_reach.pool.two_reach_pool import catalog

COUNTDOWN = I("decX", 0, 1), I("halt")


class StationaryMachine(TestCase):
    def test_all_two_label_tables(self):
        # Exercise every program, starting PC and binary operand pair.
        for p in product(catalog(2), repeat=2):
            for pc, x, y in product(range(2), repeat=3):
                s = State(pc, x, y)
                u, ends = pair_schedule(p, s)
                self.assertEqual(ends, (26, 117, 156))
                trace = replay(u)
                self.assertEqual(trace.column, wire(u)+"1"*21)
                self.assertLessEqual(len(trace.hits), 1)
                for end in ends:
                    self.assertEqual(any(t < end for t in trace.hits), p[s.pc].kind == "halt")
                    s = s.step(p)

    def test_closed_schedule(self):
        # Compare the late path formulas with the original independent sieve.
        for q, b in product(range(2), (1, 2, 5)):
            for op in catalog(2):
                p = [I("halt"), I("halt")]
                p[q] = op
                for x in range(b):
                    s = State(q, x, b-x-1)
                    u, ends = pair_schedule(p, s, b)
                    self.assertEqual(len(ends), b+1)
                    expected = []
                    for h in range(b+1):
                        expected.extend(job.trial(p, s.x, s.y) for job in layout(2, q, b, h))
                        expected.append(IDLE)
                    self.assertEqual(u, tuple(expected))
                    self.assertEqual(schedule(p, s, b+4, b)[0], u+(IDLE,)*3)

    def test_firing_date(self):
        for q, k, axis in product((0, 1), (1, 4, 9), ("X", "Y")):
            r = 1-q
            p = [I("halt"), I("halt")]
            p[q] = I("dec"+axis, q, r)
            for b in (k+1, 2*k+1):
                u, _ = pair_schedule(p, State(q, k, k), b)
                self.assertEqual(replay(u).hits, (39*k+(79 if axis == "X" else 92),))

    def test_complete_pair(self):
        with patch.object(State, "step", side_effect=AssertionError("source executed")):
            for n in (0, 1, 2, 3, 7, 16, 31):
                s = State(0, n, 0)
                b = capacity(s)
                u, ends = pair_schedule(COUNTDOWN, s)
                self.assertEqual(len(u), 3*b+6)
                self.assertEqual(ends[-1], 39*b+78)
                row = complete_pair(COUNTDOWN, s)
                self.assertEqual((row.left, row.right), ("01", "0"))
                self.assertEqual(len(row.data), 156*b+313)
                self.assertEqual(row, prescribe(wire(u)))
                (hit,) = replay(u).hits
                self.assertTrue(ends[n] <= hit < ends[n+1])
        with self.assertRaises(ValueError):
            complete_pair(COUNTDOWN+(I("halt"),), State(0, 0, 0))

    def test_one_column_for_all_depths(self):
        s = State(0, 5, 0)
        pre, _ = schedule(COUNTDOWN, s, 6)
        u, ends = schedule(COUNTDOWN, s, 8)
        self.assertEqual(ends, (26, 117, 156, 195, 234, 273, 312, 351))
        self.assertEqual(u[:len(pre)], pre)
        self.assertFalse(replay(pre).hits)
        self.assertEqual(replay(u, backend="python").hits, (274,))
        row = prescribe(wire(u))
        for i in (-342, -271, -120, -15, -2, -1, 0, 1, 30):
            self.assertEqual(cell(COUNTDOWN, s, i), row[i])

    def test_data_separation(self):
        x = State(0, 1, 0)
        y = State(0, 5, 0)
        with patch.object(State, "step", side_effect=AssertionError("source executed")):
            u, a = schedule(COUNTDOWN, x, 6, 8)
            v, b = schedule(COUNTDOWN, y, 6, 8)
        self.assertEqual(a, b)
        self.assertEqual(replay(u).hits, (118,))
        self.assertEqual(replay(v).hits, ())
        differences = {i % 13 for i, (l, r) in enumerate(zip(wire(u), wire(v))) if l != r}
        self.assertEqual(differences, {4})

    def test_three_labels(self):
        p = I("decY", 1, 2), I("decX", 0, 1), I("halt")
        for x, y in product(range(2), repeat=2):
            u, ends = schedule(p, State(0, x, y), 4)
            r = replay(u)
            self.assertEqual(len(r.hits), int(y <= x))
            if y <= x:
                self.assertTrue(ends[2*y] <= r.hits[0] < ends[2*y+1])

    def test_capacity(self):
        self.assertEqual(capacity(State(0, 0, 0)), 2)
        self.assertEqual(capacity(State(0, 0, 8)), 16)
        with self.assertRaises(ValueError):
            schedule(COUNTDOWN, State(0, 1, 2), 1, 2)
        with self.assertRaises(ValueError):
            layout(2, 0, 0, 1)
