from itertools import product
from pathlib import Path
import re
from unittest import TestCase

from research.double.live_grid.double_live_grid import Instruction as I, State
from research.general.orbits.orbits import sample
from research.two_feedback.five.two_feedback_five import PACKETS, evaluate
from research.two_feedback.full.two_feedback_search import path
from research.two_reach.first.two_reach_first import dense
from research.two_reach.monitor.two_reach_monitor import BLOCK
from research.two_reach.race import two_reach_race as race


def first(job, horizon):
    state = job.state
    for h in range(horizon+1):
        if job.program[state.pc].kind == "halt":
            return h
        state = state.step(job.program)
    return None


def expected(x, y, horizon):
    a, b = first(x, horizon), first(y, horizon)
    if a is None:
        return 0 if b is None else 2
    if b is None:
        return 1
    return 4 if a <= b else 3


def simple(kind):
    return race.Job((I(kind),), State(0, 0, 0), 1)


class RaceTest(TestCase):
    def test_order_and_equality(self):
        jobs = [race.Job((I(kind, 0, 1), I("halt")), State(0, a, a), 2)
                for kind, a in product(("decX", "decY", "halt", "incX"), range(2))]
        for plan, start in ((race.ORDER, 0), (race.EQUALITY, 4)):
            common = race.schedule(jobs[0], jobs[0], 3, plan)[1]
            for x, y in product(jobs, repeat=2):
                word, stops = race.schedule(x, y, 3, plan)
                self.assertEqual(stops, common)
                prev, s = 0, start
                for h, n in enumerate(stops):
                    self.assertEqual(word[n-5:n], (0,)*5)
                    s = evaluate(word[prev:n], s)
                    prev = n
                    if plan == race.ORDER:
                        self.assertEqual(s, expected(x, y, h))
                    else:
                        a, b = first(x, h), first(y, h)
                        self.assertEqual(s, 0 if a is not None and a == b else 4)

    def test_noncommutation_on_one_cone(self):
        x = race.Job((I("decX", 0, 1), I("halt")), State(0, 1, 0), 2)
        y = race.Job((I("decY", 0, 1), I("halt")), State(0, 0, 0), 2)
        self.assertEqual(race.trace(x, y, 3), (0, 2, 3, 3))
        self.assertEqual(race.trace(y, x, 3), (0, 1, 4, 4))

    def test_raw_predicates(self):
        plans = []
        for g, (t, i) in enumerate(zip(race.DATES, race.TAPS)):
            self.assertLessEqual(t, 29)
            self.assertIn(t+i-57+6*t//13, range(8))
            for s in range(5):
                rows, sizes, plan = path((PACKETS[s] << 57) | BLOCK[0], 65, t)
                plans.append(plan)
                self.assertGreater(sizes[-1], i)
                self.assertEqual(rows[-1] >> i & 1, g >> s & 1)
        source = (Path(__file__).resolve().parents[3]/"Rule30"/"TwoReachRaceTaps.lean")
        self.assertEqual(plans, re.findall(r'"([13]*)"', source.read_text()))

    def test_same_row_all_tests(self):
        for x, y in product((simple("halt"), simple("incX")), repeat=2):
            word, stops = race.schedule(x, y, 1)
            row = dense(word, 0)
            taps = sorted((t, t+i-57, g)
                          for g, (t, i) in enumerate(zip(race.DATES, race.TAPS)))
            probes = [(39*(m-5)+t, -18*(m-5)+j, 1)
                      for m in stops for t, j, _ in taps]
            _, raw = sample(row, probes)
            self.assertEqual(tuple(map(int, raw)),
                             tuple(g >> expected(x, y, h) & 1
                                   for h in range(2) for _, _, g in taps))
            for j in (row.start, -58, -57, -1, 0, 7, 8):
                self.assertEqual(race.cell(x, y, j), row[j])

    def test_all_tick_alarm(self):
        for x, y in product((simple("halt"), simple("incX")), repeat=2):
            for p, s, mask, accepts in (
                (race.ORDER, 0, 18, expected(x, y, 0) in (1, 4)),
                (race.EQUALITY, 4, 1, first(x, 0) == first(y, 0) == 0),
            ):
                row, t = race.station(x, y, 0, p, s, mask)
                self.assertEqual(race.alarm(row, t), (t,) if accepts else ())

    def test_bounds(self):
        self.assertEqual([race.Shape(m, 0, 2).limit() for m in range(1, 6)],
                         [1, 3, 6, 80, 1510])
        with self.assertRaises(ValueError):
            race.Shape(6, 0, 1).limit()
        with self.assertRaises(ValueError):
            race.Job((I("halt"),), State(0, 2, 0), 2)
        with self.assertRaises(ValueError):
            race.schedule(simple("halt"), simple("halt"), -1)
