from itertools import product
from unittest import TestCase
from unittest.mock import patch

from research.double.live_grid.double_live_grid import Instruction as I, State
from research.two.column.two_column import IDLE, replay, wire
from research.two.column_machine.two_column_machine import (_live, _repeats, four_layout, four_schedule,
                                layout, triple_layout)
from research.two_reach.pool.two_reach_pool import _extend, prefixes


TRANSFER = (I("incX", 1), I("decY", 0, 2), I("decX", 1, 3), I("halt"))


class Height(TestCase):
    def test_skipping_repeats(self):
        self.assertTrue(_repeats(0, (("incX", 1), ("incY", 0))))
        self.assertTrue(_repeats(0, (("zeroX", 1), ("incY", 0))))
        self.assertTrue(_repeats(0, (("incY", 1), ("decY", 0))))
        self.assertFalse(_repeats(0, (("zeroX", 1), ("incX", 0))))
        self.assertFalse(_repeats(0, (("incX", 1), ("decY", 0))))
        self.assertTrue(_repeats(0, (("zeroX", 1), ("incX", 1))))

    def test_check_against_unsimplified_sieve(self):
        for h in range(4):
            self.assertEqual(four_layout(0, 2)[h], layout(4, 0, 2, h))
        for b in (2, 4):
            for pc in range(3):
                # Compare live prefixes with repeat pruning *disabled*.
                frontier = prefixes(3, pc, 0)
                for jobs in triple_layout(pc, b):
                    self.assertEqual(len(jobs), sum(v.rows[v.place[0]] & 1 for v in frontier))
                    frontier = [v for p in frontier for v in _extend(3, p) if _live(v, b)]

    def test_delayed_final_trial(self):
        with patch.object(State, "step", side_effect=AssertionError("source executed")):
            u, ends = four_schedule(TRANSFER, State(0, 1, 1))
        self.assertEqual((len(u), ends[-1]), (4653, 60489))
        self.assertEqual(len(ends), 80)
        self.assertEqual(ends[10]-ends[9], 13)  # empty stage
        self.assertEqual(ends[11]-ends[10], 13*13)
        self.assertEqual(u[-68:], (IDLE,)*68)
        t = replay(u)
        self.assertEqual(t.hits, (59437,))
        self.assertEqual(t.column, wire(u)+"1"*21)

    def test_sources(self):
        # Read semantic outcomes from every issued trial. The independent
        # source trace verifies both halts and continuing loops.
        tables = (TRANSFER, (I("incY", 1), I("decY", 0, 2), I("incX", 2), I("halt")),
                  (I("decY", 0, 2), I("decX", 1, 0), I("halt"), I("incY", 0)))
        for p, x, y in product(tables, range(2), range(2)):
            s = State(0, x, y)
            u, ends = four_schedule(p, s)
            hits = [13*i+1 for i, trial in enumerate(u) if all(trial)]
            self.assertLessEqual(len(hits), 1)
            for end in ends:
                self.assertEqual(any(t < end for t in hits), p[s.pc].kind == "halt")
                s = s.step(p)
        with self.assertRaises(ValueError):
            four_schedule(TRANSFER[:-1], State(0, 0, 0))
