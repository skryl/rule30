from itertools import product
from unittest import TestCase
from unittest.mock import patch

from research.double.live_grid.double_live_grid import Instruction as I, State
from research.double.live_paths.double_live_paths import read
from research.two.column.two_column import IDLE, prescribe, replay, wire
from research.two.column_machine.two_column_machine import (complete_triple, decode_pair, layout, schedule,
                                triple_layout, triple_schedule)
from research.two_reach.pool.two_reach_pool import catalog

DRAIN = I("decX", 0, 1), I("decY", 0, 2), I("halt")
BOOST = I("incX", 1), I("decX", 1, 2), I("halt")


def matching_tables(box, ops):
    """Expand each program row independently from the emitted tests."""
    rows = []
    for pc in range(3):
        requests = [a for a in box.entries+(box.last,) if a[1] == pc]
        rows.append([op for op in ops if all(read((op,)*3, 0, 0, a) for a in requests)])
    return product(*rows)


class TestRoute(TestCase):
    def test_all_binary_inputs_and_tables(self):
        # Verify each compatible clause contributes to the expected first
        # stage at most once, then check every one of 187,500 configurations.
        ops = catalog(3)
        for pc in range(3):
            matches = {}
            for h, block in enumerate(triple_layout(pc, 2)):
                for job in block:
                    pairs = [(x, y) for x, y in product(range(2), repeat=2)
                             if all(read((), x, y, a) for a in job.xs+job.ys)]
                    self.assertTrue(pairs)
                    for p in matching_tables(job, ops):
                        for x, y in pairs:
                            self.assertTrue(all(job.trial(p, x, y)))
                            self.assertNotIn((p, x, y), matches)
                            matches[p, x, y] = h
            for p in product(ops, repeat=3):
                for x, y in product(range(2), repeat=2):
                    s = State(pc, x, y)
                    h = None
                    for j in range(6):
                        if p[s.pc].kind == "halt":
                            h = j
                            break
                        s = s.step(p)
                    self.assertEqual(matches.get((p, x, y)), h)

    def test_pruning(self):
        for pc, b in product(range(3), (1, 2)):
            jobs = triple_layout(pc, b)
            self.assertEqual(len(jobs), max(3*b, b+3))
            for h, block in enumerate(jobs):
                self.assertEqual(block, layout(3, pc, b, h))
            self.assertFalse(layout(3, pc, b, len(jobs)))
        s = State(0, 1, 1)
        a = triple_schedule(DRAIN, s)
        self.assertEqual(a, schedule(DRAIN, s, 6))

    def test_physical_inverse(self):
        for b in (2, 3):
            hits = set()
            for x, y in product(range(b), repeat=2):
                s = State(0, x, y)
                trials, stops = triple_schedule(DRAIN, s, b)
                self.assertEqual(trials[-1], IDLE)
                (date,) = replay(trials).hits
                h = x+2*y+2
                self.assertTrue(stops[h-1] <= date < stops[h])
                self.assertEqual(decode_pair(0, b, date), (x, y))
                hits.add(date)
            self.assertEqual(len(hits), b*b)
        for t in (-12, 0, 14, 10**4):
            self.assertIsNone(decode_pair(0, 2, t))

    def test_sharp(self):
        for p, b, date in ((BOOST, 1, None), (DRAIN, 2, 2107), (DRAIN, 4, 5981)):
            s = State(0, b-1, b-1)
            with patch.object(State, "step", side_effect=AssertionError("source executed")):
                u, ends = triple_schedule(p, s, b)
                row = complete_triple(p, s, b)
            self.assertEqual(row, prescribe(wire(u)))
            self.assertEqual(len(row.data), 4*ends[-1]+1)
            self.assertEqual(len(ends), max(3*b, b+3))
            (hit,) = replay(u).hits
            self.assertTrue(ends[-2] <= hit < ends[-1])
            if date is not None:
                self.assertEqual(hit, date)

    def test_silent_and_invalid(self):
        loop = I("incY", 1), I("decY", 0, 2), I("halt")
        self.assertFalse(replay(triple_schedule(loop, State(0, 1, 1))[0]).hits)
        for op in (I("bad"), I("incY", 3), I("decX", 0, 4)):
            with self.assertRaises(ValueError):
                complete_triple((op,)+DRAIN[1:], State(0, 1, 1))
        with self.assertRaises(ValueError):
            complete_triple(DRAIN[:2], State(0, 0, 0))
        with self.assertRaises(ValueError):
            triple_schedule(DRAIN, State(3, 1, 0))
        with self.assertRaises(ValueError):
            triple_schedule(DRAIN, State(1, 2, 0), 2)
