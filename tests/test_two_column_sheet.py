import unittest
from bisect import bisect_right
from itertools import product

from research.double.live_grid.double_live_grid import Instruction, State
from research.two.column_sheet.two_column_sheet import TRANSFER, complete, gate_limit, layout, limit, recover, replay, schedule
from research.two_reach.pool.two_reach_pool import catalog


def check_source(program, state, steps):
    for h in range(steps):
        if program[state.pc].kind == "halt":
            return h
        state = state.step(program)
    return None


class SheetTests(unittest.TestCase):
    def test_free_gate(self):
        common = layout(TRANSFER, 0, 2, (4,))
        self.assertEqual(len(common), 22)
        self.assertEqual(gate_limit(2), 27)
        self.assertEqual(limit(TRANSFER, 2), 247254)
        for op in catalog(6):
            p = TRANSFER[:4]+(op, TRANSFER[5])
            self.assertEqual(layout(p, 0, 2, (4,)), common)
            for x, y in product(range(2), repeat=2):
                s = State(0, x, y)
                hits, ends = replay(p, s, 2, (4,), backend="python")
                self.assertEqual((len(ends), ends[-1]), (27, 637))
                actual = bisect_right(ends, hits[0]) if hits else None
                self.assertEqual(actual, check_source(p, s, 100), (op, s))

    def test_duration(self):
        dates = set()
        for x, y in product(range(4), repeat=2):
            s = State(0, x, y)
            hits, ends = replay(TRANSFER, s, 4, (4,))
            self.assertEqual(len(hits), 1)
            n = x+y+1
            depth = 2*n*n+n+2*y+3
            self.assertEqual(bisect_right(ends, hits[0]), depth)
            self.assertEqual(check_source(TRANSFER, s, depth+1), depth)
            self.assertEqual(recover(4, hits[0]), (x, y))
            dates.add(hits[0])
        self.assertEqual(len(dates), 16)
        self.assertIsNone(recover(4, 0))
        self.assertIsNone(recover(4, ends[-1]))
        self.assertEqual(replay(TRANSFER, State(0, 1, 1), free=(4,))[0], (612,))
        self.assertEqual(len(complete(TRANSFER, State(0, 1, 1), free=(4,)).data), 2549)

    def test_larger_and_empty(self):
        p = TRANSFER+(Instruction("halt"),)*5
        self.assertEqual(len(replay(p, State(0, 2, 3))[0]), 1)
        s = State(0, 0, 0)
        never = (Instruction("incX", 0),)
        self.assertEqual(schedule(never, s), ((), ()))
        self.assertEqual(replay(never, s), ((), ()))
        self.assertEqual(len(complete(never, s).data), 1)
        self.assertEqual(replay((Instruction("halt"),), s)[0], (1,))

    def test_validation(self):
        with self.assertRaises(ValueError):
            limit((Instruction("incX", 6),)+TRANSFER[1:]+(Instruction("incX", 1),), 2)
        with self.assertRaises(ValueError):
            schedule(TRANSFER, State(0, 2, 0), 2)
        with self.assertRaises(ValueError):
            layout(TRANSFER, 0, 2, (6,))
        with self.assertRaises(ValueError):
            limit((), 1)
        with self.assertRaises(ValueError):
            limit((Instruction("decY", 0, 1),), 2)
