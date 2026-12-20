"""CM2 path qualification, feedback and all-tick physical release."""

import unittest
from itertools import product

from research.bobbin.relay.bobbin_relay_counter import (
    BRANCH, DRAIN, EXE, INVERSE_EXE, Instruction, Literal, State, checked, compile_table, replay,
)
from research.double.live_paths.double_live_paths import draft, read
from research.two_reach.pool.two_reach_pool import catalog, pool


class Compiler(unittest.TestCase):
    def test_invalid(self):
        for table, pc, h in (((), 0, 2), (BRANCH, 0, -1), (BRANCH, -1, 1),
                             ((Instruction("decX", 0, 2),), 0, 1)):
            with self.assertRaises(ValueError):
                compile_table(table, pc, h)
        program = compile_table(BRANCH, 0, 1)
        with self.assertRaises(ValueError):
            program.states(-1, 1)
        with self.assertRaises(ValueError):
            program.states(1, 1, 2)

    def test_complete_small_tables(self):
        full = [pool(2, 0, j+1) for j in range(3)]
        for table in product(catalog(2), repeat=2):
            program = compile_table(table, 0, 2)
            for j, stage in enumerate(program.stages):
                eligible = tuple(w for w in full[j]
                                 if all(read(table, 0, 0, a) for a in draft(0, w)
                                        if a[0] == "entry"))
                self.assertEqual(tuple(t.path for t in stage.trials), eligible)
                self.assertLessEqual(len(stage.trials), (j+2)*(j+3)//2)
                self.assertTrue(all(len(t.checks) <= 4 for t in stage.trials))
            for x, y in product(range(3), repeat=2):
                values = program.states(x, y)
                states = checked(program, table, State(0, x, y), values)
                alarms = [stage.end for stage, s in zip(program.stages, states)
                          if table[s.pc].kind == "halt"]
                self.assertEqual([i for i, v in enumerate(values) if v == 4], alarms)

    def test_no_duplicated_immediate_flag(self):
        script = compile_table(BRANCH, 0, 1)
        self.assertEqual(len(script.ops), 18)
        first, second = script.stages
        self.assertEqual(first.end, 10)
        self.assertEqual([op.atom for op in script.ops if isinstance(op, Literal)],
                         [("first", 0, True), ("first", 0, False)])
        self.assertEqual([trial.checks for trial in second.trials], [(), ()])
        self.assertEqual(second.touch, (824369, 4653))
        self.assertEqual(second.date, 1252631)
        for x in (0, 1, 2**100):
            normal = script.states(x, 7)
            edited = script.states(x, 7, flip=1)
            self.assertEqual(normal[:first.end+2], edited[:first.end+2])
            self.assertEqual(normal[-1] == 4, bool(x))
            self.assertNotEqual(normal[-1] == 4, edited[-1] == 4)

    def test_delayed_choice_and_cubic_bound(self):
        horizon = 18
        program = compile_table(DRAIN, 0, horizon)
        n = horizon+1
        self.assertLessEqual(len(program.ops)+6, (n+1)*(n+2)*(n+3)+4*n)
        for y in (0, 1, 4, 16):
            shorter = compile_table(DRAIN, 0, y+2)
            self.assertEqual(shorter.ops, program.ops[:len(shorter.ops)])
            for x in (0, 1, 11):
                values = program.states(x, y)
                checked(program, DRAIN, State(0, x, y), values)
                self.assertEqual([j for j, stage in enumerate(program.stages)
                                  if values[stage.end] == 4],
                                 list(range(y+2, horizon+1)) if x else [])
                edited = shorter.states(x, y, flip=y+2)
                self.assertEqual(edited[-1] == 4, not x)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_zero_budget(self):
        halt = (Instruction("halt"),)
        result = replay(halt, State(0, 0, 0), 0, scan=True)
        self.assertEqual(result.source, (State(0, 0, 0),))
        self.assertEqual(result.pins, (1,))
        self.assertEqual(result.vertical, result.reports)
        self.assertEqual(result.vertical, (418187,))


if __name__ == "__main__":
    unittest.main()
