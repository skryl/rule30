"""Compare source executions to complete stationary counter runs."""
import itertools
import unittest

from research.double_tape.three_schedule.double_tape_three_schedule import CYCLE, Line, run, stream
from research.watch_head.fork.watch_head_fork import PRELOAD


def source(schedule, x, y, q, steps):
    out = [q]
    for i in range(steps):
        op = schedule[i % len(schedule)]
        if q != 2:
            exit_pair = op.high
            if op.op == "incX":
                x += 1
            elif op.op == "incY":
                y += 1
            elif op.op == "decX":
                if x == 0:
                    exit_pair = op.zero
                else:
                    x -= 1
            elif y == 0:
                exit_pair = op.zero
            else:
                y -= 1
            q = exit_pair[q]
        out.append(q)
    return out


class Schedule(unittest.TestCase):
    def test_exhaust_single_phase(self):
        for op in ("incX", "incY", "decX", "decY"):
            for exits in itertools.product(range(3), repeat=4):
                schedule = [Line(op, exits[:2], exits[2:])]
                for x, y in ((0, 0), (1, 3), (4, 0)):
                    program = list(stream(schedule, x, y))
                    for q in range(3):
                        ref = source(schedule, x, y, q, 25)
                        states = [q]
                        for f in program:
                            states.append(f[states[-1]])
                        self.assertEqual(states, ref[:len(states)])
                        self.assertEqual(2 in states, 2 in ref)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            Line("copy", (0, 1))
        with self.assertRaises(ValueError):
            Line("incX", (0, 3))
        for p, x in (([], 0), ([Line("incY", (0, 0))], -1)):
            with self.assertRaises(ValueError):
                list(stream(p, x, 0))

    @unittest.skipUnless(PRELOAD.is_file(), "large inverse strips require preload_fast for this test")
    def test_stationary(self):
        compare = [Line("decX", (0, 0), (1, 1)), Line("decY", (0, 2), (0, 0))]
        grow = [Line("incY", (1, 0)), Line("decX", (0, 1), (2, 1))]
        for p, x, y, q in ((compare, 0, 1, 0), (compare, 1, 0, 0),
                           (grow, 0, 0, 0), (grow, 0, 0, 1)):
            n = len(p)*(max(x, y)+3)
            row, states, alarms = run(p, x, y, q)
            self.assertEqual(len(row.data), 4239 + 33128*n)
            ref = source(p, x, y, q, n)
            self.assertEqual(states, ref)
            self.assertEqual(alarms, [CYCLE*i for i, s in enumerate(ref) if s == 2])
