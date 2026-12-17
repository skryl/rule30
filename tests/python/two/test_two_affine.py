"""Finite synthesis, unbounded source cases and a raw Rule 30 replay."""
from dataclasses import replace
from itertools import product
import unittest

from research.two.affine import two_affine as m
from research.double_tape.three.double_tape_three import NEXT
from research.double_tape.three_pair.double_tape_three_pair import TURN
from research.watch_head.fork.watch_head_fork import PRELOAD


class Affine(unittest.TestCase):
    def setUp(self):
        self.plan = m.synthesize(m.CHOICE, m.SHAPES)

    def test_recovers_lean(self):
        self.assertIsNone(m.check(m.CHOICE, self.plan))
        self.assertEqual(["".join(map(str, p.exits)) for p in self.plan],
                         ["01010101", "01010101", "01020102",
                          "01010101", "01000100", "10100000"])
        self.assertEqual([(j, i) for j, p in enumerate(self.plan)
                          for i, e in enumerate(p.enabled) if not e], [(3, 3), (3, 7)])
        for i, q, a, b in product(range(6), range(2), (0, 1, 2, 30), (0, 1, 145, 10**60)):
            self.assertTrue(m.test(m.CHOICE, self.plan, i, q, a, b))

    def test_rejects_false_certificates(self):
        plan = list(self.plan)
        plan[3] = replace(plan[3], enabled=(True,)*8)
        self.assertEqual(m.check(m.CHOICE, plan), (3, 1, 0, 1))
        plan = list(self.plan)
        plan[2] = replace(plan[2], exits=(0, 1)*4)
        self.assertIsNotNone(m.check(m.CHOICE, plan))
        with self.assertRaises(ValueError):
            m.install(m.CHOICE, plan, 0, 0, 0)
        with self.assertRaises(ValueError):
            m.Update(0, -1, 0)
        with self.assertRaises(ValueError):
            m.synthesize(m.CHOICE, ())
        with self.assertRaises(ValueError):
            m.synthesize([m.Instruction("incY", 1)], m.SHAPES)

    def test_guard_propagates(self):
        # A full trip around the cycle destroys every possible start.
        # Each of the first five steps is locally exact.
        program = tuple(m.Instruction("incX", (i+1) % 6) for i in range(6))
        shapes = tuple(m.Shape((m.Frame(i),)*2, m.Update(1, 1, 1) if i < 5 else m.KEEP)
                       for i in range(6))
        plan = m.synthesize(program, shapes)
        self.assertFalse(any(any(p.enabled) for p in plan))
        with self.assertRaisesRegex(ValueError, "disabled"):
            m.install(program, plan, 0, 0, 0)

    def test_slope_requires_two(self):
        # At 0 and 1 the high X values agree. At 2 the incorrect
        # multiplier maps 2 to 4, leaving both flags unchanged.
        program = (m.Instruction("incX"),)
        p = m.Shape((m.Frame(0),)*2, m.Update(1, 1, 2))
        bad = m.Phase(p, (True,)*8, (0,)*8)
        self.assertEqual(m.check(program, [bad]), (0, 0, 2, 0))
        self.assertFalse(any(m.synthesize(program, [p])[0].enabled))

    def test_live_arithmetic(self):
        for x, y, q in product(range(9), range(9), range(2)):
            source = m.State(q, x, y)
            commands = iter(m.keys(self.plan, x, y))
            label = q
            a, b = x, y
            n = 6*(max(x, y)+3)
            for i in range(n+1):
                if label == 2:
                    self.assertEqual(source.pc, 12)
                    break
                p = self.plan[i % 6]
                self.assertTrue(p.allowed(label, a, b))
                self.assertEqual(p.shape.frames[label].read(a, b), source)
                if i == n:
                    break
                for _ in range(23):
                    label = NEXT[next(commands)][label]
                a, b = p.shape.move(a, b)
                source = source.step(m.CHOICE)
            date = (3 if y else None) if q else (6*(x+1)+3 if y>x+1 else None)
            self.assertEqual(i if label == 2 else None, date)

    @unittest.skipUnless(PRELOAD.is_file(), "physical installation uses preload_fast")
    def test_stationary(self):
        # A single phase repeated four times. The trit-0 path stops
        # on the second Y debit. Trit 1 grows X indefinitely.
        program = (m.Instruction("decY", 0, 2), m.Instruction("incX", 1),
                   m.Instruction("halt"))
        shapes = (m.Shape((m.Frame(0, x=m.Form(0, 0, 0)),
                           m.Frame(1, y=m.Form(0, 0, 0))), m.Update(1, 1, 1), m.DEBIT),)
        plan = m.synthesize(program, shapes)
        self.assertTrue(all(plan[0].enabled))
        row = m.install(program, plan, 0, 1, 1)
        self.assertEqual(len(row.data), 16662+95243*4)
        self.assertEqual(m.scan(row, 4), ([1]*5, []))
        states, hits = m.scan(m.clear(row), 4)
        self.assertEqual(states[:3], [0, 0, 2])
        self.assertEqual(hits[0], 2*TURN)
        self.assertEqual([i*TURN for i, q in enumerate(states) if q == 2], hits)


if __name__ == "__main__":
    unittest.main()
