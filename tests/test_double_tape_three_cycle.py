"""Check both bridges, every written class and the persistent physical edit."""

import itertools
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape.three.double_tape_three import tape as key_tape
from research.double_tape.three_cycle.double_tape_three_cycle import Debit, LABEL, replay, tape
from research.general.orbits.orbits import EXE
from research.two_feedback.five.two_feedback_five import evaluate
from research.two.five_maps.two_five_maps import compile_map, execute

FAST = INVERSE_EXE.is_file() and EXE.is_file()


class ThreeCycle(unittest.TestCase):
    def test_sizes(self):
        for k in (0, 47, 48, 100, 3000):
            for n in (0, 1, 21, 22, 300):
                p = Debit(k, 0, 1, queries=(0,)*n)
                self.assertGreaterEqual(p.pad, 0)
                self.assertEqual(p.period, 39+13*p.cost+132+p.pad+p.debit.ticks+612)
                self.assertEqual(p.period, 59+19*p.cost+190+2*p.pad+p.debit.cells+690)
                self.assertEqual(p.tuned == 0, 8*k+18*n <= 381)
        keys = (0, 2, 1, 1)
        self.assertEqual(tape(keys, "python"), key_tape(keys, "python"))
        self.assertEqual(replay([], 2), ())

    def test_routes(self):
        for dest in itertools.product(range(3), repeat=5):
            program = compile_map(tuple(LABEL[q] for q in dest))
            for s in range(5):
                self.assertEqual(execute(program, s), LABEL[dest[s]])

    def test_single_raw_step(self):
        p = Debit(3, 5, 2, mask=0, dispatch=(0, 1, 2, 1, 2), queries=(0, 1))
        r, = replay((p,), 2, backend="python", left="01", right="11001")
        self.assertEqual((r.tick, r.before, r.after), (7153+42, 2, 2))
        self.assertEqual(r.write.decided, evaluate((0, 1), 3))
        self.assertEqual((r.write.opened, r.write.closed), (2053, 2052))

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_mixed(self):
        outcomes = set()
        for d in range(4):
            p = Debit(1, 0, d, 1, dispatch=(1, 0, 0, 2, 2))
            for s in range(3):
                r, turn = replay((p, 0), s, right="11101", left="100")
                self.assertEqual(r.write.decided, LABEL[s])
                self.assertEqual(r.write.trigger, int(s != 0))
                self.assertEqual(r.write.closed, (d*64-int(s != 0)) % 256)
                self.assertEqual(r.after, p.dispatch[r.write.packet])
                self.assertEqual(turn.after, (r.after+1) % 3)
                outcomes.add(r.write.packet)
        self.assertEqual(outcomes, set(range(5)))

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_arithmetic_orbit(self):
        program = tuple(x for k in (0, 47, 11, 2) for x in (Debit(k, 0, 1), 0))
        self.assertTrue(tape(program).endswith(tape(program[:3])))
        original = replay(program)
        edited = replay(program, edit=0)
        other = replay(program, 2)
        self.assertEqual([r.after for r in original], [1, 2, 2, 0]*2)
        self.assertEqual(edited[1:], other[1:])
        self.assertEqual(edited[0].write.raw, original[0].write.raw)
        for i, record in enumerate(original[::2]):
            self.assertEqual(record.tick, 7557*i+7153)
            self.assertEqual(record.write.raw & 9, 0)
            self.assertEqual((record.write.raw >> 6) & 1, 1-i % 2)
            if i:
                self.assertEqual(abs(edited[2*i].write.closed-record.write.closed), 1)

    def test_validation(self):
        for args in ((0, 4, 0), (1, 1, 4), (0, 0, 0, 32), (-1, 0, 0)):
            with self.assertRaises(ValueError):
                Debit(*args)
        with self.assertRaises(ValueError):
            Debit(0, 0, 1, dispatch=(0, 1))
        with self.assertRaises(ValueError):
            Debit(0, 0, 1, queries=(2,))
        with self.assertRaises(ValueError):
            replay([0], edit=0)
        with self.assertRaises(ValueError):
            tape([3])
