"""One packed phase, two live zero branches, two update protocols."""

import unittest

from research.double_tape.probe_duo.double_tape_probe_duo import DEMO, TICK, replay
from research.general.orbits.orbits import EXE


class Duo(unittest.TestCase):
    def check_trace(self, program, x, y, steps, **kwargs):
        for unedited in (False, True):
            trace = replay(program, x, y, steps, unedited=unedited, **kwargs)
            pc = kwargs.get("start", 0)
            a, b = x, y
            k, l = (x//8).bit_length(), y.bit_length()
            visit = x+(8 << k)*y
            for n, op in enumerate(trace.transfers):
                state = op.before
                self.assertEqual((state.pc, state.k, state.l), (pc, k, l))
                self.assertEqual(state.counters, (a, b))
                self.assertEqual((state.x_zero, state.y_zero), (a == 0, b == 0))
                self.assertEqual(state.row.start, visit)
                bound = x+y+n
                c = state.row.period
                self.assertLessEqual(c, (2*bound+8)*(2*bound+1))
                self.assertLess(op.visits, 14*c)
                self.assertGreaterEqual(op.visits, 2*c)
                if unedited:
                    self.assertLessEqual(op.visits, 9*c)
                code = program[pc]
                self.assertEqual(code[0], op.opcode)
                if code[0] == "incX":
                    a += 1
                    pc = code[1]
                    k += a == (8 << k)
                elif code[0] == "incY":
                    b += 1
                    pc = code[1]
                    l += b == (1 << l)
                elif code[0] == "decX":
                    pc = code[2] if a == 0 else code[1]
                    a = max(0, a-1)
                elif code[0] == "decY":
                    pc = code[2] if b == 0 else code[1]
                    b = max(0, b-1)
                visit += op.visits
            self.assertEqual(trace.final.counters, (a, b))
            self.assertEqual((trace.final.pc, trace.final.k, trace.final.l), (pc, k, l))
            self.assertEqual(trace.final.row.start, visit)
            self.assertTrue(all(t-j == 1 and t % TICK == 0 for t, j in trace.edits))
            if unedited:
                self.assertEqual(trace.edits, [])
            yield trace

    def test_both_rollovers_and_pin(self):
        signed, plain = self.check_trace(DEMO, 7, 1, 5)
        self.assertEqual(signed.edits, [(131072, 131071), (311296, 311295)])
        self.assertEqual([op.visits for op in signed.transfers], [105, 176, 433, 272, 431])
        self.assertEqual([op.visits for op in plain.transfers], [105, 176, 191, 176, 257])

    def test_control_loop(self):
        # Transfer X to Y, test X at zero, drain Y and take its zero exit.
        program = (("decX", 1, 2), ("incY", 0), ("decY", 2, 3), ("halt",))
        for trace in self.check_trace(program, 3, 0, 13, size=1):
            self.assertEqual(trace.final.counters, (0, 0))
            self.assertEqual(trace.final.pc, 3)
            self.assertEqual([s.before.pc for s in trace.transfers],
                             [0, 1, 0, 1, 0, 1, 0, 2, 2, 2, 2, 3, 3])

    def test_nonterminal_low_carry(self):
        for trace in self.check_trace((("incX", 0),), 15, 2, 2):
            self.assertEqual(trace.final.counters, (17, 2))

    def test_initial_zero(self):
        for trace in self.check_trace((("incY", 0), ("decY", 0, 1)), 0, 0, 2, start=1):
            self.assertEqual(trace.edits, [])
            self.assertEqual(trace.final.pc, 1)

    def test_invalid(self):
        for p in ((), (("incY", 1),), (("decX", 0),), (("other",),)):
            with self.assertRaises(ValueError):
                replay(p, 0, 0, 2)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_full_cone(self):
        for trace in self.check_trace(DEMO, 7, 1, 5):
            trace.confirm()
