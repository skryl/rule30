"""Independent single-pop comparison for the normalized counter compiler."""
from itertools import product
import unittest

from research.compass.abacus import compass_abacus as ab
from research.compass_queue.overview.compass_queue import launch
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, words


class CompassAbacus(unittest.TestCase):
    def test_transfer(self):
        out = ab.replay(ab.TRANSFER, ab.State(0, 1, 0))
        self.assertEqual([x.pops for x in out.visits], [0, 196, 576, 776])
        self.assertEqual(out.visits[-1].state, ab.State(2, 0, 1))
        self.assertEqual((out.period, out.pops, out.marker), (96, 864, 863))
        self.assertEqual((out.header_bits, out.tick_bits), (82848, 85444))

    def test_empty_program_still_runs(self):
        out = ab.replay((), ab.State(123, 0, 0), 0)
        self.assertEqual((out.period, out.pops, out.marker), (48, 48, 47))

    def test_instruction_semantics(self):
        for op, counter, a, b in product(("inc", "dec"), ("a", "b"), range(3), range(3)):
            program = ((op, counter, 1) if op == "inc" else (op, counter, 1, 17),)
            out = ab.replay(program, ab.State(0, a, b), 1)
            old = a if counter == "a" else b
            delta = 1 if op == "inc" else -int(old > 0)
            dest = 17 if delta < 0 else 1
            self.assertEqual(out.visits[-1].state,
                             ab.State(dest, a+delta*(counter == "a"), b+delta*(counter == "b")))
            self.assertEqual(out.pops % out.period, 0)
            self.assertEqual(out.marker+1, out.pops)

    def test_independent_tag_interpreter(self):
        source = (("inc", "a", 2), ("dec", "b", 0, 2), ab.STOP)
        table = ab.compile_table(source)
        for s in (ab.State(0, 0, 0), ab.State(1, 0, 0), ab.State(1, 0, 1), ab.State(20, 0, 2)):
            out = ab.replay(source, s)
            states = list(table.states(ab.encode(source, s), out.pops+1))
            self.assertEqual(len(states), out.pops+1)
            self.assertEqual(states[-2:], [(out.period-1, "1"), (0, "")])
            for phase, word in states[:-2]:
                self.assertNotEqual(word, "1")
                self.assertNotEqual((phase, word[0]), (out.period-1, "1"))
            for c in out.visits:
                self.assertEqual(states[c.pops],
                                 (ab.location(source, c.state.pc), ab.tape(source, c.state)))

    def test_same_program_divergence(self):
        source = (("dec", "a", 0, 1),)
        self.assertIsNone(ab.replay(source, ab.State(0, 0, 1), 9).marker)
        self.assertIsNotNone(ab.replay(source, ab.State(0, 1, 1), 1).marker)

    def test_power_signature(self):
        for n, w in product(range(7), words(6)):
            age = launch(3*n, w) + 8**n
            self.assertEqual(age in [8**j for j in range(16)], w == "1")
            if w == "1":
                self.assertEqual(age, 8**(n+1))

    def test_table_shape(self):
        table = ab.compile_table(ab.TRANSFER)
        self.assertEqual(len(table.rules), 96)
        self.assertLessEqual(max(map(len, table.rules)), 288)
        for end in range(16, 97, 16):
            self.assertEqual(table.rules[end-4:end], ("",)*4)

    def test_invalid_machine(self):
        for op in ((), ("clear",), ("inc", "x", 2), ("dec", "a", -1, 2), ("inc",)):
            with self.assertRaises(ValueError):
                ab.compile_table((op,))
        with self.assertRaises(ValueError):
            ab.State(0, 0, -1)
        with self.assertRaises(ValueError):
            ab.replay((), ab.State(0, 0, 0), -1)

    def test_raw_alias(self):
        table = Program(("10", ""))
        self.assertEqual(list(table.states("01", 2))[-1], (0, ""))
        self.assertEqual(list(table.states("10", 2))[-1], (0, "10"))
        _, rows = ab.illustration()
        self.assertEqual(rows, {"01": (180224, "001"), "10": (409600, "001")})

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for a native cross-check")
    def test_full_cone(self):
        self.assertNotEqual(ab.illustration("auto")[0], "python")


if __name__ == "__main__":
    unittest.main()
