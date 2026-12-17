import unittest
from itertools import product

from research.two.expand_signal.two_expand_signal import window
from research.two.expand_signal_halt.two_expand_signal_halt import BELL, SWITCH, Instruction, State, commands, intervention, raw, read, replay


class TwoWindows(unittest.TestCase):
    def test_patterns(self):
        self.assertEqual(BELL, (window("") >> 183) | (1 << 201))
        for values, suffix in SWITCH.items():
            for head, result in (("S", True), ("F", False), ("FSF", False), ("FHF", True)):
                code = head + "H" + suffix
                actual = replay(code)
                self.assertEqual(raw(code), actual)
                expected = tuple(actual.deadline + 17*i for i in range(3))
                self.assertEqual(actual.halts, expected if values[int(not result)] else ())

    def test_destination(self):
        for yes, no in product((False, True), repeat=2):
            for op, x, y in (("decX", 1, 0), ("decX", 0, 0), ("decY", 0, 1), ("decY", 0, 0)):
                program = (Instruction(op, 1, 2),
                           Instruction("halt" if yes else "incY"),
                           Instruction("halt" if no else "incX"))
                s = State(0, x, y)
                code = commands(program, s)
                actual = replay(code)
                self.assertEqual(len(actual.messages), 1)
                self.assertEqual(read(3, actual.messages[0]), (s.step(program), 1))
                self.assertLess(actual.messages[0], actual.deadline)
                hit = yes if x or y else no
                rings = tuple(actual.deadline + 17*j for j in range(3))
                self.assertEqual(actual.halts, rings if hit else ())
                edit = intervention(code)
                t = 177*edit
                altered = replay(code, edit)
                self.assertEqual(actual.deadline, altered.deadline)
                self.assertEqual(len(altered.messages), 1)
                self.assertNotEqual(actual.messages, altered.messages)
                self.assertIn(min(*actual.messages, *altered.messages)-t, (177, 354))
                self.assertEqual(altered.halts, rings if (no if x or y else yes) else ())

    def test_unconditional(self):
        for op in ("halt", "incX", "incY"):
            program = (Instruction(op, 1), Instruction("incY"))
            s = State(0, 1, 0)
            code = commands(program, s)
            actual = replay(code)
            altered = replay(code, intervention(code))
            self.assertEqual(actual.halts, altered.halts)
            self.assertNotEqual(actual.messages, altered.messages)
            self.assertEqual(read(2, actual.messages[0]), (s.step(program), 0))
            self.assertEqual(bool(actual.halts), op == "halt")

    def test_shared_control(self):
        for x in (0, 1):
            p = (Instruction("decX", 1, 2), Instruction("incY"), Instruction("halt"))
            code = commands(p, State(0, x, 0))
            original = replay(code)
            self.assertEqual(intervention(code), code.index("H") - (3 if x else 2))
            altered = replay(code, intervention(code))
            self.assertNotEqual(original.messages, altered.messages)
            self.assertNotEqual(bool(original.halts), bool(altered.halts))
            self.assertEqual(original.deadline, altered.deadline)
        code = "FFFHHFFFHFHFF"
        self.assertEqual(replay(code, 1), raw(code, 177))


if __name__ == "__main__":
    unittest.main()
