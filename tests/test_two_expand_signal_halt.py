import unittest
from itertools import product

from two_expand_signal import window
from two_expand_signal_halt import BELL, SWITCH, Instruction, State, commands, raw, read, replay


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
                self.assertEqual(actual.halts, tuple(actual.deadline + 17*j for j in range(3)) if hit else ())

    def test_unconditional(self):
        for op in ("halt", "incX", "incY"):
            program = (Instruction(op, 1), Instruction("incY"))
            s = State(0, 1, 0)
            actual = replay(commands(program, s))
            self.assertEqual(read(2, actual.messages[0]), (s.step(program), 0))
            self.assertEqual(bool(actual.halts), op == "halt")

    def test_shared_control(self):
        for x in (0, 1):
            p = (Instruction("decX", 1, 2), Instruction("incY"), Instruction("halt"))
            code = commands(p, State(0, x, 0))
            original = replay(code)
            altered = replay(code, code.index("H") - (3 if x else 2))
            self.assertNotEqual(original.messages, altered.messages)
            self.assertNotEqual(bool(original.halts), bool(altered.halts))
            self.assertEqual(original.deadline, altered.deadline)
        code = "FFFHHFFFHFHFF"
        self.assertEqual(replay(code, 1), raw(code, 177))


if __name__ == "__main__":
    unittest.main()
