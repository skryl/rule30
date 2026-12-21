from os import getenv
from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_west as west


class WesternRegister(TestCase):
    def test_formula_width(self):
        a = west.source("x", {"x": 0})
        b = west.source("x", {"x": 1})
        self.assertEqual((a.tick, len(a.tape)), (b.tick, len(b.tape)))
        self.assertEqual(a.tick, len(west.pulse(a.count)))
        self.assertNotEqual(a.tape, b.tape)
        self.assertEqual(a.tick % 12, 4)

    def test_bounds(self):
        with self.assertRaises(ValueError):
            west.pulse(-1)
        with self.assertRaises(ValueError):
            west.gates("x", {"x": 0}, 2, "7")
        with self.assertRaises(ValueError):
            west.gates("x", {"x": 0}, 0, "z")

    @skipUnless(west.EXE.is_file() and west.PRELOAD.is_file(), "build orbit_fast and preload_fast")
    def test_gate_program(self):
        program = "76e8a"
        for a in (0, 1):
            for b in (0, 1):
                _, _, generated, out = west.gates("x", {"x": b}, a, program)
                self.assertEqual(generated, b)
                operand, value = a, b
                for digit, result in zip(program, out):
                    value = (int(digit, 16) >> (operand+2*value)) & 1
                    self.assertEqual(result, value)
                    if digit in "69":
                        operand ^= 1
                    elif digit not in "3c":
                        operand = 0

    @skipUnless(west.EXE.is_file() and west.PRELOAD.is_file(), "build orbit_fast and preload_fast")
    def test_protected(self):
        for lower in ("", "0", "1"):
            _, _, bit, words = west.wake("x", {"x": 1}, lower)
            self.assertEqual(words[0], tuple(map(int, lower))+(bit,))
            self.assertEqual(words[0], words[-1])
            self.assertEqual(len(set(words)), 2**(1+len(lower)))

    @skipUnless(west.EXE.is_file() and west.PRELOAD.is_file() and getenv("RULE30_PRIME_WEST") == "1",
                "set RULE30_PRIME_WEST=1 for a large receiver")
    def test_higher(self):
        _, _, bit, words = west.wake("x", {"x": 0}, "11", full=True)
        self.assertEqual((bit, words[0]), (0, (1, 1, 0)))
        self.assertEqual(len(set(words)), 8)
