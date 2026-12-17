"""Replay the entire 48-cell circuit from the Lean constants."""

from unittest import TestCase
from research.general.programmable.programmable import PROGRAMS, advance, expected, word


class ProgramTests(TestCase):
    def test_all_gates(self):
        for dual in (False, True):
            self.assertEqual(len(set(PROGRAMS[dual])), 256)
            for op in range(256):
                for x in range(32):
                    seed = word(dual, op, f"{x:05b}")
                    self.assertLess(seed, 1 << 48)
                    self.assertEqual(advance(seed), expected(dual, op, seed),
                                     (dual, op, x))

    def test_write_is_read_next_round(self):
        x = word(True, 0x88, "11000")
        for low in [2, 1, 3, 0]:
            x = advance(x)
            self.assertEqual(x & 3, low)

    def test_bad_input(self):
        for op, bits in [(256, "01001"), (-1, "11111"), (0, "1111"), (0, "110a1")]:
            with self.assertRaises(ValueError):
                word(False, op, bits)
