from itertools import product
from unittest import TestCase

from research.general.complexity import stride_script as s


class ScriptTest(TestCase):
    def test_letters(self):
        for code in (0, 6, 9):
            with self.assertRaises(ValueError):
                s.guarded([code])
        for codes in product((1, 2, 3, 4, 5, 7), repeat=4):
            word = s.guarded(codes)
            for q in codes:
                self.assertEqual(word & 7, q)
                for _ in range(2):
                    word ^= (word << 1) | (word << 2)
                word >>= 3

    def test_wiring(self):
        for x, y in product((0, 1), repeat=2):
            q = s.guarded(s.letters(f"{x}{y}"))
            self.assertEqual(f"{q:06b}"[::-1], f"1{x}{x}0{x}{y}")
            for z in (0, 1):
                r = s.guarded(s.letters(f"{x}{y}{z}"))
                self.assertEqual(r & 63, q)
                self.assertEqual((r >> 6) & 1, x or not y)

    def test_physical(self):
        for d in ["", "0", "11", "011110001", "010001" * 16]:
            for v in (0, 1):
                _, raw = s.replay(d, v, east="11010")
                self.assertEqual(raw, [v ^ (d[:i].count("1") % 2) for i in range(len(d)+1)])
