from itertools import product
import unittest

from research.tag.eight import tag_eight as tag


class EightPhases(unittest.TestCase):
    def test_codes(self):
        self.assertEqual(tag.compile_table().rules, (
            "1000", "00101000", "01000001", "000100010001", "", "", "", ""))
        with self.assertRaises(ValueError):
            tag.encode("E")
        with self.assertRaises(ValueError):
            tag.compile_table(("A", "B"))

    def test_generic(self):
        for p in [tag.HALVING, ("",)*4, ("C", "", "ABCD", "DC")]:
            for size in range(5):
                for v in product("ABCD", repeat=size):
                    list(tag.replay("".join(v), 14, p))
        self.assertEqual(list(tag.replay("D", 1)), [(0, "D"), (8, "DD")])
        self.assertEqual(list(tag.replay("B", 1, ("",)*4)), [(0, "B"), (4, "")])

    def test_halving(self):
        for n in range(97):
            for b in [False, True]:
                start = tag.input_word(n, b)
                rows = list(tag.replay(start, 2*n+8))
                if n % 2 == 0:
                    self.assertEqual(rows[n//2+1][1], tag.input_word(n//2, not b))
                self.assertEqual(rows[-1][1] == "", tag.stops(n, b), (n, b))
        for i, j in product(range(15), repeat=2):
            self.assertEqual(tag.stops(4**i+4**j), i == j)

    def test_examples(self):
        self.assertEqual(list(tag.replay("AABD", 5))[-1], (40, ""))
        self.assertEqual(list(tag.replay("AAAABD", 10))[-1], (80, "D"*6))
        for k, (_, w) in enumerate(tag.replay("DD", 80)):
            self.assertEqual(w, "D"*(k+2))
