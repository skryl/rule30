"""Independent checks of allocation, recurrent writes and strip assembly."""
from itertools import product
from unittest import TestCase

from research.general.nand_store.nand_store import encode, evolve, fast_period, restore, sites, trace, write


def scalar(bits: list[int]) -> list[int]:
    """One ordinary step on the whole line, with two blank exteriors."""
    padded = [0, 0] + bits + [0, 0]
    return [a ^ (b | c) for a, b, c in zip(padded, padded[1:], padded[2:])]


class TestStore(TestCase):
    def test_all_short(self):
        for m in range(6):
            for word in map("".join, product("01", repeat=m)):
                for a in (0, 1):
                    row = encode(word, a)
                    self.assertEqual(row ^ encode(word, 1-a), 1 << (6*m))
                    entries = trace(row, m)
                    bits = list(map(int, sites(row, m)))
                    v = a
                    for index, (r, command) in enumerate(zip(entries, map(int, word))):
                        self.assertEqual((r.index, r.tick, r.site), (index, 3*index, -3*index))
                        self.assertEqual((r.operand, r.command), (v, command))
                        self.assertEqual(bits[6*m], v)
                        self.assertEqual(bits[6*m-2], command)
                        for _ in range(3):
                            bits = scalar(bits)
                        v = 1 - (v & command)
                        self.assertEqual((bits[6*m], r.result), (v, v))

    def test_every_single_change(self):
        for m in range(1, 6):
            for word in map("".join, product("01", repeat=m)):
                for a in (0, 1):
                    row = encode(word, a)
                    for i in range(m):
                        for z in (0, 1):
                            expected = word[:i] + str(z) + word[i+1:]
                            self.assertEqual(write(row, m, i, z), encode(expected, a))

    def test_four_cells(self):
        for m in range(1, 50):
            for a in (0, 1):
                self.assertEqual(encode("1"*m, a), (3 + 8*a) << (6*m-3))

    def test_shared_return(self):
        row = encode("11111", 1)
        for index, bit, expected in [(2, 0, "11011"), (4, 0, "11010"),
                                     (2, 1, "11110"), (1, 0, "10110")]:
            row = write(row, 5, index, bit, replay=True)
            self.assertEqual(row, encode(expected, 1))
            p = fast_period(row)
            self.assertIsNotNone(p)
            self.assertEqual(evolve(row, p), row)
            self.assertEqual(trace(evolve(row, p), 5), trace(row, 5))

    def test_reverse(self):
        for width in range(1, 11):
            for row in range(1 << width):
                self.assertEqual(restore(evolve(row, 13), 13, width), row)

    def test_invalid(self):
        for w in ("2", "x", "10 "):
            with self.assertRaises(ValueError):
                encode(w)
        with self.assertRaises(ValueError):
            trace(0, 1)
        with self.assertRaises(ValueError):
            write(0, 0, 0, 1)
        with self.assertRaises(ValueError):
            write(0, 2, 0, 2)
