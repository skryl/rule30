import unittest
from itertools import product

from research.track_lyric.interval.track_lyric_interval import (
    Audit, Pair, audit, pad, protected, regenerated, source, turn, unpack,
)


def expand(selected):
    return "".join("01"+b+"1" for b in selected)+"0"


class Interval(unittest.TestCase):
    def test_layout(self):
        for width in (5, 9):
            for bits in product("01", repeat=width):
                word = "".join(bits)
                for invert in (True, False):
                    code = pad(word, invert)
                    self.assertEqual(unpack(code, invert), word)
                    self.assertEqual(len(code), 6*(width//4)+2)
                    self.assertEqual(code[4::6],
                                     "".join(str(int(c) ^ invert) for c in word[2::4]))

    def test_all_five(self):
        for bits in product("01", repeat=5):
            word = "".join(bits)
            result, high = audit(word)
            self.assertEqual(high, bits[2] == "0")
            self.assertEqual(result.first is not None, high)

    def test_pair(self):
        self.assertEqual(pad("00000"), "00001000")
        self.assertEqual(pad("00100"), "00000000")
        self.assertEqual(tuple(regenerated("00000")), (Pair(4, 108, "1", "0", 0),))
        self.assertEqual(tuple(regenerated("00100")), (Pair(4, 108, "0", "1", 36),))
        self.assertEqual(audit("00000"), (Audit(190, (195, 40), 6), True))
        self.assertEqual(audit("00100"), (Audit(None, (0, 184), 24), False))

    def test_six_sweeps(self):
        for n in range(1, 6):
            for bits in product("01", repeat=n):
                word = expand("".join(bits))
                self.assertTrue(protected(word))
                result, positive = audit(word)
                self.assertEqual(result.first is not None, "0" in bits)
                self.assertEqual(positive, "0" in bits)
                state = (0, word)
                for _ in range(8):
                    state = turn(*state)
                self.assertEqual(len(state[1]) == 1, positive)

    def test_large(self):
        for b in (0, 1, 2, 4, 7, 8, 12, 16, 19, 20):
            word = expand("11"+"0"*b+"1"*(21-b))
            self.assertTrue(protected(word))
            self.assertEqual(audit(word)[1], b > 0)
            pairs = tuple(regenerated(word))
            self.assertEqual(len(pairs), 23)
            for i, r in enumerate(pairs):
                self.assertEqual((r.slot, r.command), (6*i+4, 20*len(word)+16*i+8))
                self.assertEqual(r.phase5, word[4*i+2])
                self.assertEqual(r.written, 36*int(r.phase5))

    def test_alias(self):
        miss = "0"*10+"1"+"0"*14
        hit = "0"*25
        self.assertFalse(protected(miss))
        self.assertTrue(protected(hit))
        self.assertEqual(audit(miss), (Audit(None, (979, 184), 24), True))
        self.assertEqual(audit(hit), (Audit(1040, (1015, 40), 6), True))
        self.assertEqual(len(pad(miss)), len(pad(hit)))

    def test_invalid(self):
        for word in ("", "1", "0000", "0100x"):
            with self.assertRaises(ValueError):
                pad(word)
        for code in ("", "010", "10000000", "00000010", "0000000x"):
            with self.assertRaises(ValueError):
                unpack(code)
        with self.assertRaises(ValueError):
            source("00000", 150)


if __name__ == "__main__":
    unittest.main()
