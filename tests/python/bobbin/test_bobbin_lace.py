from itertools import product
import unittest

from research.bobbin.lace.bobbin_lace import TABLE, block, candidate, code, lanes, load, pass_once, verify


class LaceTests(unittest.TestCase):
    def test_masks(self):
        positions = []
        for pair in ("10", "01"):
            word = block(*pair)
            positions.append({i for i, b in enumerate(word) if b == "1"})
        a, b = positions
        self.assertEqual(len(a), 10)
        self.assertEqual(len(b), 5)
        self.assertFalse(a & b)
        self.assertEqual(a | b, set(range(1, 16)))
        self.assertEqual(code("", ""), "000")
        with self.assertRaises(ValueError):
            code("0", "")
        with self.assertRaises(ValueError):
            code("a", "1")

    def test_growth_and_stops(self):
        for n in range(6):
            words = [''.join(w) for w in product('01', repeat=n)]
            for a, b in product(words, repeat=2):
                self.assertEqual(verify(a, b, cycles=3),
                                 None if a != b else 220*n+34+75*a.count('1'))
                self.assertEqual(len(load(a, b)), 100*n+16)
                if a != b:
                    self.assertTrue(lanes(a, b, 4))

    def test_actual_writes(self):
        for p, q in (("",""), ("001", "110"), ("0111", "0111")):
            for a, b in product("01", repeat=2):
                left, right = p+a+"01", q+b+"11"
                t, w = pass_once(0, load(left, right))
                t, w = pass_once(t, w)
                k = 20*len(p)+40*p.count('1')+20*q.count('1')
                self.assertEqual(w[k+2], a)
                self.assertEqual(TABLE[(t+k+2) % 5], "0")
                j = k+3+4*int(a)
                self.assertEqual(w[j], b)
                self.assertEqual(TABLE[(t+j) % 5], "0" if a == "1" else "00110")

    def test_pop_by_pop(self):
        for letters in product('01', repeat=6):
            a, b = ''.join(letters[:3]), ''.join(letters[3:])
            tape = load(a, b)
            for t in range(candidate(a, b)):
                self.assertTrue(tape)
                tape = tape[1:]+(TABLE[t % 5] if tape[0] == '1' else '')
            self.assertEqual(not tape, a == b)
