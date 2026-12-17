import unittest
from itertools import product

from research.general.control.toffoli_countdown import encode, count_word, toffoli, replay, verify


class TestToffoliCountdown(unittest.TestCase):
    def test_independent_seams(self):
        verify()

    def test_both_modes(self):
        for gate, count in product(("body", "exit"), (0, 1, 2)):
            bits = "0111"
            rows = list(replay(count, bits, gate, "11001"))
            self.assertEqual(len(encode(count, bits, gate)), 5069 + 5120*count)
            self.assertEqual([r[2] for r in rows], [0]*(count+1) + [1])
            for k, (t, x, _) in enumerate(rows):
                self.assertEqual(t, 3072*k)
                self.assertEqual(x, bits)
                if (k == count) == (gate == "exit"):
                    bits = toffoli(bits)

    def test_signs(self):
        self.assertEqual(list(count_word("")), list(replay(0)))
        for gate, data in product(("body", "exit"), ("1101", "1111")):
            x = list(replay(1, data, gate))
            self.assertEqual([r[1:] for r in x], [r[1:] for r in count_word("+", data, gate)])
