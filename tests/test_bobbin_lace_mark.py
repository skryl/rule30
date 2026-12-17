import unittest
from itertools import product

from research.bobbin.lace_mark.bobbin_lace_mark import code, command, short_check, verify


class LaceMarkTests(unittest.TestCase):
    def test_all_four_pairs(self):
        for n in range(5):
            words = ["".join(w) for w in product("01", repeat=n)]
            for x, y in product(words, repeat=2):
                s = code(x, y)
                self.assertEqual((len(s), s.count("1")), (90*n+33, 50*n+15))
                self.assertEqual(verify(x, y), 1340*n+464 if x == y else None)

    def test_disjoint_operands(self):
        x, y = "0001", "1100"
        words = [code(a, b) for a, b in product((x, y), repeat=2)]
        for a, b, c, d in zip(*words):
            self.assertTrue((a == b and c == d) or (a == c and b == d))

    def test_slack(self):
        for n in (0, 1, 5, 16):
            self.assertEqual(verify("1"*n, "1"*n, k=(1 << (20*n+9))-1),
                             1340*n+464)
        with self.assertRaises(ValueError):
            verify("00", "1")
        with self.assertRaises(ValueError):
            verify("", "", k=512)

    def test_short_receiver(self):
        for x, y in (("", ""), ("000", "000"), ("011", "110"),
                     ("1010", "1110"), ("101010", "101010")):
            _, tape = command(x, y)
            _, event = short_check(x, y)
            self.assertEqual(tape[0] == "1", event is not None)
