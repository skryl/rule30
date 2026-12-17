from itertools import product
import unittest

from research.general.routing.routing import A7
from research.general.seven import seven


class SevenTests(unittest.TestCase):
    def test_inverse(self):
        for b, command in enumerate(A7.commands):
            for n in [0, 1, 5, 16, 31, 48]:
                word = ("00110101" * 10)[:n]
                x, width = seven._load(b, int(word or "0", 2), n)
                self.assertEqual(format(x, f"0{width}b"), A7.prepend(command, word))

    def test_ground(self):
        for width in [32, 500, 1300, 2500]:
            x = seven.ground(width)
            for op in reversed(A7.commands):
                x = A7.prepend(op, x)
            self.assertEqual(x, seven.ground(width+23))

    def test_program(self):
        f = ("not", ("and", ("not", 0), ("and", 1, 2)))
        for name in [False, True, 0, f]:
            p = seven.compile_formula(name)
            for a, b, c in product((0, 1), repeat=3):
                expected = (not ((not a) and b and c)) if name == f else (
                    name if type(name) is bool else a)
                self.assertEqual(seven.evaluate(p, [a, b, c]), expected)
        self.assertEqual(seven.span(seven.compile_formula(("and", 0, 1))), 658)
        with self.assertRaises(OverflowError):
            seven.seed(p, [0, 0, 0])

    def test_physical(self):
        p = seven.compile_formula(0)
        for bit in (0, 1):
            initial = seven.seed(p, [bit])
            self.assertEqual(initial.start, -7953)
            for k in (0, 1, 3):
                self.assertEqual(seven.replay(initial, p, k, check_left=1300), bit)

    def test_two_slots(self):
        p = seven.conjunction()
        self.assertEqual(seven.sample(p), (6720, -2935))
        self.assertEqual(seven.sample(p, 1), (6832, -2984))
        for a, b in product((0, 1), repeat=2):
            self.assertEqual(len(seven.commands(p, [a, b])), 420)
            state = seven.evaluate(p, [a, b])
            self.assertEqual(int(A7.words[state][5]), a & b)


if __name__ == "__main__":
    unittest.main()
