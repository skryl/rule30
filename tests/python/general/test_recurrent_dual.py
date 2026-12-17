from itertools import product
import unittest

from research.general.dual_tape import recurrent_dual as rd


class TwoVisitTests(unittest.TestCase):
    def check_row(self, program):
        for a in (0, 1):
            row = rd.seed(program, a, 1)
            self.assertEqual((row[21], row[32]), (a, 1))
            self.assertEqual(len(row.left), 12238)
            self.assertEqual(row.right, "0")
            tests = [None] + list(product(range(len(program)), rd.EDITS))
            for edit in tests:
                expected = 1-a
                for pair in rd.replay(row, len(program), edit):
                    i = pair.i
                    u, v, c = map(int, program[i])
                    self.assertEqual(pair.loaded, (u, v, c))
                    g = expected ^ (edit == (i, "selector"))
                    self.assertEqual(pair.gate, g)
                    low = u ^ (1-g) ^ (edit == (i, "low"))
                    high = v ^ g ^ (edit == (i, "high"))
                    self.assertEqual(pair.first, (low, high))
                    self.assertEqual(pair.arms, (1-c, 0, c, 0))
                    expected = low ^ (1-c) ^ (edit == (i, "last"))
                    self.assertEqual(pair.second, (expected, high ^ c))
                    self.assertEqual(pair.receiver, expected)

    def test_all_cases(self):
        for i in range(8):
            self.check_row((f"{i:03b}",))

    def test_two_pairs(self):
        self.check_row(("101", "010"))

    def test_reject_bad_input(self):
        with self.assertRaises(ValueError):
            rd.seed(("00",), 1, 0)
        with self.assertRaises(ValueError):
            rd.seed(("000",), 0, 2)


if __name__ == "__main__":
    unittest.main()
