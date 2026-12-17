"""A free archive and age signature at a stationary sequence of comparisons."""
from itertools import product
import unittest

from research.compass_bell.crest_dial import compass_bell_crest_dial as a


class DialTest(unittest.TestCase):
    def test_pairs(self):
        for s, t in product((0, 1), repeat=2):
            result = a.replay([(0, 0), (1, 1), (s, t)], "111000101", 2, "python")
            self.assertEqual(result.first, 1101 if s != t else None)
            self.assertEqual(result.operands[-1], (s, t, s ^ t))
            self.assertEqual(result.recovered[-1], ("111000101", 2))
            self.assertEqual(result.patch, 945+6200*3+18)

    def test_first(self):
        for tests in ([(1, 0)], [(0, 1)], [(0, 1), (0, 1)]):
            self.assertEqual(a.replay(tests, "", 0, "python").first, 301)

    def test_after_program(self):
        result = a.replay([(1, 1)], "00101", 5, "python")
        self.assertIsNone(result.first)
        self.assertEqual(result.recovered, tuple(("00101", d) for d in range(6)))

    def test_empty_and_errors(self):
        result = a.replay([(0, 0)], "", 1, "python")
        self.assertEqual(result.recovered, (("", 0), ("", 1)))
        with self.assertRaises(ValueError):
            a.board([], "1")
        with self.assertRaises(ValueError):
            a.recover("00")
        with self.assertRaises(ValueError):
            a.replay([(1, 1)], "", -1)


if __name__ == "__main__":
    unittest.main()
