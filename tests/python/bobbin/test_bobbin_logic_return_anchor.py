from itertools import product
from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return_anchor import (
    cross, digits, graph, pieces, routes, solve,
)
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


class AnchorTests(TestCase):
    def test_inverse_column(self):
        for h in range(5):
            for s in product(range(5), repeat=h):
                for i in range(5):
                    t, y = cross(s, i)
                    self.assertEqual(cross(t, i, True), (s, y[::-1]))

    def test_every_short_word(self):
        # Compare the minimum length for every pair of two-sweep histories,
        # including positive-output equations and equal endpoints.
        h, limit = 2, 4
        steady = graph(pieces(h, limit))
        for a in ((), (0,), (2,), (4, 1)):
            first = graph(pieces(h, limit, a)) if a else None
            for s in product(range(5), repeat=h):
                brute = {}
                for n in range(limit+1):
                    for w in product(range(5), repeat=n):
                        t, y = drive(s, w)
                        if y == a+w and t not in brute:
                            brute[t] = n
                paths = routes(s, steady, first)
                lengths = {t: len(w) for t, w in paths.items() if len(w) <= limit}
                self.assertEqual(lengths, brute)
                for t, w in paths.items():
                    self.assertEqual(drive(s, w), (t, a+w))

    def test_reproduce_clock(self):
        start, end = digits('2111'), digits('1112')
        word = solve(start, end)
        self.assertEqual(len(word), 55)
        self.assertEqual(drive(start, word), (end, word))
        self.assertIsNone(solve(start, end, 1))

    def test_emitted_prefix(self):
        self.assertEqual(solve((2, 3), (2, 3), 1, (0,)), (1,))
        self.assertIsNone(solve((2, 3), (2, 3), 0, (0,)))
        self.assertEqual(solve((2, 3), (2, 3), 0), ())
        with self.assertRaises(ValueError):
            solve((3,), (3, 2))
        with self.assertRaises(ValueError):
            solve((3,), (5,))
