"""First contact, reuse of the same physical cells and later pin sensitivity."""

from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_dual as dual


class StripCompareDualTest(TestCase):
    def test_literal_independence(self):
        for a, b in product(range(5), repeat=2):
            row = dual.layout(a, b, 0, 0)
            self.assertEqual(len(row.data), 20+8*max(a, b))
            self.assertEqual((row.left, row.right), ("0", "0"))
            for p, q, site in ((1, 0, -16-8*a), (0, 1, -20-8*b)):
                other = dual.layout(a, b, p, q)
                self.assertEqual([j for j in range(row.start, 0) if row[j] != other[j]], [site])

    def test_selection_and_second_pin(self):
        for a, b in (*product(range(4), repeat=2), (513, 512), (420, 420), (19, 1152)):
            for p in range(2):
                rows = [(p, q) if a <= b else (q, p) for q in range(2)]
                first, last = [dual.replay(a, b, *pair) for pair in rows]
                self.assertEqual(first[1:3], (4*min(a, b)+(5 if a <= b else 7), p))
                self.assertEqual(first[1:3], last[1:3])
                self.assertNotEqual(first[3], last[3])

    def test_scalar(self):
        for args in product(range(2), repeat=4):
            self.assertEqual(dual.replay(*args, "python")[1:], dual.replay(*args)[1:])
