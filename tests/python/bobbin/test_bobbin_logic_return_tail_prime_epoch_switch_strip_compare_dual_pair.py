"""Two independent literal triples, a selected Toffoli target and both reads."""

from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_dual_pair as pair


class StripCompareDualPairTest(TestCase):
    def test_literal_inputs(self):
        zero = (0, 0, 0)
        for a, b in product(range(3), repeat=2):
            base = pair.layout(a, b, zero, zero)
            self.assertEqual((base.left, base.right, len(base.data)), ("0", "0", 38+32*max(a, b)))
            for record, end in enumerate((-24-32*a, -36-32*b)):
                for bit in range(3):
                    pins = [zero, zero]
                    pins[record] = tuple(int(i == bit) for i in range(3))
                    row = pair.layout(a, b, *pins)
                    self.assertEqual([i for i in range(base.start, 0) if row[i] != base[i]], [end-bit])

    def test_all_pin_values(self):
        for a, b in ((0, 0), (0, 1), (1, 0), (1, 1), (2, 9), (8, 2), (58, 52), (51, 51)):
            _, t, total = pair.verify(a, b)
            self.assertEqual((t, total), (min(16*a+9, 16*b+15), 64))

    def test_first_and_second_updates(self):
        for a, b in ((1, 3), (2, 2), (3, 1), (35, 92)):
            fixed = (1, 0, 1)
            for p, e, r in product((0, 1), repeat=3):
                pins = ((p, e, r), fixed) if a <= b else (fixed, (p, e, r))
                _, t, left, right = pair.replay(a, b, *pins)
                value = right if b < a else left
                self.assertEqual(pair.decode(value), (int(b < a), p, e, r ^ (p & e)))
                self.assertIn(t-16*min(a, b), (9, 15))

    def test_independent_scalar(self):
        for a, b in product(range(2), repeat=2):
            args = a, b, (1, 1, 0), (1, 0, 0)
            self.assertEqual(pair.replay(*args, "python")[1:], pair.replay(*args)[1:])
