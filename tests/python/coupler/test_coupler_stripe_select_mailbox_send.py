"""Literal gate bits, simultaneous copies at arrival and nonlinear reuse."""

from itertools import product
from unittest import TestCase

from research.coupler.stripe_select.coupler_stripe_select_mailbox_send import PINS, replay, reuse, seed


class DelayedBankTests(TestCase):
    def test_literal(self):
        for c in (0, 1):
            for a, b in PINS:
                row, t, j = seed(1, (1,), c, a, b)
                base, _, _ = seed(1, (1,), c, 0, 0)
                self.assertEqual((t, j), (161, 118))
                self.assertEqual(row.data, base.data[:-2]+f"{a}{b}")
                self.assertEqual(row.data[j-2*t-row.start], str(c))
                self.assertEqual(row.start+len(row.data)-2, j-24)

    def test_transfer(self):
        for c in (0, 1):
            for n in range(3):
                for bits in product((0, 1), repeat=n):
                    for a, b in PINS:
                        self.assertEqual(replay(0, bits, c, a, b)[1], 105)

    def test_copies(self):
        for a, b in PINS:
            self.assertEqual(replay(59, (), 1, a, b)[1:], (3409, 30, 614))

    def test_return(self):
        for c in (0, 1):
            self.assertEqual(reuse(0, c)[1:], (1622, (c, 1-c, c, c)))

    def test_inputs(self):
        for bad in ((-1, (), 0, 1, 0), (0, (1, 0, 1), 0, 1, 0),
                    (0, (), 0, 1, 2), (0, (0, -1), 1, 0, 1)):
            with self.assertRaises(ValueError):
                seed(*bad)
