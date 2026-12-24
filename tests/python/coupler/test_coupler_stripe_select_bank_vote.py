import unittest
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank_vote import (
    diagnostic, replay, seed,
)
from research.general.orbits.orbits import EXE


class SelectBankVoteTests(unittest.TestCase):
    def test_pins(self):
        for p, q, r in product(range(2), repeat=3):
            row = seed(p, q, r)
            self.assertEqual((row[1], row[3], row[21]), (p, q, r))
            self.assertEqual((row[-1], row[32]), (0, 0))

    def test_either_increment(self):
        for r in range(2):
            _, numbers = replay(1, 1, r, cycles=1, backend="python")
            self.assertEqual(numbers, (3, 1+r))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for all eight rows")
    def test_feedback(self):
        for p, q, r in product(range(2), repeat=3):
            _, numbers = replay(p, q, r)
            self.assertEqual(numbers, tuple((2*p+q+k*(2+r)) % 4 for k in range(5)))
            diagnostic(p, q, r)
