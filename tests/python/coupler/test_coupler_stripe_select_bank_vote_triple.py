import unittest
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_triple import (
    literal, replay,
)
from research.general.orbits.orbits import EXE


class SelectBankVoteTripleTests(unittest.TestCase):
    def test_inputs(self):
        words = {literal(*pins).data[:3] for pins in product(range(2), repeat=3)}
        self.assertEqual(len(words), 8)
        self.assertEqual(literal(0, 0, 1).data[:7], "0000000")

    def test_active(self):
        _, events = replay(1, 1, 1, 1, 8, "python")
        self.assertEqual(events, [(1, 1, 1, 0, 11)])

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for repeated physical gates")
    def test_all(self):
        for c, a, b in product(range(2), repeat=3):
            _, events = replay(c, a, b)
            self.assertEqual(events[0], events[2])
            self.assertEqual(events[0][3:], (c ^ (a & b), 9+2*b))
