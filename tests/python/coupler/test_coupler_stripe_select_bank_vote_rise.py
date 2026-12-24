import unittest
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_rise import (
    loaded, replay,
)
from research.general.orbits.orbits import EXE


class SelectBankVoteRiseTests(unittest.TestCase):
    def test_literal(self):
        for bits in product(range(2), repeat=3):
            row = loaded(17, *bits)
            self.assertEqual(tuple(row[-i] for i in (17, 18, 19)), bits)
            self.assertEqual(sum(row[i] for i in range(-21, 0)), sum(bits))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the eight long trajectories")
    def test_double(self):
        _, base, signs, trials = replay()
        self.assertEqual([d.depth for d in base], [17, 19])
        self.assertEqual(len(trials), 8)
        for z in trials.values():
            active = (z.first ^ signs[0]) | (z.second ^ signs[1])
            self.assertEqual(z.next_depth == 19, bool(active))
