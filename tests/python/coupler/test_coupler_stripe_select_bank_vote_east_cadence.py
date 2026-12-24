import unittest

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_cadence import (
    replay,
)
from research.general.orbits.orbits import EXE


@unittest.skipUnless(EXE.is_file(), "make orbit_fast for the long trajectories")
class SelectBankVoteEastCadenceTests(unittest.TestCase):
    def test_exhaustive(self):
        _, rows, ref, results = replay()
        self.assertEqual(len(rows), 32)
        self.assertEqual([a.depth for a in rows[0][:-1]], [17, 21])
        self.assertEqual(len(results), 8)
        self.assertEqual(set(results.values()), {21, 22, 23})
        self.assertEqual([results[(ref, c)] for c in "01"], [23, 23])
