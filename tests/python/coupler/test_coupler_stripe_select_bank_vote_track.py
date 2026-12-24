import unittest

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_track import (
    replay, trials,
)
from research.general.orbits.orbits import EXE


@unittest.skipUnless(EXE.is_file(), "make orbit_fast for the long trajectories")
class SelectBankVoteTrackTests(unittest.TestCase):
    def test_accepted(self):
        _, events, rejected = replay()
        self.assertEqual([e.depth for e in events], [17, 19])
        self.assertEqual([e.contact for e in events], [131079, 262152])
        self.assertEqual([e.arrival for e in events], [131080, 262153])
        self.assertEqual(rejected, [393216])

    def test_variants(self):
        cases = trials()
        self.assertEqual(len(cases), 8)
        self.assertEqual(sum(b.kind == "skip" for a, b in cases.values()), 2)
        self.assertEqual({b.depth for a, b in cases.values()}, {19, 21, 23})
