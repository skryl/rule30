import unittest

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_route import (
    family, replay, trials,
)
from research.general.orbits.orbits import EXE


class SelectBankVoteEastRouteTests(unittest.TestCase):
    def test_family(self):
        self.assertEqual(list(family(97, 97*36)), [97*4, 97*20, 97*36])

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the long trajectories")
    def test_first(self):
        _, route = replay()
        self.assertEqual([s.time for s in route.scans], [131072, 524288])
        self.assertEqual([s.depth for s in route.scans], [17, 27])
        self.assertEqual(route.consumed[0][1], "0111111011")
        self.assertEqual(len(trials("01111", route)), 8)
