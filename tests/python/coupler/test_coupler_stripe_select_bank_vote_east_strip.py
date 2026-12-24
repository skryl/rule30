import unittest

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_strip import (
    bounds, exhaustive, guards,
)
from research.general.orbits.orbits import EXE


class SelectBankVoteEastStripTests(unittest.TestCase):
    def test_boundaries(self):
        self.assertEqual(bounds(3), (20, 155))
        for m in range(3):
            count, t, last = exhaustive(m)
            self.assertEqual(count, 1 << bounds(m)[0])
            self.assertTrue(last is None or last < t)

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the long trajectories")
    def test_gate_support(self):
        _, results = guards()
        self.assertEqual([item[0] for item in results], [17, 27])
        self.assertTrue(all(min(a[0], b[0]) >= 32 for _, a, b in results))
