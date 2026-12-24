import unittest

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_ruler_suffix import replay
from research.general.orbits.orbits import EXE


@unittest.skipUnless(EXE.is_file(), "make orbit_fast for the long trajectories")
class SelectBankVoteEastRulerSuffixTests(unittest.TestCase):
    def test_first_guard(self):
        _, rows, count = replay(3, 2)
        self.assertEqual(count, 20)
        self.assertEqual(rows[0].taps[0], 0)
        self.assertEqual(set(rows[0].controls), {"00", "01", "10", "11"})
        self.assertEqual(min(rows[0].destinations), 24)

    def test_disjoint_slots(self):
        _, rows, _ = replay(3, 1)
        self.assertGreater(rows[0].taps[0], 0)
        self.assertEqual(rows[1].taps[0], 0)
