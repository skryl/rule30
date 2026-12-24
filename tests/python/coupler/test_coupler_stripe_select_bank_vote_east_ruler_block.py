import unittest

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_ruler_block import (
    replay, transfer,
)
from research.general.orbits.orbits import EXE


class SelectBankVoteEastRulerBlockTests(unittest.TestCase):
    def test_prefix(self):
        a = ["00", "01", "10", "11"]
        transfer(a, ["11", "10", "00", "01"], 2)
        with self.assertRaises(AssertionError):
            transfer(a, ["11", "00", "01", "10"], 2)

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the long trajectories")
    def test_all_phases(self):
        _, markers, phases, targets, scans = replay(3, 2)
        self.assertEqual(len(phases), 7)
        self.assertEqual(len(scans), 128)
        self.assertEqual({p.depth for p in phases}, {17, 19, 21})
        self.assertEqual(markers[0], 23)
        self.assertEqual(len(targets), 16)
        self.assertTrue(all(len(set(p.words)) == 8 for p in phases))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the long trajectories")
    def test_unavailable_phase(self):
        with self.assertRaisesRegex(ValueError, "advances"):
            replay(2, 3)
