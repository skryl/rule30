import unittest

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_ruler_program import (
    replay, run,
)
from research.general.orbits.orbits import EXE


class SelectBankVoteEastRulerProgramTests(unittest.TestCase):
    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the long trajectories")
    def test_independent(self):
        _, rows = replay(1, 2, 1 << 21)
        self.assertEqual([r.program for r in rows], ["0", "1"])
        self.assertNotEqual(rows[0].levels, rows[1].levels)
        self.assertEqual([len(set(r.flags)) for r in rows], [4, 4])

    def test_invalid_spacing(self):
        with self.assertRaisesRegex(ValueError, "common return"):
            run("0", 2, 256, "python")
