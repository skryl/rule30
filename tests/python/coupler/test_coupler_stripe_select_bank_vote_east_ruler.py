import unittest

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_ruler import (
    PERIOD, code, rank, replay,
)
from research.general.orbits.orbits import EXE


class SelectBankVoteEastRulerTests(unittest.TestCase):
    def test_code(self):
        self.assertEqual([rank(i) for i in range(1, 9)], [0, 1, 0, 2, 0, 1, 0, 3])
        self.assertEqual(code(["00", "11", "01", "10"], 2), "10")
        with self.assertRaises(AssertionError):
            code(["00", "01", "10", "11"], 2)

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the long trajectories")
    def test_complete(self):
        _, levels, turns, _ = replay()
        self.assertEqual(turns[0].sender.depth, 17)
        self.assertEqual(len(turns), 64)
        self.assertEqual(len(set(t.word for t in turns)), 32)
        self.assertEqual(len(set(t.flags for t in turns)), 32)
        self.assertEqual(set(t.receiver.marker for t in turns), set(levels))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the long trajectories")
    def test_odd_spacing(self):
        _, levels, turns, _ = replay(3, 3*PERIOD)
        self.assertEqual(turns[0].sender.depth, 17)
        self.assertEqual(turns[-1].receiver.marker, levels[4])
