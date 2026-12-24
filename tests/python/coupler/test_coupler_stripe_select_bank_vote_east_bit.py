import unittest

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_bit import (
    initial, replay, trials,
)
from research.general.orbits.orbits import EXE


class SelectBankVoteEastBitTests(unittest.TestCase):
    def test_one_change(self):
        x, y = initial(0), initial(1)
        self.assertEqual([x.start+i for i, (u, v) in enumerate(zip(x.data, y.data))
                          if u != v], [33])

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the long trajectories")
    def test_consecutive(self):
        _, pairs = replay()
        self.assertEqual([p.sender for p in pairs], [262144, 786432])
        self.assertEqual([p.answer for p in pairs], [1, 0])
        self.assertEqual([p.depth for p in pairs], [19, 21])
        self.assertEqual([p.new for p in pairs], [0, 0])

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the long trajectories")
    def test_trials(self):
        table = trials()
        self.assertEqual(len(table), 8)
        for (b, k, z), record in table.items():
            self.assertEqual(record.new, z ^ (1-(b & k)))
            self.assertEqual(record.answer, b ^ k)

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the long trajectories")
    def test_free_suffix(self):
        _, pairs = replay(1, 1, 0, west="010001110100011010")
        self.assertEqual([p.answer for p in pairs], [0, 1])
        self.assertEqual([p.new for p in pairs], [1, 1])
