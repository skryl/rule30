import unittest

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_relay import (
    convert, replay, trials,
)
from research.general.orbits.orbits import EXE


class SelectBankVoteEastRelayTests(unittest.TestCase):
    def test_inverse(self):
        head = 123456567, 998877
        mask = (1 << 100)-1
        for bits in range(32):
            word = f"{bits:05b}"
            out, before = convert(head, mask, 0, 10, word)
            back, after = convert(head, mask, 10, 0, out)
            self.assertEqual((back, after), (word, before))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the long trajectories")
    def test_wide(self):
        _, links = replay()
        self.assertEqual(len(links[0].sent), 15)
        self.assertEqual(len(trials("01111", links)), 4)

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the long trajectories")
    def test_short(self):
        _, links = replay(wide=False)
        self.assertEqual(len(links[0].sent), 2)
        self.assertEqual(len(trials("01111", links, wide=False)), 4)
