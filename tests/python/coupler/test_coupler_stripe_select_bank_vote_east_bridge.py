import unittest

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_bridge import (
    replay, trials,
)
from research.general.orbits.orbits import EXE


@unittest.skipUnless(EXE.is_file(), "make orbit_fast for the long trajectories")
class SelectBankVoteEastBridgeTests(unittest.TestCase):
    def test_connected(self):
        _, links = replay()
        link = links[0]
        self.assertEqual((link.sender.depth, link.receiver.depth), (17, 23))
        self.assertEqual(link.answers, "011111")
        self.assertEqual(link.reference, "011101")
        self.assertEqual(link.dates, (131084, 131086, 131087, 131088, 131089, 131090))
        cases = trials("01111", link)
        self.assertEqual(len(cases), 8)
        self.assertEqual({pair for (pair, _), d in cases.items() if d > 23}, {"01"})

    def test_repeat(self):
        _, links = replay("00", 524288)
        self.assertEqual(links, [])

    def test_advance(self):
        _, (link,) = replay("01", 524288)
        self.assertEqual((link.sender.depth, link.receiver.depth), (17, 19))
        self.assertEqual((link.answers, link.reference), ("111", "101"))
        cases = trials("01", link)
        self.assertEqual((cases["10", "1"], cases["10", "0"]), (21, 23))

    def test_no_clock(self):
        with self.assertRaises(ValueError):
            replay("01111", 1024)
