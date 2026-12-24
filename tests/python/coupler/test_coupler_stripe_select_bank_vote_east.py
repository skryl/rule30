import unittest

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east import (
    encode, replay, trials,
)
from research.general.orbits.orbits import EXE


class SelectBankVoteEastTests(unittest.TestCase):
    def test_encoding(self):
        for w in ("", "00", "010", "10111", "1100"*32):
            row = encode(w)
            self.assertEqual(row.start, 0)
            self.assertEqual(row.data[32:], w+"1")

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the long trajectories")
    def test_records(self):
        _, visits, records = replay("01111")
        self.assertEqual([v.time for v in visits], [131072, 262144, 393216, 524288])
        self.assertEqual([v.time for v in records], [131072, 262144, 524288])
        self.assertEqual([v.depth for v in records[:2]], [17, 23])

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the long trajectories")
    def test_one_bit(self):
        for bit in (0, 1):
            _, _, (a, b) = replay("0"+str(bit))
            self.assertEqual((a.time, a.marker, a.depth), (262144, 15, 17))
            self.assertEqual((a.first, a.second), (1, bit))
            self.assertEqual((b.time, b.marker, b.depth), (524288, 16+2*bit, 17+2*bit))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the long trajectories")
    def test_western_trials(self):
        self.assertEqual(trials(), (131072, 0, 1))
