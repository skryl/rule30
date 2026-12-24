import unittest
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_clock import (
    classes, replay,
)
from research.general.orbits.orbits import EXE


class SelectBankVoteClockTests(unittest.TestCase):
    def test_certificate(self):
        self.assertEqual(classes(), (64, 64))

    def test_halfway_false_signal(self):
        self.assertEqual(replay(0, 1, 0, 1, "python")[1], (0, 2048))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for all eight rows")
    def test_all_starts(self):
        for pins in product(range(2), repeat=3):
            _, starts = replay(*pins)
            self.assertEqual(starts, (0, 2048, 4096, 6144, 8192))
