from unittest import TestCase, skipUnless

from research.coupler.stripe_select import coupler_stripe_select_bank_vote_east_ruler_program_drive_return as bank
from research.general.orbits.orbits import EXE


class ReturnTest(TestCase):
    def test_tiles(self):
        for tag, words in bank.TILES.items():
            self.assertEqual(len(words), 8)
            for n, word in enumerate(words):
                self.assertEqual(len(word), 30)
                self.assertEqual(word[16:19], f"{n:03b}")
                self.assertEqual(len(bank.record(tag, n >> 2, n >> 1 & 1, n & 1, "sum")), 66)

    def test_local_replay(self):
        self.assertEqual(bank.check_single()[1], 128)
        self.assertEqual(bank.check_many()[1], 96)

    @skipUnless(EXE.is_file(), "build orbit_fast for the four million tick replay")
    def test_direct(self):
        self.assertEqual(bank.check_first()[1:], (96, 22))
