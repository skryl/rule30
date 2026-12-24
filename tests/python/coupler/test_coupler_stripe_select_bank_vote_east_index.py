import unittest

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_index import (
    cases, launch, prefix,
)
from research.general.orbits.orbits import EXE


class SelectBankVoteEastIndexTests(unittest.TestCase):
    def test_columns(self):
        for a in range(16):
            for b in range(16):
                expected = 0
                for i in range(4):
                    expected |= ((expected ^ (a | b)) >> i & 1) << (i+1)
                self.assertEqual(prefix(a, b, 31), expected)

    def test_words(self):
        self.assertEqual(list(cases("101", False)), ["101", "001", "111", "100"])
        self.assertEqual(len(list(cases("00", True))), 4)

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the long trajectories")
    def test_choices(self):
        _, _, ref, answers = launch(every=True)
        self.assertEqual(len(answers), 8)
        self.assertEqual({item[0] for item in answers.values()}, {17, 18, 19})
        self.assertEqual(answers[ref, 0], (19, 21, 1))
        self.assertEqual(answers[ref, 1], (19, 21, 0))
