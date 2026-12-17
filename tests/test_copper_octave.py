from itertools import product
from unittest import TestCase

from research.copper.octave.copper_octave import check, word
from research.coupler.overview.coupler import replay


class TestOctave(TestCase):
    def test_filler(self):
        self.assertEqual(check([""]*5), 109)
        for z in product("01", repeat=5):
            self.assertEqual(check(z), 309)
        for h in range(2, 7):
            z = [("1100101"*(1 << h))[i:i+(1 << h)-1] for i in range(5)]
            self.assertEqual(check(z), 200*((1 << h)-1)+109)

    def test_single_choice(self):
        z = ["010", "111", "101", "001", "011"]
        self.assertEqual([i for i, (a, b) in enumerate(zip(word(z, 0), word(z, 1)))
                          if a != b], [8])
        self.assertRaises(ValueError, word, ["10"]*5, 0)

    def test_received(self):
        # Ordinary finite Rule 30 neighborhoods from the actual plate.
        for b, tail in product((0, 1), ("0", "110", "101101")):
            self.assertEqual(replay(5, b, tail)[1:],
                             (None, None) if b else (717, 718))
