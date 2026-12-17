import unittest

from research.moving_reel.bloom.moving_reel_bloom import PROGRAM, deck, duration, encode, output, replay
from research.general.orbits.orbits import EXE, first, sample
from research.general.rule30.rule30 import words


class BloomTests(unittest.TestCase):
    def test_isolated(self):
        self.assertEqual(output(encode("1"), 0, 13, "python"), PROGRAM)
        self.assertEqual(output(encode("0"), 0, 1, "python"), "0")

    def test_all_words(self):
        for word in words(4):
            expected = word.replace("1", PROGRAM)
            for ending in ("!", "10"):
                row = encode(word+ending)
                self.assertEqual(output(row, 0, len(expected), "python"), expected)

    def test_short(self):
        for u in words(5):
            if u:
                a = replay(u)
                self.assertEqual(a.output, a.true_half[1::2].replace("1", PROGRAM))
                self.assertEqual(a.first is None, "1" in a.true_half[1::2])

    def test_full(self):
        a = replay("10000000100000001000", full=True)
        b = replay("10000000000000001000", full=True)
        self.assertEqual((a.true_half, a.output, a.even_image), ("111", PROGRAM, 2*PROGRAM))
        self.assertEqual((b.true_half, b.output, b.first), ("101", "0", 196))

    def test_low_veto(self):
        u = "10000000000000001000"
        z = encode(deck(u))
        trigger = 196
        flip = (trigger-31, 9)
        self.assertEqual(first(z, "0011", trigger, "python", site=-2)[1], trigger)
        self.assertIsNone(first(z, "0011", 800, "python", site=-2, flip=flip)[1])
        windows = [(trigger-20+11*i, -127, 1) for i in range(26)]
        self.assertEqual("".join(sample(z, windows, "python", flip=flip)[1]), 2*PROGRAM)

    def test_bounds(self):
        for u in words(8):
            self.assertLessEqual(len(deck(u)), len(u)+3*max(1, len(u).bit_length()))
            if u and len(u) % 2 == 0:
                self.assertEqual(deck(u), "0"+deck(u[::2]))

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_variable_length(self):
        word = "001110010101000110001"
        row = encode(word+"!0010")
        self.assertEqual(output(row, 0, duration(word)//11, "auto"), word.replace("1", PROGRAM))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay("")
        with self.assertRaises(ValueError):
            encode("2")
