import unittest
from itertools import product

from research.drum.mirror.drum_mirror import PADS, reads, replay, writes


class DrumMirrorTests(unittest.TestCase):
    def test_all_branches(self):
        for bits in product("01", repeat=3):
            word = "".join(bits)
            for lag in PADS:
                with self.subTest(word=word, lag=lag):
                    _, before, sent, received, _ = replay(word, lag)
                    self.assertEqual((sent, received), (word, word))
                    if lag == 1:
                        self.assertEqual(before, "000")
                    alt = replay(word, lag, "python", "101", "1100")
                    self.assertEqual(alt[1:4], (before, sent, received))

    def test_coordinates(self):
        self.assertEqual(writes(), [(8, -1, 1), (47, -19, 1), (86, -37, 1)])
        self.assertEqual(reads(3), [(117, -55, 1), (234, -109, 1), (351, -163, 1)])

    def test_errors(self):
        for word, lag in (("11", 1), ("111", 2), ("1100", 3)):
            with self.assertRaises(ValueError):
                replay(word, lag)
