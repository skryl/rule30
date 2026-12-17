import unittest

from research.queue_dial.dawn.queue_dial_dawn import OFFSETS, PATTERN, matches, plateau, startup


class Dawn(unittest.TestCase):
    def test_seven(self):
        self.assertEqual(len(PATTERN), 13)
        self.assertEqual(PATTERN.count("?"), 6)
        self.assertEqual(sum(matches(f"{w:013b}") for w in range(8192)), 64)

    def test_pattern_clock(self):
        for angle in range(12):
            _, quiet = plateau(angle, False)
            _, high = plateau(angle, True)
            self.assertEqual(quiet, [])
            self.assertEqual(high[0], OFFSETS[angle])
            for start in range(204-67):
                self.assertEqual(sum(start <= t < start+68 for t in high), 1)

    def test_opening_required(self):
        _, row = startup()
        self.assertTrue(matches(row))
