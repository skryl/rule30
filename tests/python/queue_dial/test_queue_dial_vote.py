import unittest

from research.queue_dial.vote.queue_dial_vote import MASKS, dates, geometry, replay, source, tape


class DialVoteTest(unittest.TestCase):
    def test_source_cube(self):
        for m in (0, 1, 10, 127, 128):
            times = [source(m, b) for b in MASKS]
            self.assertEqual(len(set(times)), 8)
            for b in MASKS:
                self.assertEqual(len(tape(m, b)), 9*m+8)
        self.assertEqual(dates(127).bit_length(), 12300)

    def test_alignment(self):
        for i in range(1517, 1517+533):
            link, tick = geometry(i)
            self.assertEqual(tick-i, 41-41*link)
        with self.assertRaises(ValueError):
            geometry(1000)

    def test_votes(self):
        replay(1550)
        self.assertEqual(replay(1517, "python"), "python")
