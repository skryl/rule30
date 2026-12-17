import unittest

from research.queue_dial.skate.queue_dial_skate import phase, replay
from research.general.rule30.rule30 import Program


class Skate(unittest.TestCase):
    def test_generated(self):
        table = Program(("1", "0"))
        _, low, samples = replay(table, "01", 3)
        _, high, others = replay(table, "10", 3)
        self.assertEqual((samples, others), (61, 60))
        self.assertEqual(low[2].controls, high[2].controls)
        self.assertEqual((low[2].first, low[2].second), (25, 26))
        self.assertEqual((high[2].first, high[2].second), (26, 25))
        self.assertFalse(low[2].high)
        self.assertTrue(high[2].high)

    def test_adjacent_sites(self):
        # Both first differences occur at offset four but on opposite sites.
        _, reads, _ = replay(Program(("",)), "00", 2, west=1, diagnostic=True)
        self.assertEqual((reads[0].first, reads[0].second), (8, 9))
        self.assertFalse(reads[0].high)

    def test_seam(self):
        for b in ("0", "1"):
            _, reads, _ = replay(Program(("",)), b, 2, diagnostic=True)
            self.assertEqual(len(reads), 1)
            self.assertEqual(reads[0].high, b == "1")

    def test_pattern(self):
        self.assertTrue(all(phase(t) == phase(t+143) for t in range(143)))
