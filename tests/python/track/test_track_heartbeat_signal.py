from itertools import product
import unittest

from research.general.rule30.rule30 import Row, words
from research.track.heartbeat_signal.track_heartbeat_signal import outside, windows


class SignalTests(unittest.TestCase):
    def test_returns(self):
        for w, site, start in product(words(4), (-3, 1, 5), (7, 21)):
            if "1" not in w:
                continue
            row = Row(w, -1, right="101")
            _, low, high = windows(row, site, start)
            actual = [bits[0] for bits in row.cone(site, site, max(low, high))]
            self.assertEqual(actual.index(0, start), low)
            self.assertEqual(actual.index(1, start), high)

    def test_empty_clock_interval(self):
        dates = [8**k for k in range(4)]
        self.assertFalse(outside(dates, 70, 6))
        self.assertFalse(outside(dates, 506, 6))
        for motif in ("1", "11", "11001"):
            for site in (-3, 0, 4):
                _, low, high = windows(Row(motif), site, 71)
                for t in (low, high):
                    self.assertTrue(outside(dates, t, 6))
                    self.assertTrue(71 <= t <= 505)

    def test_exterior_and_time(self):
        for row in (Row("1", 2), Row(""), Row("1", left="01")):
            with self.assertRaises(ValueError):
                windows(row, 1, 1)
        with self.assertRaises(ValueError):
            outside([1, 2, 3], 3, -1)
