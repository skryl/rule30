"""Independent physical checks for delayed memory and first contact."""
import unittest

from research.general.marker_track import marker_track
from research.general.retained import retained


class ReadbackTests(unittest.TestCase):
    def test_interleaved_banks(self):
        # All 32 words, all three optional output flips, eight full returns.
        retained.check()

    def test_distant_marker_bit(self):
        for data in (0, 1):
            r = marker_track.marker(data, 0)
            self.assertEqual(r["flip"], -12161)
            self.assertEqual(r["first_contact"], 13500)
            self.assertEqual(r["inverted_sample"], (13526, 1344, 1-data))

    def test_first_active_block(self):
        for n in range(4):
            active = marker_track.stationary("0"*n+"1001")
            self.assertEqual(active["reports"][-1], 70*((1 << n)-1)+100)
            quiet = marker_track.stationary("0"*(n+1))
            self.assertEqual((quiet["contacts"], quiet["reports"]), ([], []))
