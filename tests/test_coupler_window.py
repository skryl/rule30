import unittest

from research.coupler.wake.coupler_wake import replay as wake_replay, seed
from research.coupler.window.coupler_window import check, replay


class TestWindow(unittest.TestCase):
    def test_reduced_cones(self):
        self.assertEqual(check(), 1768)

    def test_both_slots(self):
        for backend in ("auto", "python"):
            for n in (0x1316, 0xF316):
                self.assertEqual(replay(seed(n), 130, backend)[1:], (37, 39))
                self.assertEqual(replay(seed(n-256), 130, backend)[1:], (None, None))

    def test_short_header(self):
        row = seed(0xE496)
        self.assertEqual(wake_replay(row, 130)[1:], (17, None, None))
        self.assertEqual(replay(row, 130)[1:], (None, None))

    def test_initial_suffixes(self):
        for bits in range(64):
            row = seed(0x16 | bits << 5)
            _, marker, hit = replay(row, 131)
            if hit is None:
                self.assertTrue(marker is None or marker > 129)
            else:
                self.assertEqual(marker, hit-2)
