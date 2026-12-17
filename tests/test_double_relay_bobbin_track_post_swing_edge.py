from itertools import product
from unittest import TestCase

from research.double_relay_bobbin_track.post_swing_edge.double_relay_bobbin_track_post_swing_edge import horizon, replay


class TestEdgeSwing(TestCase):
    def test_both_pins(self):
        for value, flip in product((0, 1), (0, 396, 440)):
            expected = bool(value) == bool(flip)
            self.assertEqual(replay(value, flip=flip)[1], 1376 if expected else None)
            self.assertEqual(replay(value, 4096, flip=flip)[1], 4107 if expected else None)

    def test_suffix_and_distance(self):
        for value in (0, 1):
            _, first = replay(value, 1500, site=158, suffix="101100"*100, backend="python")
            if value:
                self.assertIsNone(first)
            else:
                self.assertTrue(1511 <= first <= horizon(158, 1500))

    def test_bad_request(self):
        for site, t in [(136, 0), (200, -1)]:
            with self.assertRaises(ValueError):
                horizon(site, t)
        with self.assertRaises(ValueError):
            replay(0, flip=407)
