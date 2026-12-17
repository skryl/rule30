import unittest

from research.double_relay_bobbin_track.post_seam_short.double_relay_bobbin_track_post_seam_short import Flight, replay


class ShortLaunchTests(unittest.TestCase):
    def test_00(self):
        self.assertEqual(replay("0001"),
                         Flight(175, 64535, "01000", "01100", -79939, 79055, 14038))

    def test_01(self):
        self.assertEqual(replay("001"),
                         Flight(181, 64541, "01001", "01100", -79945, 79061, 14038))

    def test_10(self):
        self.assertEqual(replay("1001"),
                         Flight(175, 64535, "01100", "01100", -79939, 79055, 14038))

    def test_11(self):
        self.assertEqual(replay(),
                         Flight(181, 64541, "01101", "01101", -79945, 79061, 14038))
