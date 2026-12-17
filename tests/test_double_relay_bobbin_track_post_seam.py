import unittest

from research.double_relay_bobbin_track.post_seam import double_relay_bobbin_track_post_seam as seam


class SeamTests(unittest.TestCase):
    def test_discrepancy(self):
        self.assertEqual(seam.discrepancy("1011", "0000011"), -4)
        self.assertIsNone(seam.discrepancy("1011", "0001011"))
        self.assertIsNone(seam.discrepancy("", "1110"))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            seam.probe(-1)

    def test_immediate(self):
        self.assertEqual(seam.probe(0), seam.Front(0, -15564, "01", "01", "10"))

    def test_one_hop(self):
        self.assertEqual(seam.probe(1), seam.Front(1, -79925, "10", "01", "10"))

    def test_initial_edit(self):
        self.assertEqual(seam.edit(), seam.Launch(181, -79945, -79764, "01101", "10"))
