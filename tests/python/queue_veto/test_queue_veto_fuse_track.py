import unittest

from research.queue_veto.fuse_track.queue_veto_fuse_track import launch, gate
from research.general.rule30.rule30 import words


class FuseTrackTests(unittest.TestCase):
    def test_rank_ten(self):
        for p in ("0", "1", "00100", "001001"):
            self.assertEqual(launch(p, False), (10, "1000000000", 2101755, 2054 << 10))
            self.assertEqual(launch(p, True), (10, "0100000000", 2103801, 2056 << 10))

    def test_local_voltage(self):
        for tail in words(2):
            self.assertEqual(gate(True, tail)[1:], (43, 69))
            self.assertEqual(gate(False, tail)[1:], (None, None))
            self.assertEqual(gate(True, tail, flip=True)[1:], (None, None))
