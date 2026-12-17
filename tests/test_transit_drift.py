import unittest

from research.general.rule30.rule30 import Row
from research.transit.drift import transit_drift as drift


class DriftTests(unittest.TestCase):
    def test_silent_witnesses(self):
        _, q, r, ticks = drift.replay()
        self.assertEqual(q, drift.Coverage(-898, -45, 9, 7))
        self.assertEqual(r, drift.Coverage(-834, -17, 8, 7))
        self.assertEqual(ticks, 128)

    def test_packed_queue_differences(self):
        used, states = drift.queue_edge("python", chunk=4093)
        self.assertEqual(used, "python")
        a, b, c = states.values()
        self.assertEqual(a ^ b, 1)
        self.assertEqual((b ^ c) >> 1, 1)

    def test_walk_can_avoid_one_on_blank(self):
        with self.assertRaisesRegex(AssertionError, "surviving path"):
            drift.interior([Row("0")], -20, 20, 5)
