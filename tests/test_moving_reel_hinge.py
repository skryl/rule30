import unittest

from research.moving_reel.hinge.moving_reel_hinge import EXAMPLE, replay
from research.two_ray.overview.two_ray import State


class HingeTest(unittest.TestCase):
    def test_low(self):
        a = replay(EXAMPLE, State(0, 0, 0), edit=True)
        b = replay(EXAMPLE, State(0, 1, 0))
        self.assertEqual((a.label, a.handoff, a.second, a.alarm), (2, 0, 143, 306))
        self.assertEqual((b.label, b.handoff, b.second, b.alarm), (1, 143, 286, None))
        self.assertEqual(b.result, (0, 1, 2))

    def test_high(self):
        a = replay(EXAMPLE, State(0, 0, 1))
        b = replay(EXAMPLE, State(0, 1, 1))
        self.assertEqual((a.label, b.label), (2, 1))
        self.assertEqual(a.result, b.result)
        self.assertEqual(a.result, (0, 1, 2))
