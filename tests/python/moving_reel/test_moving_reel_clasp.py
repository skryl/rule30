import unittest

from research.moving_reel.clasp.moving_reel_clasp import replay
from research.two_ray.overview.two_ray import State


class ClaspTest(unittest.TestCase):
    def test_zero_stops(self):
        program = (("decX", 0, 1), ("halt",))
        self.assertEqual(replay(program, State(0, 0, 0)).alarm, 306)
        # The later zero candidate and all data lows are actively suppressed.
        self.assertEqual(replay(program, State(0, 1, 0)).result, (0, 1, 2))

    def test_nonzero_stops(self):
        program = (("decY", 1, 0), ("halt",))
        self.assertEqual(replay(program, State(0, 0, 0)).result, (0, 1, 2))
        self.assertEqual(replay(program, State(0, 1, 1)).alarm, 449)

    def test_initial_stop(self):
        self.assertEqual(replay((("halt",),), State(0, 0, 0)).alarm, 306)
