import unittest

from research.moving_reel.needle.moving_reel_needle import reload, replay, word
from research.two_ray.overview.two_ray import EXAMPLE, State


class NeedleTest(unittest.TestCase):
    def test_returns(self):
        runs = list(replay(EXAMPLE, State(0, 1, 0), 100))
        self.assertEqual([p.result for p in runs],
                         [(0, 1, 3), (0, 1, 1, 2), (0, 1, 1, 4), (0, 1, 5), ()])
        self.assertEqual([p.frames for p in runs], [18, 18, 19, 18, 10])

    def test_zero_y(self):
        program = (("decY", 1, 2), ("halt",), ("incX", 0))
        for y in (0, 1, 2):
            s = State(0, 1, y)
            self.assertEqual(reload(program, word(s), full=y == 0).result,
                             word(s.step(program)))
        self.assertEqual(reload(program, ()).result, ())

    def test_countdown(self):
        program = (("decX", 0, 1), ("halt",))
        runs = list(replay(program, State(0, 3, 0), 10))
        self.assertEqual([p.result.count(0) for p in runs], [4, 2, 1, 1, 0])
        self.assertEqual([p.result[-1] for p in runs[:-1]], [2, 2, 2, 3])
