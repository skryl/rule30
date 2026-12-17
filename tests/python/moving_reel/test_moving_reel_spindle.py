import unittest

from research.double_relay_bobbin_track.twin.double_relay_bobbin_track_twin import rows
from research.moving_reel.spindle.moving_reel_spindle import replay
from research.moving_reel.spool.moving_reel_spool import compact
from research.two_ray.overview.two_ray import State


class SpindleTest(unittest.TestCase):
    def test_both_routes(self):
        table = rows((("decX", 1, 2), ("incY", 0), ("halt",)))
        zero = replay(table, compact(State(0, 0, 0)))
        self.assertEqual(zero.frames, 73)
        self.assertEqual(zero.result, (18, 19, 21, 18, 20, 19))
        live = replay(table, compact(State(0, 1, 0)))
        self.assertEqual(live.frames, 104)
        self.assertEqual(live.result, (9, 11, 10, 12, 9, 11, 10))

    def test_interleaved(self):
        table = rows((("decY", 0, 1), ("halt",)))
        p = replay(table, (1, 0, 1, 3, 0, 1, 1))
        self.assertEqual(p.result, (1, 0, 2, 3, 0, 1, 2))

    def test_increment_and_stop(self):
        table = rows((("incX", 1), ("halt",)))
        p = replay(table, compact(State(0, 0, 0)))
        self.assertEqual(p.result, compact(State(1, 1, 0)))
        self.assertEqual(replay(table, p.result).result, ())
