import unittest

from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_layout import Row
from research.double_relay_bobbin_track.twin.double_relay_bobbin_track_twin import rows
from research.moving_reel.spool.moving_reel_spool import compact, replay
from research.two_ray.overview.two_ray import State


class SpoolTest(unittest.TestCase):
    table = rows((("decX", 1, 2), ("incY", 2), ("halt",)))

    def test_zero(self):
        p = replay(self.table, compact(State(0, 0, 0)), full=True)
        self.assertEqual(p.result, (4, 5, 8, 6, 5))
        q = replay(self.table, p.result)
        self.assertEqual(q.result, (18, 19, 21, 18, 20, 19))
        self.assertEqual(replay(self.table, q.result).result, ())

    def test_nonzero(self):
        p = replay(self.table, compact(State(0, 1, 0)))
        self.assertEqual(p.result, (4, 6, 5, 7, 4, 6, 5))
        q = replay(self.table, p.result)
        self.assertEqual(q.result, (9, 11, 10, 12, 9, 11, 10))
        self.assertEqual(replay(self.table, q.result).result,
                         (18, 20, 19, 19, 21, 18, 20, 19, 19))

    def test_unequal(self):
        table = (Row("prefix", True, (), (1, 1)), Row("prefix", False, (0,), ()))
        self.assertEqual(replay(table, (0, 1, 0, 1, 0, 0)).result, (1, 1, 0, 1, 1))
        self.assertEqual(replay(table, (0, 1, 0)).result, (1, 1))
