import unittest

from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import WIDTHS
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.overview.tag_relay_apex_lane import DELAY, board, point, replay


class ApexLane(unittest.TestCase):
    def test_single_board(self):
        base = board(0, backend="python")
        self.assertEqual((base.start, len(base.left)), (-3967, 101))
        self.assertEqual(len(set(DELAY)), 16)
        for i, width in enumerate(WIDTHS):
            row = board(i, right="110001")
            self.assertEqual((row.start, len(row.data)), (-3967, 3967+width))
            self.assertEqual(row.data[:3967], base.data[:3967])
            self.assertEqual(replay(i, right="110001")[1:], (DELAY[i], *point(148, DELAY[i])))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_long_lane(self):
        for i in range(16):
            self.assertEqual(replay(i, 1838, right="10")[1], DELAY[i])

    def test_bad_distance(self):
        with self.assertRaises(ValueError):
            replay(0, 147)
