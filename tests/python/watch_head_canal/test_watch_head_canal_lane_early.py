from unittest import TestCase

from research.general.orbits.orbits import EXE
from research.watch_head_canal.lane_early.watch_head_canal_lane_early import WIDTH, cone, locked, replay


class CanalLaneEarly(TestCase):
    def test_proposal(self):
        self.assertEqual(len(cone().data), WIDTH*2)
        self.assertEqual(cone().start, -WIDTH)

    def test_phase_locks(self):
        for code, phase in ((1959, 7), (1208, 8), (212, 10)):
            self.assertTrue(locked(code, phase))
        self.assertFalse(locked(1, 0))

    def test_cones(self):
        if not EXE.is_file():
            self.skipTest("full four-cone replay requires orbit_fast for the quick suite")
        self.assertIsNone(replay())
        self.assertEqual(replay("head"), (-77032, -77039, 7, 1959))
        self.assertEqual(replay("birth"), (-68544, -68552, 8, 1208))
        self.assertEqual(replay("parent"), (-68095, -68101, 10, 212))
