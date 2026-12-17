from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.moving_reel.bridge.moving_reel_bridge import calendar, replay
from research.general.orbits.orbits import EXE


class Bridge(TestCase):
    def test_ordinary_source(self):
        for n in (0, 1, 9):
            k, t, depth, m = calendar(n)
            self.assertEqual(k, 92+14*n)
            self.assertEqual(t % 128, 0)
            self.assertEqual(m % 2, 0)
            self.assertGreaterEqual(6*m, 17*(t+24)+(256 << depth)+600)

    def test_reject_bad_setup(self):
        for k, v, t, u in ((-1, 0, 0, 2), (0, 2, 0, 2), (1, 1, -1, 2), (0, 0, 0, 1)):
            with self.assertRaises(ValueError):
                replay(k, v, t, u)

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build native replay and inverse")
    def test_physical(self):
        for k, delay in ((0, 128), (1, 257)):
            for v in (0, 1):
                _, m, events = replay(k, v, delay, 4)
                first = delay+10*m+14511
                self.assertEqual(events, () if v else (first, first+26734))
