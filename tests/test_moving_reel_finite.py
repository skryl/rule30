from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_home.hidden_tile_holly_home import stock
from research.moving_reel.bridge.moving_reel_bridge import calendar
from research.moving_reel.finite.moving_reel_finite import WEST, geometry, replay
from research.general.orbits.orbits import EXE


class Calendar(TestCase):
    def test_distance(self):
        for delay in (*range(202), calendar(0)[1]):
            for k in (0, 1, 3, 101, 10**6):
                m, release, edge = geometry(delay, k)
                self.assertEqual(m % 2, 0)
                self.assertLessEqual(17*(delay+24)+600, 6*m)
                self.assertLessEqual(m, 4*(delay+24)+300)
                self.assertEqual(release % 101, 27)
                self.assertEqual(edge % 101, 0)
                self.assertLessEqual(-edge, 1100+11*release)

    def test_sync(self):
        self.assertEqual(len(WEST), 101)
        for delay in range(101):
            _, release, _ = geometry(delay, 3)
            for i in range(101):
                self.assertEqual(stock(i+1684-10*release), stock(i))

    def test_invalid(self):
        for delay, k in ((-1, 0), (0, -1)):
            with self.assertRaises(ValueError):
                geometry(delay, k)


@skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build native replay and inverse")
class Native(TestCase):
    def test_exhaust(self):
        self.assertEqual(replay(0)[1:], (245488, (23941,)))
        self.assertEqual(replay(1)[1:], (245488, ()))

    def test_diagnostic(self):
        self.assertEqual(replay(0, diagnostic=True)[2], ())
        self.assertEqual(replay(1, diagnostic=True)[2], (23941,))

    def test_two(self):
        self.assertEqual(replay(0, rank=1, k=3)[1:], (506532, (22861, 49595)))
        self.assertEqual(replay(1, rank=1, k=3)[1:], (506532, ()))
