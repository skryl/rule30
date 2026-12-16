from unittest import TestCase, skipUnless

from branch import INVERSE_EXE
from moving_reel_fixed import PERIOD, SITE, TICK, date
from moving_reel_switch import replay
from orbits import EXE


class MovingReelSwitch(TestCase):
    def test_bounds(self):
        for args in [(0, 0, 9), (1, 0, 0), (2, 0, 1), (0, -1, 2)]:
            with self.assertRaises(ValueError):
                replay(*args)

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_first_and_last(self):
        first = replay(0, 0, 1)
        self.assertEqual((first.site, first.tick), (SITE, TICK+PERIOD))
        self.assertEqual(first.stored, "01111111")
        self.assertEqual(first.copied, "11111111")
        self.assertEqual(first.starts, ())
        last = replay(1, 0, 8)
        self.assertEqual(last.tick, TICK+PERIOD*8)
        self.assertEqual(last.stored, "11111111")
        self.assertEqual(last.copied, "11111110")
        self.assertEqual(last.starts, (date(0),))
