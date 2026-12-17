from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.moving_reel.overview.moving_reel import rule
from research.moving_reel.outpost.moving_reel_outpost import HOP, arm, board, replay
from research.moving_reel.station.moving_reel_station import PERIOD
from research.general.orbits.orbits import EXE
from research.general.recurrent.recurrent import _evolve


class MovingReelOutpost(TestCase):
    def test_transfer(self):
        for a in range(2):
            for v in range(2):
                for op, target in ((HOP, 6+v), (arm(a), v+4*(1-a))):
                    t, n, q = op
                    for fringe in range(1 << (2*t-n)):
                        row = q | (6+v+8*fringe) << n
                        self.assertEqual(_evolve(row, t) & 7, target)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            board("111", -1)
        with self.assertRaises(ValueError):
            replay("111", 4, flip=5)
        with self.assertRaises(ValueError):
            board("011", 4, polarity=0)
        with self.assertRaises(ValueError):
            board("011", 4, turns=0)


@skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build native replay and inverse")
class MovingReelOutpostNative(TestCase):
    def test_all_sources(self):
        for i in range(8):
            bits = f"{i:03b}"
            h = replay(bits, 0, east="11001", right="001")
            self.assertEqual(h.events, (1122,) if rule(*map(int, bits)) else ())
        self.assertEqual(replay("011", 0, 0).events, ())

    def test_diagnostic(self):
        blank = replay("111", 12)
        active = replay("011", 12)
        diff = [i for i, (x, y) in enumerate(zip(active.column, blank.column)) if x != y]
        self.assertEqual(diff, [1122+4*12+486])
        for k in (0, 6, 12):
            flipped = replay("011", 12, flip=k)
            self.assertEqual(flipped.column, blank.column)

    def test_ringing(self):
        for b in (0, 1):
            dates = tuple(2322+PERIOD*k for k in range(3))
            high = replay("011", 300, turns=3, polarity=b)
            low = replay("111", 300, turns=3, polarity=b, right="11100")
            edited = replay("111", 300, turns=3, polarity=b, flip=178)
            self.assertEqual(edited.column, high.column)
            self.assertEqual(high.events, dates if b else ())
            self.assertEqual(low.events, () if b else dates)
            diff = tuple(i for i, (x, y) in enumerate(zip(high.column, low.column)) if x != y)
            self.assertEqual(diff, tuple(t+486 for t in dates))
