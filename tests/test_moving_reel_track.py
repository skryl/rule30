import unittest

from research.moving_reel.spark.moving_reel_spark import clock, encode
from research.moving_reel.track.moving_reel_track import PROGRAM, observations, pin, replay, turn
from research.general.orbits.orbits import EXE, cone


class TrackTests(unittest.TestCase):
    def test_launch(self):
        for n in (0, 2):
            for b, expected in (
                    (0, ((0, (0, PROGRAM)), (7, (1, "011")), (11, (0, PROGRAM)))),
                    (1, ((0, (1, PROGRAM)), (2, (0, "011010")), (5, (0, "011")),
                         (10, (1, "01")), (11, (1, PROGRAM))))):
                self.assertEqual(replay(b, 11, "python", delay=n)[1], expected)

    def test_single_cell(self):
        a, b = (cone(pin(d), -400, 401) for d in (0, 1))
        self.assertEqual([j-400 for j in range(len(a)) if a[j] != b[j]], [9])
        for d in (0, 1):
            seen = replay(d, 200, "python", single=True)[1]
            self.assertEqual(seen[0], (0, (d, "011")))
            self.assertEqual(seen[1], (3+d, turn(d, "011")))

    def test_flip(self):
        row = encode("0", full=True)
        start = clock(0)+13
        for k in (0, 7):
            t = start+11*k
            five = observations(row, t, 5, "python", edit=True)
            self.assertEqual(five, replay(1, 5, "python"))
            three = observations(row, t+7, 150, "python", edit=True)
            self.assertEqual(three, replay(0, 150, "python", single=True))

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_many_cycles(self):
        for d in (0, 1):
            self.assertEqual(len(replay(d, 11000, delay=3)[1]), 2001+2000*d)
            self.assertEqual(len(replay(d, 11000, single=True)[1]), 4001-2000*d)

    def test_invalid(self):
        for a, k in ((2, 0), (0, -1)):
            with self.assertRaises(ValueError):
                replay(a, k)
        with self.assertRaises(ValueError):
            replay(0, 3, delay=2, single=True)
