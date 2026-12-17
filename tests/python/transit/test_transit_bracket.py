import unittest

from research.general.orbits.orbits import EXE
from research.transit.bracket.transit_bracket import TRIALS, replay, uncovered


class MovingRayTests(unittest.TestCase):
    def test_sharpness(self):
        for trial in TRIALS:
            with self.subTest(layout=trial.layout):
                a, b = trial.check()
                p = trial.gap
                self.assertEqual(uncovered(a, b, p, 1), [])
                self.assertEqual(uncovered(a, b, p-1, 1), [b-1])
                self.assertEqual(uncovered(a, b, 2*p+1, 2), [])
                self.assertEqual(uncovered(a, b, 2*p-1, 2), [p+b-1])
        with self.assertRaises(ValueError):
            uncovered(1, 2, 0, 3)

    def test_queue(self):
        self.assertEqual(replay(TRIALS[0], "python")[1], 96)

    @unittest.skipUnless(EXE.is_file(), "long moving rays use orbit_fast")
    def test_pilot(self):
        for trial in TRIALS[1:]:
            with self.subTest(layout=trial.layout):
                self.assertEqual(replay(trial)[1], 96)
