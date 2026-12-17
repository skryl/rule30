from unittest import TestCase, skipUnless

from research.copper.scheduled.copper_scheduled import prepare, replay
from research.general.orbits.orbits import EXE


class TestCopperScheduled(TestCase):
    def test_calibration(self):
        for b in (0, 1):
            self.assertEqual(prepare(b), prepare(b, "10"))

    def test_bad_inputs(self):
        for b in (-1, 2):
            with self.assertRaises(ValueError):
                prepare(b)
        with self.assertRaises(ValueError):
            prepare(0, depth=0)
        with self.assertRaises(ValueError):
            prepare(0, wait=0)

    @skipUnless(EXE.is_file(), "the physical replay needs the native runner")
    def test_contact(self):
        for b in (0, 1):
            trial = prepare(b)
            self.assertEqual((trial.ticks, trial.station, trial.tap), (32, 1353, -15))
            for flip in (False, True):
                expected = (4361, 4362) if b ^ flip else (None, None)
                self.assertEqual(replay(trial, flip=flip)[1:], expected)
