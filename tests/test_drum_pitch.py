import unittest

from research.drum.pitch.drum_pitch import install, replay


class DrumPitchTests(unittest.TestCase):
    def test_rearm(self):
        for start in (0, 1):
            for invert in (0, 1):
                _, count, bits, trials = replay(2, start, invert, 3)
                self.assertEqual(count, 120)
                self.assertEqual(bits, [start, start ^ invert]*2)
                self.assertEqual(trials, 21)

    def test_only_initial_pin_differs(self):
        for invert in (0, 1):
            a = install(1, 0, invert, 2)
            b = install(1, 1, invert, 3)
            self.assertEqual([i for i in range(a.start, 8) if a[i] != b[i]], [-1])

    def test_tails_and_backends(self):
        for invert in (0, 1):
            raw = replay(1, 1, invert, 2)
            scalar = replay(1, 1, invert, 2, "python", "101", "1101")
            self.assertEqual(raw[1:], scalar[1:])

    def test_bad_inputs(self):
        for args in ((0, 0, 0, 1), (1, 2, 0, 1), (1, 0, 2, 1), (1, 0, 0, 0)):
            with self.assertRaises(ValueError):
                install(*args)
