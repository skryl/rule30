from itertools import product
from unittest import TestCase

from research.copper.refrain.copper_refrain import adjustments, replay
from research.general.orbits.orbits import EXE


class TestRefrain(TestCase):
    def test_bounds(self):
        for pins in product((0, 1), repeat=10):
            delta = adjustments(pins)
            self.assertEqual(delta, tuple(sorted(delta)))
            for j, (d, pin) in enumerate(zip(delta, pins)):
                self.assertEqual(d == 0, all(pins[:j+1]))
                self.assertLessEqual(d, 4 << j)
                self.assertEqual(d % (2 << j), 0)
                self.assertEqual((d >> (j+1)) & 1, 1-pin)

    def test_replay(self):
        _, bits, pins, lag, times = replay(native=EXE.is_file())
        self.assertEqual(bits, "101010101")
        self.assertEqual(pins, (1, 1, 1, 1, 1, 0, 0, 1, 1))
        self.assertEqual(lag, (0, 0, 0, 0, 0, 64, 128, 512, 1024))
        self.assertEqual(times[0], 0)
        self.assertTrue(all(a < b for a, b in zip(times, times[1:])))

    def test_other_polarities(self):
        for bias in (0, 4, 100, 228):
            self.assertEqual(replay(bias)[1], "101010101")
