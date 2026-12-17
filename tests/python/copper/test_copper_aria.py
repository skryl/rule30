from itertools import product
from unittest import TestCase

from research.copper.aria.copper_aria import calibrate, plate
from research.general.orbits.orbits import EXE


class TestAria(TestCase):
    def test_shift(self):
        for j in range(5, 11):
            for ages in product((5, 13, 21, 29), repeat=2):
                _, offset, pair, t = calibrate(j, ages)
                self.assertEqual(offset % 8, 4)
                self.assertEqual(pair, (int(ages[0] == ages[1]), 1))
                self.assertEqual(t+ages[1], 521 << j)

    def test_reference(self):
        for args in ((133, 517), (517, 133), (517, 517)):
            _, offset, _, _ = calibrate(12, args, native=EXE.is_file())
            self.assertGreaterEqual(offset, 4)

    def test_causal_pin(self):
        for n, b, edit, tail in product((1, 6), (0, 1), (False, True), ("0", "1", "11001")):
            d = 73+129*n
            _, hit, ring = plate(n, b, edit, tail)
            if b ^ edit:
                self.assertEqual((hit, ring), (d, (d-12,)))
            else:
                self.assertEqual((hit, ring), (None, ()))
