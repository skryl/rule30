import unittest
from itertools import product

from research.coupler.flute_pins.coupler_flute_pins import basin, certify, install, key, replay


class PinTests(unittest.TestCase):
    def test_literal_wires(self):
        for r, s in product((0, 1), repeat=2):
            row = install(r, s, "10")
            self.assertEqual((row[12], row[9]), (r, 1-s))
            self.assertEqual((row[19], row[20]), (1, 0))
            self.assertEqual(key(1-r, s) ^ key(r, s), 1 << 12)
            self.assertEqual(key(r, 1-s) ^ key(r, s), 1 << 9)
        with self.assertRaises(ValueError):
            key(0, 2)

    def test_closed_basin(self):
        sizes, lock = basin()
        self.assertEqual(sizes, [512, 424, 171, 125])
        for r, s in product((0, 1), repeat=2):
            expected = (4, 4, 0) if r and s else (4, 0)
            self.assertEqual(certify(lock, r, s), expected)
        for s in (0, 1):
            self.assertEqual(certify(lock, 1, s, True), (4, 0) if s else (4, 4, 0))

    def test_native(self):
        for r, s, tail in product((0, 1), (0, 1), ("0", "1", "101001", "000011101")):
            _, values, t = replay(r, s, tail, 40)
            self.assertEqual(t, 44 if r and s else 28)
            self.assertEqual(values[3:], [1]*37)
            if r:
                self.assertEqual(replay(r, s, tail, 40, edit=True)[2], 72-t)
