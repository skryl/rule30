import unittest

from research.hidden_tile.holly_sixteen_pass.hidden_tile_holly_sixteen_pass import DELAY, ENTRY, SYMBOLS, replay


class SixteenPassTests(unittest.TestCase):
    def test_delays(self):
        self.assertEqual(SYMBOLS, (0, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15))
        self.assertEqual(tuple(DELAY[i] for i in ENTRY), SYMBOLS)
        self.assertEqual(len(set(ENTRY)), 13)

    def test_all_phases(self):
        for i in range(16):
            with self.subTest(i=i):
                _, d, t, x = replay(i, 80, right="101011")
                self.assertEqual((d, t, x), (DELAY[i], 2258+9*DELAY[i], -656+11*DELAY[i]))

    def test_spun(self):
        for i in (0, 1, 6, 12, 15):
            with self.subTest(i=i):
                _, d, t, x = replay(i, 101, steps=9, right="1111001")
                m = DELAY[(i+9) % 16]
                self.assertEqual((d, t, x), (m, 2612+9*m, -698+11*m))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay(4, 79)
        with self.assertRaises(ValueError):
            replay(-1)


if __name__ == "__main__":
    unittest.main()
