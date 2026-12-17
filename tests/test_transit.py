from math import gcd
import unittest

from research.general.transitivity.transit import cycle, shift_register, verify_nine, visit_times


class TestTransit(unittest.TestCase):
    def test_inverse(self):
        for k in range(3, 11):
            self.assertEqual({shift_register(w, k) for w in range(1 << k)}, set(range(1 << k)))

    def test_clipped_rule30(self):
        period, count, final = verify_nine()
        self.assertEqual((period, count), (1839, 512))
        self.assertLess(final, period)

    def test_other_cycle(self):
        states = cycle(9, 1)
        self.assertEqual(len(states), 400)
        self.assertEqual(gcd(9, len(states)), 1)
        for word, time in enumerate(visit_times(states, 9, 7)):
            self.assertEqual(states[9 * time % 400] & 127, word)

    def test_stride(self):
        # A spatially complete cycle can miss words when sampling at multiples of k.
        states = cycle(6, 1)
        self.assertEqual(len(states), 63)
        self.assertEqual(len({s & 31 for s in states}), 32)
        with self.assertRaises(ValueError):
            visit_times(states, 6, 5)


if __name__ == "__main__":
    unittest.main()
