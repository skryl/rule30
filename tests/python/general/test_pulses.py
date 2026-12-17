import unittest

from research.general.pulses import pulses


class PulsesTest(unittest.TestCase):
    def test_one_and_three(self):
        self.assertEqual(pulses.check(1, 3), ((2, 10, 266), 32))

    def test_controlled(self):
        self.assertEqual(pulses.check(2, 2), ((4, 36), 32))
        self.assertEqual(pulses.check(3, 2), ((8, 264), 64))

    def test_uniform_bound(self):
        # The exact uniform schedule in Lean for m = 0 and k = 1.
        self.assertEqual(pulses.check(1, 2, (2, 18)), ((2, 18), 16))

    def test_independent_sites(self):
        x = pulses.seed((1, 0, 1), 0, (1, 1), (8, 264))
        self.assertEqual(x, (1 << 1) | (1 << 5) | (1 << 16) | (1 << 528))

    def test_schedule_errors(self):
        with self.assertRaises(ValueError):
            pulses.short_schedule(2, 2, limit=7)
        with self.assertRaises(ValueError):
            pulses.seed((1, 0), 1, (1,), (1,))


if __name__ == "__main__":
    unittest.main()
