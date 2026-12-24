import unittest

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_retest import append, base, exact
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_retest_recover import Restart, pair, read


class CounterRecoveryTest(unittest.TestCase):
    def test_both_flags(self):
        for b in (0, 1):
            with self.subTest(b=b):
                _, states = read(pair(b), 1, 4)
                expected = tuple(Restart(76*k-69, 69+(12-b)*k, 1-b) for k in range(1, 5))
                self.assertEqual(states, expected)

    def test_two_decrements(self):
        row = append(base(0, 1, 1, 0, 30), 2)
        self.assertEqual(read(row, 2, 3)[1], (Restart(71, 103, 0), Restart(147, 114, 0)))

    def test_python_reference(self):
        row, _ = exact(0, 0, 0, 0)
        expected = (Restart(19, 69, 1),)
        self.assertEqual(read(row, 0, 1, backend="python")[1], expected)
        self.assertEqual(read(row, 0, 1)[1], expected)

    def test_bounds(self):
        row = pair(0)
        with self.assertRaises(ValueError):
            read(row, -1, 2)
        with self.assertRaises(ValueError):
            read(row, 1, 0)


if __name__ == "__main__":
    unittest.main()
