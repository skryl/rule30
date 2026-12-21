import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch as epoch


class PrimeEpochTest(unittest.TestCase):
    def test_open_history_and_distinct_endings(self):
        epoch.verify()

    def test_two_bit_register(self):
        weights = (1, 2, 4, 8)
        table = ((1, 2, 3, 0), (2, 1, 0, 3))
        gates = ((1, 2, 3, 0), (1, 0, 3, 2))
        for seed in range(4):
            for value in range(16):
                _, out = epoch.replay(weights, value, seed, "10100011010")
                k, b = divmod(value, 2)
                z = (seed+k) % 4
                self.assertEqual(out, epoch.Event(3371+24*k, z, gates[b][z], table[b][z]))

    def test_weighted_and_empty(self):
        for weights, value, expected in [((), 0, 0), ((1, 0, 37), 5, 38),
                                         ((7, 11, 1, 0), 13, 8)]:
            _, out = epoch.replay(weights, value)
            self.assertEqual(out.stored, expected//2 % 4)
            self.assertEqual(out.result, (expected//2+1) % 4)

    def test_register_range(self):
        with self.assertRaises(ValueError):
            epoch.payload(4)
        with self.assertRaises(ValueError):
            epoch.payload(0, "10002")
