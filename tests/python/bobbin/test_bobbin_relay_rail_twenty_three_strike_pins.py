"""Prefix preservation and both directions of the operand inverse."""
import unittest

from research.bobbin.relay.bobbin_relay_rail_twenty_three_strike_pins import (
    replay, restore, words,
)


class TestPins(unittest.TestCase):
    def test_permutation(self):
        original = {f"{n:04b}" for n in range(16)}
        for k, t in [(0, 0), (0, 1601), (1, 1677)]:
            outputs = {}
            for data in original:
                value = list(words(k, data, t))[-1]
                self.assertEqual(restore(k, value, t), data)
                outputs[data] = value
            self.assertEqual(set(outputs.values()), original)
            for a, x in outputs.items():
                for b, y in outputs.items():
                    for n in range(5):
                        self.assertEqual(a[:n] == b[:n], x[:n] == y[:n])

    def test_native(self):
        _, history = replay(0, "11010100", 3400)
        self.assertEqual(history[-1], "10000111")
        _, delayed = replay(2, "010", 1641)
        self.assertEqual(delayed[0], "010")

    def test_reference(self):
        self.assertEqual(replay(0, "01", 8, "python")[1], list(words(0, "01", 8)))
        with self.assertRaises(ValueError):
            restore(0, "0x", 9)
        with self.assertRaises(ValueError):
            list(words(1, "", 1))


if __name__ == "__main__":
    unittest.main()
