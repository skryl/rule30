"""Every triangular one-tick action occurs on the same three pins."""
import unittest

from research.bobbin.relay.bobbin_relay_rail_twenty_three_strike_three import (
    INPUTS, instruction, operate, scan,
)


class TestThree(unittest.TestCase):
    def test_encoding(self):
        for code in range(128):
            result = [operate(code, s) for s in INPUTS]
            self.assertEqual(set(result), set(INPUTS))
            self.assertEqual(instruction(INPUTS, result), code)
        self.assertEqual(operate(64, "110"), "111")
        self.assertEqual(operate(64, "111"), "110")
        for s in INPUTS[:-2]:
            self.assertEqual(operate(64, s), s)

    def test_complete(self):
        _, operations, projections = scan()
        self.assertEqual(set(operations), set(range(128)))
        self.assertEqual(set(projections), set(range(128)))
        self.assertEqual(max(operations.values()), 7992)
        self.assertEqual(max(projections.values()), 1862)
        self.assertEqual(operations[64], 1579)
        self.assertEqual(projections[64], 964)

    def test_fails_on_bad_data(self):
        with self.assertRaises(AssertionError):
            instruction(INPUTS, INPUTS[:-1]+("000",))
        with self.assertRaises(AssertionError):
            instruction(INPUTS[:-1], INPUTS[:-1])
        with self.assertRaises(ValueError):
            operate(128, "010")


if __name__ == "__main__":
    unittest.main()
