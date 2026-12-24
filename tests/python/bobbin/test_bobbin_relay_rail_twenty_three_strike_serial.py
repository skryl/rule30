"""First-contact margins, motion and the early serial samples."""
import unittest

from research.bobbin.relay.bobbin_relay_rail_twenty_three_strike_pins import words
from research.bobbin.relay.bobbin_relay_rail_twenty_three_strike_serial import (
    path, scan, travel,
)


class TestSerial(unittest.TestCase):
    def test_speed(self):
        loss = travel()
        self.assertEqual((len(loss), min(loss), max(loss)), (46, 348, 366))
        for j in range(460):
            self.assertLessEqual(abs(path(17, j+1)-path(17, j)), 1)
            self.assertEqual(path(17, j+230), path(17, j)-142)

    def test_scan(self):
        data = "10010001101"
        _, observed = scan(data, 350, 24)
        self.assertEqual(observed[:4], ["101", "101", "010", "101"])
        self.assertEqual(observed[19:], ["010"]*5)
        history = list(words(0, data, 350+230*10+2))
        for i in range(11):
            self.assertEqual(observed[i], "".join(history[350+230*i+j][i] for j in range(3)))

    def test_all_inputs(self):
        for i in range(8):
            data = f"{i:03b}"
            _, observed = scan(data, 0, 3)
            self.assertEqual(observed, ["010" if b == "0" else "101" for b in data])

    def test_short_scalar(self):
        self.assertEqual(scan("1", 0, 1, "python")[1], ["101"])
        with self.assertRaises(ValueError):
            scan("1", 2, 0)
        with self.assertRaises(ValueError):
            path(0, -1)


if __name__ == "__main__":
    unittest.main()
