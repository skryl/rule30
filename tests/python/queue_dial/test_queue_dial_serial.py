import unittest

from research.queue_dial.serial.queue_dial_serial import replay


class Serial(unittest.TestCase):
    def test_short(self):
        self.assertEqual(replay("", "", "")[1:], (721, "1111"))
        self.assertEqual(replay("", "", "1")[1:], (None, "10000"))
        with self.assertRaises(ValueError):
            replay("", "", "11")

    def test_two_changes(self):
        self.assertEqual(replay("1", "1", "11")[1:], (3042, "101111"))
        self.assertEqual(replay("0", "1", "11")[1:], (None, "010000"))
        self.assertEqual(replay("1", "0", "010100")[1:], (None, "0011000000"))

    def test_longer(self):
        self.assertEqual(replay("01", "10", "10111001000")[1:], (5363, "011010001111111"))
