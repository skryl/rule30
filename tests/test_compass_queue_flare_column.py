import unittest

from compass_queue_flare_column import replay, watch
from rule30 import words


class Column(unittest.TestCase):
    def test_reader(self):
        self.assertIsNone(watch(""))
        self.assertIsNone(watch("0"))
        self.assertIsNone(watch("01111011111"*99))
        self.assertEqual(watch("00"), 1)
        self.assertEqual(watch(iter("010011")), 3)
        with self.assertRaises(ValueError):
            watch("2")

    def test_panel(self):
        for word in words(5):
            a = replay(word)
            self.assertEqual(a.pair, None if a.command is None else 39+286*(a.command//3))
        self.assertIsNone(replay("0011").pair)
        self.assertEqual(replay("0101").pair, 39)
        self.assertEqual(replay("10", backend="python").pair, 325)

    def test_generated(self):
        self.assertEqual(replay("01110", "cut").pair, 4615)
        self.assertIsNone(replay("01111", "cut").pair)
        self.assertEqual(replay("0001", "grove").pair, 26923)
        self.assertIsNone(replay("0", "grove").pair)

    def test_bad_input(self):
        for w, mode in [("1", "cut"), ("", "grove"), ("011", "grove"), ("2", "panel")]:
            with self.assertRaises(ValueError):
                replay(w, mode)
