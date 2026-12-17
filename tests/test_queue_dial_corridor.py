import unittest

from research.queue_dial.corridor.queue_dial_corridor import bank, place, replay, slot


class DialCorridorTest(unittest.TestCase):
    def test_placement(self):
        for d in range(11000, 14200):
            t, r = slot(d, 0)
            self.assertEqual(t % 2, 0)
            for i in (0, 1, 2):
                self.assertEqual(slot(d, i), (t-1066*i, r+26*i))
        with self.assertRaises(ValueError):
            place(4999, 0)

    def test_pulse(self):
        _, n, marks = replay(11000, 2)
        self.assertEqual(len(marks), 3)
        self.assertEqual(129*n+1, 27091)

    def test_bank(self):
        bank(3)
        self.assertEqual(bank(1, "python"), "python")
