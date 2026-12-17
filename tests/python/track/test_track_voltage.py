import unittest

from research.general.rule30.rule30 import words
from research.track.voltage.track_voltage import rings, voltage


class TrackVoltageTests(unittest.TestCase):
    def test_zero_tail(self):
        for p in words(3):
            if not p:
                continue
            for n in range(1, 9):
                self.assertEqual(rings(p, "0"*n, 40*n),
                                 ([40*n-30, 40*n-10], 40*n))

    def test_warning_soundness(self):
        count = 0
        for p in words(2):
            if not p:
                continue
            for w in words(5):
                hits, _ = rings(p, w, 180)
                if hits:
                    _, end = rings(p, w, hits[-1]+30)
                    for j in hits:
                        self.assertIn(end-j, (10, 30))
                        count += 1
        self.assertGreater(count, 50)

    def test_recurrent_control(self):
        self.assertEqual(rings("00100", "00100", 5000), ([], None))

    def test_physical_one_cell(self):
        for h in ("0", "1", "10", "01"):
            self.assertEqual(voltage(h)[1], 158)
        with self.assertRaises(ValueError):
            voltage("1A")
