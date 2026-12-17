from unittest import TestCase

from research.compass.four_alarm.compass_four_alarm import lag
from research.transit.single.transit_single import Events, events, replay


class SingleColumn(TestCase):
    def test_zero_and_rotations(self):
        _, bits, reports = replay(1, 0, 1023)
        self.assertEqual(bits, "11110111"*128)
        self.assertEqual(reports, Events(None, None, None))
        for shift in range(8):
            self.assertEqual(events(bits[shift:]), reports)

    def test_low_words(self):
        for x in range(4):
            for y in range(4):
                _, bits, reports = replay(x, y, 7)
                if (x, y) != (1, 0):
                    self.assertEqual(reports.window, 7)
                    self.assertGreater(bits.count("0"), 1)

    def test_group_detects(self):
        for y in (4, 8, 12, 16, 20, 24, 32, 64):
            _, bits, reports = replay(1, y, 64)
            crossing = lag(y) + 7
            self.assertEqual(reports.window, crossing)
            self.assertEqual(reports.change, crossing)
            self.assertIsNotNone(reports.drop)
            self.assertGreaterEqual(reports.drop, crossing)
            self.assertEqual(bits[reports.drop-8] + bits[reports.drop], "10")

    def test_direct_python(self):
        self.assertEqual(replay(2, 0, 127, "python")[1:], replay(2, 0, 127)[1:])

    def test_missing_low(self):
        # A missing zero already breaks the window. The literal drop comes later.
        self.assertEqual(events("111101111111111101"), Events(12, 12, 16))

    def test_rejections(self):
        for a, b, t in ((0, 0, -1), (4, 0, 10), (0, -1, 10)):
            with self.assertRaises(ValueError):
                replay(a, b, t)
        with self.assertRaises(ValueError):
            events("011x")
