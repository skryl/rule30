from unittest import TestCase

from research.compass.four_alarm import compass_four_alarm as wall
from research.compass.four_counter import compass_four_counter as counter
from research.compass.four.compass_four import TICKS, WIDTH
from research.general.orbits.orbits import sample


class TestFourAlarm(TestCase):
    def test_guard(self):
        windows = [(t, 0, 7) for t in range(128)]
        _, cells = sample(wall.BASE, windows)
        words = [int(x[::-1], 2) for x in cells]
        self.assertEqual(words, list(wall.CODES)*16)
        for raw in cells:
            b = list(map(int, raw))
            self.assertEqual(b[0], (b[1] ^ b[2]) and b[3] and not b[6])
            self.assertFalse(wall.alarm(raw))
            self.assertTrue(wall.alarm(str(1-b[0])+raw[1:]))

    def test_initial_word(self):
        for x in range(4):
            for y in range(4):
                raw = wall.install(x, y)
                self.assertEqual(raw.left, "0110010")
                self.assertEqual(raw.right, "0")
                self.assertEqual(raw.start, -TICKS*counter.rank(x, y))
                self.assertEqual(raw.start + len(raw.data), WIDTH)
                self.assertEqual(wall.alarm(raw.data[-WIDTH:7-WIDTH]), (x, y) != (1, 0))

    def test_counter_continues(self):
        for y in (0, 1, 2, 3, 4, 8, 12, 16, 20, 24, 32):
            first, records = wall.replay(y, 16, width=2)
            self.assertEqual(first[0] if first else None, wall.lag(y))
            self.assertEqual(records[-1][1:4], (1, y+4, (y+4) % 16))

    def test_rightmost(self):
        reader = counter.calibrate(6, wall.BASE)
        self.assertEqual(reader.taps, (-2, -6, -9, -11, -12, -15))
        for y in (4, 8, 12, 16, 24):
            tick = wall.lag(y)
            windows = [(t, 0, t+WIDTH) for t in range(tick+1)]
            _, zero = sample(wall.BASE, windows)
            _, high = sample(wall.install(1, y), windows)
            self.assertEqual(zero[:-1], high[:-1])
            self.assertNotEqual(zero[-1][0], high[-1][0])
            self.assertEqual(zero[-1][1:], high[-1][1:])

    def test_exterior(self):
        # Check a step against the full next encoding with 14 extra left sites.
        x, y = 3, 1
        before = wall.install(x, y)
        after = wall.install(*counter.advance(x, y))
        _, (cells,) = sample(before, [(TICKS, TICKS+after.start-14, len(after.data)+14)])
        self.assertEqual(cells, after.left[::-1]*2 + after.data)

    def test_rejections(self):
        with self.assertRaises(ValueError):
            wall.lag(-1)
        for raw in ("", "000000", "11111110", "110001X"):
            with self.assertRaises(ValueError):
                wall.alarm(raw)
