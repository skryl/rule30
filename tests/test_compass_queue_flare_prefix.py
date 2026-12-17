"""Independent cone checks for inverse preparation and the fixed 0011."""
from unittest import TestCase

from research.compass_queue.flare_prefix.compass_queue_flare_prefix import HEADER, LEFT, encode, replay, upper
from research.compass.tally.compass_tally import evolve
from research.general.rule30.rule30 import Row


class TestQueueFlarePrefix(TestCase):
    def test_header(self):
        self.assertEqual(HEADER, 55)
        self.assertEqual(next(t for t in range(1, 5) if evolve(HEADER, t) == HEADER), 4)
        self.assertEqual(upper("1"), 0xA1D8)
        self.assertEqual(upper("0"), 0xA175)
        self.assertEqual(upper(""), 0xA113)
        self.assertEqual(upper("001"), upper("0"))

    def test_exteriors(self):
        self.assertEqual(len(LEFT), 143)
        for t in range(8):
            for v in ("0", "1"):
                x = encode("0"*t+v)
                self.assertIsInstance(x, Row)
                self.assertEqual((x.start, x.left, x.right), (9, LEFT, "0"))
                self.assertEqual(len(x.data), 35+103*t)
                self.assertEqual(x.data.rfind("1")+x.start, 42+103*t)

    def test_empty_and_zero(self):
        for word in ("", "0", "00", "0000000"):
            y = replay(word)
            self.assertEqual(y.write_value, "0")
            self.assertEqual((y.first_mark_step, y.first_low_pair, y.first_alarm),
                             (None, None, None))

    def test_generated(self):
        for t in (0, 2, 4, 12):
            y = replay("0"*t+"1")
            self.assertEqual(y.first_mark_step, t+1)
            self.assertEqual((y.write_tick, y.write_site, y.write_value),
                             (t+196, 223+104*t, "0"))
            self.assertEqual((y.first_low_pair, y.first_alarm), (143+19*t, 1602+209*t))

    def test_direct_mark(self):
        y = replay("0001")
        self.assertEqual((y.first_mark_step, y.first_alarm), (3, 2229))

    def test_changed_write(self):
        for t in (0, 4):
            y = replay("0"*t+"1", diagnostic=True)
            self.assertEqual((y.first_low_pair, y.first_alarm), (300+19*t, 3329+209*t))

    def test_reject(self):
        for word in ("11", "0010", "012"):
            with self.assertRaises(ValueError):
                encode(word)
        for word in ("0", "", "01"):
            with self.assertRaises(ValueError):
                replay(word, diagnostic=True)
