import unittest

from research.compass_queue.overview.compass_queue import body, header
from research.general.rule30.rule30 import words
from research.track.clock.track_clock import detect
from research.track.clock_repeat.track_clock_repeat import latch
from research.track.origin.track_origin import initial, prefixes, dates
from research.track.signal.track_signal import encode


class Origin(unittest.TestCase):
    def test_finite_rows(self):
        # Includes pairs of unequal length where translations align both
        # endpoints after waiting a different number of ticks.
        p = latch("010")
        seen = set()
        for w in words(3):
            raw = encode(w)
            x = initial(p, raw)
            self.assertEqual(x.data, "10"+raw+header(p)+"1")
            ticks = list(range(32))
            _, rows = prefixes(p, raw, ticks)
            for t, row in enumerate(rows):
                self.assertTrue(row.startswith("11" if t else "10"))
                self.assertTrue(row.endswith("1"))
                self.assertEqual(len(row), len(x.data)+2*t)
                self.assertNotIn(row, seen)
                seen.add(row)

    def test_runner(self):
        p, raw = latch("010"), encode("011101")
        test = [0, 1, 4, 12, 55, 101]
        self.assertEqual(prefixes(p, raw, test)[1], prefixes(p, raw, test, "python")[1])

    def test_literal_clock(self):
        # Reconstruct dates from the whole current tape, independently
        # of the incremental Walker calculation.
        for payload in ("0", "010", "1111111"):
            p = latch(payload)
            for w in ("00000", "00100", "11001", "01"):
                q = encode(w)
                factor = 1 << (len(initial(p, q).data)+2)
                for k, t in enumerate(dates(payload, w, 360)):
                    self.assertEqual(t, 1+(factor*(body(q)+4) << (3*k)))
                    self.assertEqual(t % 524288, 1)
                    q = q[1:]+(p.rules[k%8] if q[0] == "1" else "")

    def test_late(self):
        for w, answer in [("00000", [59]), ("00100", [])]:
            ticks = list(dates("010", w, 261))[201:]
            self.assertEqual(list(detect(ticks)), answer)
            self.assertEqual(list(detect(t+524287 for t in ticks)), answer)
        with self.assertRaises(ValueError):
            list(dates("10", "", 1))
