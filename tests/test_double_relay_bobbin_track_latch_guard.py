import random
import unittest

from research.double_relay_bobbin_track.latch_strobe.double_relay_bobbin_track_latch_guard import Guard, compare, reports
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch_layout import clock
from research.double_relay_bobbin_track.latch_cache.double_relay_bobbin_track_latch_sparse import reports as baseline


class GuardTests(unittest.TestCase):
    def test_rejected_refresh(self):
        dates = [p.read for p in clock("010", "0", 99)][1:]
        self.assertEqual(list(baseline(dates, strobe=True)), [38, 57, 76, 95])
        self.assertEqual(list(reports(dates)), [20, 40, 60, 80])
        self.assertEqual(compare(dates[19]-dates[0]), (False, False))
        self.assertEqual(compare(dates[20]-dates[0]), (True, True))

    def test_each_terminal_phase(self):
        p = tuple(clock("010", "0", 210))
        for i in range(40):
            for j in range(i+1, i+90):
                enough = j-i >= 20 or j-i == 19 and p[j].head == "0"
                duration = (p[j].read-p[i].read) << ((5*i+j) % 123)
                self.assertEqual(compare(duration), (enough, enough))

    def test_arbitrary_dropped_dates(self):
        rng = random.Random(8731)
        for word in ("00000", "00100"):
            dates = [p.read for p in clock("010", word, 2450)]
            for period in (1, 2, 3, 5, 9, 19, 20, 21, 31, 57):
                keep = [j for j in range(len(dates)) if rng.randrange(period) == 0]
                scaled = [(dates[i] << 347)+21919 for i in keep]
                fired = list(reports(scaled))
                self.assertEqual(fired, list(reports(dates[i] for i in keep)))
                if word == "00100":
                    self.assertEqual(fired, [])
                    continue
                self.assertTrue(fired)
                first = next(j for j, t in enumerate(keep) if t >= 220)
                for i in range(first, len(keep)-20):
                    self.assertTrue(any(i < k <= i+20 for k in fired))

    def test_sparse_example(self):
        keep = (0, 1, 9, 16, 58, 201, 205, 220, 221, 222, 256, 513, 2049)
        for word, expected in (("00000", [8, 10, 11, 12]), ("00100", [])):
            pulses = clock("010", word, keep[-1])
            self.assertEqual(list(reports(p.read for i, p in enumerate(pulses) if i in keep)),
                             expected)

    def test_intervals(self):
        with self.assertRaises(ValueError):
            compare(0)
        r = Guard()
        with self.assertRaises(ValueError):
            r.pulse(-1)
        self.assertFalse(r.pulse(78))
        with self.assertRaises(ValueError):
            r.pulse(78)


if __name__ == "__main__":
    unittest.main()
