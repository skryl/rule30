from itertools import accumulate, pairwise
import random
import unittest

from research.double_relay_bobbin_track.latch_band.double_relay_bobbin_track_latch_band import listen
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch_layout import clock
from research.double_relay_bobbin_track.latch_order.double_relay_bobbin_track_latch_order import gaps
from research.track.origin.track_origin import dates as literal_dates


class BandTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.yes = tuple(clock("010", "00000", 440))
        cls.no = tuple(clock("010", "00100", 440))

    def test_exact(self):
        for attr in ("launch", "read"):
            self.assertEqual(tuple(listen(getattr(p, attr) for p in self.yes)),
                             tuple(range(236, 441, 40)))
            self.assertFalse(tuple(listen(getattr(p, attr) for p in self.no)))

    def test_extreme_ratios(self):
        for attr in ("launch", "read"):
            for trace in (self.yes, self.no):
                spans = gaps(getattr(p, attr) for p in trace)
                for i, (x, y) in enumerate(pairwise(spans)):
                    if trace is self.no:
                        self.assertTrue(x*64 <= y << 26 or x >= (64*y) << 45)
                    elif i >= 200 and i % 40 == 34:
                        self.assertTrue((64*y) << 26 < x and 64*x < y << 45)

    def test_rolling_restart(self):
        rng = random.Random(877)
        for attr in ("read", "launch"):
            for trace in (self.yes, self.no):
                lengths = list(gaps(getattr(p, attr) for p in trace))
                for i in range(200, 240):
                    data = accumulate((d*rng.randint(7, 448) for d in lengths[i:i+41]),
                                      initial=10**1000)
                    self.assertEqual(bool(tuple(listen(data))), trace is self.yes)

    def test_distinct_headers(self):
        for word in ("00000", "00100"):
            data = literal_dates("010", word, 440)
            self.assertEqual(tuple(listen(data)),
                             tuple(range(236, 441, 40)) if word == "00000" else ())

    def test_thresholds(self):
        for n in (1 << 26, 1 << 45):
            self.assertEqual(tuple(listen((0, n, n+1))), ())
        self.assertEqual(tuple(listen([1, 2**26+2, 2**26+3])), (2,))
        self.assertFalse(tuple(listen([1, 2])))
        with self.assertRaises(ValueError):
            tuple(listen([3, 2, 1]))
