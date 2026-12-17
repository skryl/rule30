from itertools import accumulate, cycle, islice
import unittest

from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch_layout import clock
from research.double_relay_bobbin_track.latch_loss.double_relay_bobbin_track_latch_loss import listen
from research.double_relay_bobbin_track.latch_order.double_relay_bobbin_track_latch_order import gaps
from research.track.origin.track_origin import dates


class LossTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = {}
        for word in ("00000", "00100"):
            trace = tuple(clock("010", word, 440))
            cls.data[word] = [tuple(p.launch for p in trace), tuple(p.read for p in trace),
                              tuple(dates("010", word, 440))]

    def test_uniform(self):
        for source in self.data["00100"]:
            for stride in (1, 2, 3):
                for start in range(stride):
                    self.assertFalse(tuple(listen(source[start::stride])))
        self.assertEqual([3*i for i in listen(self.data["00000"][2][::3])],
                         [216, 240, 255, 279, 318, 336, 360, 375, 399, 438])

    def test_extremes(self):
        for word, streams in self.data.items():
            for x in streams:
                for i in range(435):
                    for k in range(i+2, i+7):
                        for j in range(i+1, k):
                            a, b = x[j]-x[i], x[k]-x[j]
                            if word == "00100":
                                self.assertTrue(2*a <= b << 20 or a >= b << 39)
                            elif any(i <= h < j for h in range(234, 435, 40)):
                                self.assertTrue(b << 21 < a and a < b << 37)

    def test_drift_and_variable_dropout(self):
        for word, streams in self.data.items():
            for x in streams:
                for start in range(200, 240):
                    for pattern in ((3,), (5, 1), (1, 4, 2, 2, 3)):
                        ids = islice(accumulate(cycle(pattern), initial=start), 42)
                        spans = gaps(x[i] for i in ids)
                        measured = accumulate((a << i for i, a in enumerate(spans)),
                                              initial=10**80)
                        self.assertEqual(bool(tuple(listen(measured))), word == "00000")

    def test_edges(self):
        for n in (1 << 20, 1 << 38):
            self.assertFalse(tuple(listen([0, n, n+1])))
        self.assertEqual(tuple(listen([1, 2**20+2, 2**20+3])), (2,))
        with self.assertRaises(ValueError):
            tuple(listen([7, 11, 11]))
