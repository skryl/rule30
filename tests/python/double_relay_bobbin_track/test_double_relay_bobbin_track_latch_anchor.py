from itertools import accumulate, combinations
import random
import unittest

from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch_layout import clock
from research.double_relay_bobbin_track.latch_order.double_relay_bobbin_track_latch_order import gaps
from research.double_relay_bobbin_track.latch_anchor.double_relay_bobbin_track_latch_anchor import listen
from research.track.origin.track_origin import dates


class AnchorTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = {}
        for word in ("00000", "00100"):
            trace = tuple(clock("010", word, 440))
            cls.data[word] = (tuple(p.launch for p in trace), tuple(p.read for p in trace),
                              tuple(dates("010", word, 440)))

    def test_only_three_survivors(self):
        for x in self.data["00000"]:
            for j in range(234, 435, 40):
                for start in (0, 7, j-1, j):
                    for i, k in combinations(range(j+1, j+7), 2):
                        if k < j+4:
                            continue
                        for gain in (1, 2):
                            a, b = x[i]-x[start], x[k]-x[i]
                            shifted = accumulate((gain*a, (3-gain)*b), initial=10**90)
                            self.assertEqual(tuple(listen(shifted)), (2,))

    def test_arbitrary_omissions(self):
        rng = random.Random(220)
        for x in self.data["00100"]:
            for _ in range(300):
                ids = sorted(rng.sample(range(441), rng.randint(3, 100)))
                data = gaps(x[i] for i in ids)
                measured = accumulate((h*rng.randint(17, 34) for h in data), initial=37)
                self.assertFalse(tuple(listen(measured)))

    def test_intermittent_service(self):
        rng = random.Random(221)
        for x in self.data["00000"]:
            for m in range(210, 250):
                ids = [13, 46, m]
                for _ in range(40):
                    ids.append(ids[-1]+rng.randint(1, 3))
                data = gaps(x[i] for i in ids)
                measured = accumulate((h*rng.randint(9, 18) for h in data), initial=0)
                self.assertTrue(any(i > 2 for i in listen(measured)))

    def test_no_samples(self):
        for short in ((), (0,), (3, 5)):
            self.assertFalse(tuple(listen(short)))
        with self.assertRaises(ValueError):
            tuple(listen([5, 5, 8]))
