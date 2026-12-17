from itertools import accumulate
import random
import unittest

from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch_layout import clock
from research.double_relay_bobbin_track.latch_order.double_relay_bobbin_track_latch_order import comparisons, gaps, listen, reports


class OrderTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.yes = tuple(clock("010", "00000", 440))
        cls.no = tuple(clock("010", "00100", 440))

    def test_exact(self):
        for attr in ("launch", "read"):
            self.assertEqual(tuple(listen(getattr(x, attr) for x in self.yes)),
                             tuple(range(222, 441, 40)))
            self.assertFalse(tuple(listen(getattr(x, attr) for x in self.no)))

    def test_endpoints(self):
        for trace in (self.yes, self.no):
            for attr in ("launch", "read"):
                lengths = tuple(gaps(getattr(p, attr) for p in trace))
                for i, (a, b) in enumerate(zip(lengths, lengths[1:])):
                    if trace[i].head == "0":
                        self.assertGreater(b, 2*a)
                    if trace is self.yes and i >= 200 and trace[i].head == "1":
                        self.assertGreater(a, 2*b)

    def test_independent_errors_and_restart(self):
        rng = random.Random(251)
        for trace in (self.yes, self.no):
            for attr in ("launch", "read"):
                durations = list(gaps(getattr(p, attr) for p in trace))
                for start in range(200, 240):
                    measured = [d*rng.randrange(71, 143) for d in durations[start:]]
                    stamps = accumulate(measured, initial=123456789)
                    expected = tuple(i+22-start for i in range(200, 419, 40)
                                     if i >= start and trace is self.yes)
                    self.assertEqual(tuple(listen(stamps)), expected)

    def test_boolean_only(self):
        bits = [i in (0, 10, 20) for i in range(30)]
        self.assertEqual(tuple(reports(bits)), (22,))
        bits[10] = False
        self.assertEqual(tuple(reports(bits)), ())

    def test_invalid(self):
        with self.assertRaises(ValueError):
            list(listen([1, 2, 2]))
        with self.assertRaises(ValueError):
            list(comparisons([1, -1]))
