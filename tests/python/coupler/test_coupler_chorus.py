import unittest

from research.coupler.chorus.coupler_chorus import cone, returns, wake
from research.coupler.current.coupler_current import hops


class ChorusTests(unittest.TestCase):
    def test_reception(self):
        for d in (200, 233, 899):
            for extra in (0, 1, 16, 45):
                x = cone(d, extra, "0100110", "1101")
                self.assertEqual(x.position, -13*hops(d))
                self.assertEqual(x.arrival, 26*hops(d)+39*extra)
                self.assertTrue(x.heard)

    def test_arming(self):
        for data in ("", "010", "1010110"):
            for d in (200, 321, 627):
                for t in (550, 800):
                    self.assertEqual(wake(data, d, t),
                                     (t, t-len(data)-2-13*hops(d)))

    def test_calendar(self):
        for stride in (1, 3, 8):
            for base in (0, 7, 21):
                periods = returns(stride, base, 57, lambda q: q.bit_length()+3, 5)
                self.assertGreaterEqual(periods[0][0], 57)
                for n, k in periods:
                    self.assertEqual((n+base) % (1 << k), 0)
                for (n, k), (m, _) in zip(periods, periods[1:]):
                    self.assertEqual(m-n, 13 << k)
