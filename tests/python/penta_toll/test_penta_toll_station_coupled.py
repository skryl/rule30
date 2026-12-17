from unittest import TestCase

from research.penta.counter.penta_counter import TRANSFER
from research.penta.pitch.penta_pitch import Pitch
from research.penta_toll.overview.penta_toll import ANCHOR, PERIOD
from research.penta_toll.station_coupled.penta_toll_station_coupled import bulb, preload, replay, spread
from research.penta.triad.penta_triad import pass_once


class CoupledStationTests(TestCase):
    def test_skipped(self):
        for i in range(4):
            for mode in ("entry", "quiet", "report"):
                self.assertFalse(bulb(mode, i))
        for q in (0, 1):
            for mode in ("low", "high"):
                self.assertFalse(bulb(mode, 2*q))

    def test_shared(self):
        m = Pitch(TRANSFER)
        for x in range(4):
            n, pre = preload(m, 0, x, 0)
            self.assertEqual(len(pre)*m.R, n)
            self.assertTrue(all(n <= j < 2*n for j in pre))
            count = 5*x+7
            shifts = replay(m, 0, x, 0, count)
            carry = False
            for i, (w, q, hits, future) in enumerate(m.train(0, x, 0, count)):
                s = next(shifts)
                self.assertEqual((s.tokens, s.carry), (w, q))
                carry, children, marked = pass_once(m.p, carry, w)
                self.assertEqual(carry, q)
                self.assertEqual(tuple(m.R+k for k in s.pulses),
                                 tuple(spread(m, n, j) for j in future))
                self.assertEqual(tuple(m.label[k % m.R] for k in s.pulses), children)
                self.assertEqual(s.alarms, tuple(PERIOD*m.D*s.arrivals[j]+ANCHOR for j in marked))
                self.assertEqual(s.alarms, tuple(PERIOD*m.D*spread(m, n, k//m.D)+ANCHOR
                                                 for k in hits))
                self.assertEqual(bool(s.alarms), i >= 5*x+4)

    def test_order(self):
        m = Pitch(TRANSFER)
        n, _ = preload(m, 0, 0, 0)
        for j in (0, 1, n-1, n, n+1, n+m.D-1, n*10**40):
            a = spread(m, n, j)
            self.assertEqual(a % m.R, j % m.R)
            self.assertLess(a, spread(m, n, j+1))
            for h in (0, 1, m.D-1):
                self.assertEqual(spread(m, n, n+m.D*j+h), m.R+m.D*a+h)
