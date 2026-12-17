import os
import unittest

from research.double_relay_bobbin_track.latch_duo_east.double_relay_bobbin_track_latch_duo_east import windows
from research.double_relay_bobbin_track.seven_wheel_jet.double_relay_bobbin_track_seven_wheel_jet import (
    CASES, D, LAST, PERIOD, Q, SLOT, plan, reach, replay, tip,
)
from research.track_chime.courier.track_chime_courier import period
from research.track_chime.sprint.track_chime_sprint import FAR, FINAL, NEAR


class JetTests(unittest.TestCase):
    def test_terminal(self):
        self.assertEqual((LAST.width, LAST.ticks), (908112, 2096334))
        self.assertEqual((LAST.label(0), LAST.label(1)), (2, 15))
        self.assertEqual(2*period(391), Q)
        self.assertEqual(LAST.ticks+FINAL[0].ticks-Q+655, 2110721)
        for t in (175, 181):
            h = tip(t, True)
            self.assertEqual((h.label(0), h.label(1)), (2, 15))
            self.assertEqual(t+h.ticks+655, SLOT+PERIOD)

    def test_extremes(self):
        for t in (2**61+1, D**3*SLOT+1, 2**2048+1):
            for x in (t//2+1, t*3//4, t-D, t-1, t):
                for paced in (True, False):
                    p = plan(t, x, paced=paced)
                    self.assertGreaterEqual(min(p.pairs, p.regular, p.short), 0)
                    self.assertEqual(p.distance, x-246)
                    self.assertEqual(p.elapsed, 2*period(391)*p.pairs+FAR.ticks*p.regular+
                                     NEAR.ticks*p.short+FINAL[0].ticks+LAST.ticks+655)
                    self.assertEqual(p.turn(t)*SLOT+PERIOD, t+p.elapsed)
                    if paced:
                        self.assertEqual(p.turn(t)*SLOT, reach(t))
                    else:
                        self.assertEqual(p.pairs, 0)
                        self.assertTrue(436*p.elapsed <= 1000*p.distance <= 437*p.elapsed)

    def test_calendar(self):
        prev = -1
        for c in windows("001", "0"*11, 635):
            a, b = [plan(c.tick, x) for x in c.bounds(0)]
            self.assertEqual(a.turn(c.tick), b.turn(c.tick))
            self.assertEqual(SLOT*a.turn(c.tick) % 7, c.tick % 7)
            self.assertGreater(a.turn(c.tick), prev)
            prev = b.turn(c.tick)

    def test_reject(self):
        for args in ((3, 2), (2**61+2, 2**60+1), (2**61+1, 2**60),
                     (2**61+1, 2**61+2)):
            with self.assertRaises(ValueError):
                plan(*args)
        with self.assertRaises(ValueError):
            replay("010", 3)

    def test_physical(self):
        for case, t, bit in zip(CASES, (25619, 25625), "01"):
            for lane in range(3):
                for flip in (False, True):
                    _, x, src, u, out = replay(*case, lane=lane, flip=flip)
                    self.assertEqual((x, src, u), (2054, "0110"+bit, t))
                    self.assertEqual(out, str(int(bit)^int(flip))+"1")

    @unittest.skipUnless(os.environ.get("JET_ABSOLUTE"), "million-tick light cones")
    def test_absolute(self):
        for case, site, b in zip(CASES, (455543, 455406), (0, 1)):
            for flip in (False, True):
                _, x, _, u, out = replay(*case, flip=flip, absolute=True)
                self.assertEqual((x, u, out), (site, 1062153, str(b^flip)+"1"))


if __name__ == "__main__":
    unittest.main()
