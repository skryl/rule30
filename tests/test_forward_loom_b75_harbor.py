import os
import unittest

from research.forward_loom.b75_harbor.forward_loom_b75_harbor import (
    BURSTS, ELAPSED, START, TURN, certificates, detect, gate,
    geometry, lens, link, period, replay, trace, west,
)
from research.tag_relay_apex.beacon_long.tag_relay_apex_beacon_long import LENGTH, PROBES, pattern
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import FULL_COST


class HarborTests(unittest.TestCase):
    def test_paths(self):
        self.assertEqual([(a, b) for a, b, _, _ in certificates()],
                         [(a, b) for a in range(3) for b in range(2)])
        for a in range(3):
            d, width, ticks = geometry(a)
            self.assertEqual(START+ticks-width, 200+11*d)
            self.assertEqual(ticks+len(lens(a)[2]), ELAPSED)
            self.assertEqual(width+lens(a)[1], START+ELAPSED)
            self.assertEqual(len(link(a)[2]), ticks)
        self.assertEqual(ELAPSED+FULL_COST+4*123332, TURN)
        self.assertEqual((period(391)+TURN)%35, gate.SLOT%35)

    def test_common_sender(self):
        strips = [west(a, 1, 0, 26, False, False, "101", "auto") for a in range(3)]
        self.assertEqual(len(set(strips)), 3)
        self.assertEqual(len({s[-(period(0)+1):] for s in strips}), 1)

    def test_payload(self):
        for a, i in enumerate(gate.LABELS[:3]):
            for b in (0, 1):
                _, returned, j = replay(a, b, east="110101", right="10")
                self.assertEqual(returned, 65015)
                self.assertEqual(j, gate.OPEN[i][b])

    def test_extra_hop(self):
        for b in (0, 1):
            self.assertEqual(replay(2, b, hops=2)[1], 2*period(0)+ELAPSED)

    def test_alarm(self):
        word = pattern()
        self.assertEqual(len(word), LENGTH)
        self.assertEqual(len(set(BURSTS).union(PROBES))+7, 553)
        self.assertTrue(all(word[i] == "1" for i in BURSTS))
        self.assertEqual(detect(word), (0,))
        self.assertEqual(detect(word, dense=True), (0,))
        k = BURSTS[10]
        self.assertFalse(detect(word[:k]+"0"+word[k+1:]))
        self.assertLessEqual(period(0)+period(0)+8+ELAPSED, 395*372)
        offsets = [1111*i for i in range(58)]
        self.assertEqual(max(b-a for a, b in zip(offsets, offsets[1:]+[period(0)])), 1111)

    @unittest.skipUnless(os.environ.get("B75_HARBOR_FULL"), "full light cones")
    def test_full(self):
        for a in range(3):
            for b in (0, 1):
                replay(a, b, full=True)
        self.assertFalse(trace(2, 0)[2])
        self.assertEqual(trace(2, 1)[2], (1115700,))


if __name__ == "__main__":
    unittest.main()
