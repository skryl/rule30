import unittest

from research.double_relay_bobbin_track.quiet.double_relay_bobbin_track_quiet import age, read, verify, width
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode, track
from research.general.rule30.rule30 import words
from research.track.beacon.track_beacon import distance, walk


class QuietTest(unittest.TestCase):
    rules = track("00100").program.rules

    def test_input_size(self):
        for word in words(6):
            raw = encode(word)
            self.assertEqual(width(-1-2*age(0, raw)), len(raw))

    def test_pair_orbit(self):
        # A second implementation using ordinary stationary coordinates.
        live = {-1, 0}
        for t in range(80):
            moving = sum(1 << (t-x) for x in live if t-x < 128)
            self.assertEqual(moving, walk(3, t))
            live = {x for x in range(-t-2, t+2)
                    if (x-1 in live) != ((x in live) or (x+1 in live))}
        for i in range(7):
            self.assertEqual(distance(i),
                             min(j for j in range(128)
                                 if ((walk(3, 1 << i) ^ 3) >> j) & 1))

    def test_initial(self):
        for word in ("0", "1", "01"):
            initial = encode(word)
            normal = verify(initial, self.rules, 3)
            delayed = verify(initial, self.rules, 3, loss=lambda k: 17*k+2,
                             retry=lambda k: k+1)
            for a, b in zip(normal, delayed):
                self.assertLess(a.tick, b.tick)
                self.assertEqual(a.high, b.high)
                self.assertEqual(a.probes, b.probes)
            self.assertTrue(all("1" in r.probes for r in delayed))

    def test_terminal(self):
        # A fresh launch on the phase-six suffix, not an accelerated trace.
        result = verify("1"+"0"*9, self.rules, 4, start=6, loss=lambda k: k+1)
        self.assertEqual([r.tick for r in result], [5, 27, 107, 347])
        self.assertEqual([r.high for r in result], [True, False, False, False])
        self.assertEqual([r.snapshot for r in result], [16381, 32763, 65531, 131067])
        self.assertEqual(result[0].probes, "1100000000000")
        self.assertTrue(all(r.probes == "0"*13 for r in result[1:]))

    def test_empty(self):
        for r in verify("", self.rules, 4, loss=lambda k: 1 << k):
            self.assertFalse(r.high)
            self.assertEqual(r.probes, "0"*13)
        with self.assertRaises(ValueError):
            list(read("", self.rules, 1, loss=lambda k: -1))
