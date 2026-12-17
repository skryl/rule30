import unittest

from research.moving_reel.nine.moving_reel_nine import GAP, PULSE, encode, replay, source, timing
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import words


class NineTest(unittest.TestCase):
    def test_exhaustion(self):
        for digit, index in [("", 50), ("0", 49), ("1", 50)]:
            h = replay("0", digit, full=digit == "1", edits=True)
            self.assertEqual(h.first, 88*index+22)
            self.assertEqual(h.empty, 40*33+64*index)
            self.assertEqual(h.active, digit)

    def test_live(self):
        for digit in ("", "0", "1"):
            h = replay("1", digit)
            self.assertIsNone(h.first)
            self.assertIsNone(h.empty)

    def test_unordered(self):
        # At this smaller extent only the sender timing theorem applies.
        for e in ("1010", "0011", "1100", "0110", "1110"):
            row = encode(timing("0", e, 4), -3100)
            times = [(88*k+16, -17, 1) for k in range(8)]
            series = sample(row, times)[1]
            observed = ""
            for _ in e:
                observed += series[len(observed)+observed.count("1")]
            self.assertEqual(observed, e)
            at = 88*(29-len(e)+e.count("1"))+22
            values = sample(row, [(t, -2, 4) for t in range(2800)])[1]
            self.assertEqual([t for t, s in enumerate(values) if s == "0011"], [at])
        self.assertEqual(len(source("0", "0101", 455)), 1825)

    def test_reuse(self):
        for w in words(4):
            slots = [GAP]*8
            for x in reversed(w):
                slots = ([PULSE, GAP, GAP] if x == "1" else [GAP]*8)+slots
            row = encode(slots, -750)
            samples = sample(row, [(t, -2, 4) for t in range(580)], "python")[1]
            self.assertEqual([t for t, s in enumerate(samples) if s == "0011"],
                             [88*i+22 for i, x in enumerate(w) if x == "1"])
