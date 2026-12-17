import unittest
from itertools import product

from research.compass_bell.overview.compass_bell import Target
from research.compass_bell_seven_sound.tide.compass_bell_aperture_seven_sound_tide import (
    CREST, CUT, anomaly, beat, mismatch, serial, source, trace,
)
from research.compass_queue.overview.compass_queue import body
from research.general.rule30.rule30 import Program


class TideTests(unittest.TestCase):
    def test_phase(self):
        self.assertEqual(len(CREST), 60)
        self.assertEqual(len(CUT), 51)
        for packet in [CREST, serial("0"), serial("1"), "0"*57+"101", "0"+CUT]:
            self.assertEqual(body(packet) % 13, 0)

    def test_overlap(self):
        for s in range(1, 53):
            k = mismatch(s)
            self.assertTrue(14 <= s+k <= 65)
            self.assertNotEqual(beat(s+k), anomaly(k))

    def test_raw_input(self):
        p = Target(Program(("11", "0")), 1)
        a, x = source(p, "1100")
        b, y = source(p, "1001")
        self.assertEqual(x, y)
        self.assertEqual(a.rules[:-1], b.rules[:-1])
        self.assertEqual(a.rules[-1], serial("1100"))
        self.assertEqual(b.rules[-1], serial("1001"))
        self.assertEqual(len(a.rules[-1]), len(b.rules[-1]))

    def test_first_receipt(self):
        for rules in [("1",), ("11", "1"), ("01", "", "10")]:
            p = Target(Program(rules), len(rules)-1)
            for bits in product("01", repeat=4):
                w = "".join(bits)
                mark = next(((k, len(v)-1) for k, (phase, v) in enumerate(p.program.states(w, 24))
                             if phase == p.mark and v.startswith("1")), None)
                if mark:
                    k, n = mark
                    first = p.size+k+1+n
                    r = next(t for t in trace(p, w, first+2) if t.active)
                    self.assertEqual(r.index, first)

    def test_ordinary(self):
        p = Target(Program(("10", "0")), 1)
        a = list(trace(p, "10", 30))
        self.assertEqual(len(a), 30)
        self.assertFalse(any(r.active for r in a))
