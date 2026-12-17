import unittest
from itertools import product

from research.compass_bell.crest_selector_gate import compass_bell_crest_selector_gate as s
from research.general.orbits.orbits import EXE


class GateTest(unittest.TestCase):
    def test_stripe(self):
        for a, b in product((0, 1), repeat=2):
            for t in (0, 1, 7, 64, 181):
                self.assertEqual(s.stripe(t, a, b), s._python(t, a, b))

    @unittest.skipUnless(EXE.is_file() and s.PIN.is_file(), "needs fast orbit and stripe tools")
    def test_detector(self):
        for w in ("", "0", "1", "00", "01", "10", "11", "0011"):
            k = len(w)//2
            for a, b in product((0, 1), repeat=2):
                r = s.replay(w, k, a, b)
                h = w.count("1")
                self.assertEqual(r.alarm is not None, bool(h < k or (a, b)[h > k]))

    @unittest.skipUnless(s.PIN.is_file(), "needs fast stripe tool")
    def test_packet(self):
        for a, b in product((0, 1), repeat=2):
            x = s.encode("01", 1, a, b)
            y = s.encode("11", 1, a, b)
            i = 90 + 1140*2 - 8280
            self.assertEqual(x.data[:i-x.start], y.data[:i-y.start])
            self.assertEqual(x.data[i-x.start+8280:], y.data[i-y.start+8280:])
