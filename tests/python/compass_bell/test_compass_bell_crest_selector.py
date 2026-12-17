"""The previous count determines both the control and the sensitive input."""
from itertools import product
import unittest

from research.compass_bell.crest_selector import compass_bell_crest_selector as s
from research.general.orbits.orbits import EXE


class SelectorTest(unittest.TestCase):
    def test_receivers(self):
        for r, q in s.RECEIVER:
            self.assertEqual(s._clock(r, 30, 17), q)
            self.assertEqual(s._clock(q, 30, 17), r)

    def test_line(self):
        for n in range(1, 12):
            base = s.line("0"*n)
            for i in range(n):
                q = s.line("0"*i+"1"+"0"*(n-i-1))
                a = 510*(n-i-1)
                self.assertEqual(base[:a], q[:a])
                self.assertEqual(base[a+510:], q[a+510:])
                self.assertNotEqual(base, q)

    @unittest.skipUnless(EXE.is_file(), "needs exact orbit tools")
    def test_orbit(self):
        for w in ("", "0", "1", "11", "001", "1010", "01011", "1"*13):
            for a, b in product((0, 1), repeat=2):
                g = s.replay(w, a, b)
                self.assertEqual(g.cells, 264+510*len(w))
                self.assertEqual(g.answer, (a, b)[w.count("1") % 2])
                self.assertEqual(g.flips[1+g.control], 1-g.answer)
                self.assertEqual(g.flips[2-g.control], g.answer)
