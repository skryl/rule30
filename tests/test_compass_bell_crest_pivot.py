import unittest
from itertools import product

from research.compass_bell.crest_pivot import compass_bell_crest_pivot as p
from research.general.orbits.orbits import EXE


class PivotTest(unittest.TestCase):
    def test_stripe(self):
        for a, b in product((0, 1), repeat=2):
            for t in (0, 7, 31, 71, 189):
                self.assertEqual(p.stripe(t, a, b), p._python(t, a, b))

    @unittest.skipUnless(EXE.is_file() and p.PIN.is_file(), "needs fast orbit and stripe tools")
    def test_detector(self):
        for w in ("", "0", "01", "11"):
            for a, b in product((0, 1), repeat=2):
                r = p.replay(w, a, b, all_flips=True)
                s = int(w.count("0") != w.count("1"))
                self.assertEqual(r.first is not None, bool((a, b)[s]))
                self.assertEqual(r.single[s] is None, r.first is not None)
                self.assertEqual(r.single[1-s] is None, r.first is None)
                self.assertEqual(r.single[2] is not None, bool((a, b)[1-s]))
