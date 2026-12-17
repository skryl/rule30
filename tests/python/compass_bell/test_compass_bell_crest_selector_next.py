"""Raw 49-cell packets and both real lookup results."""
from itertools import product
import unittest

from research.compass_bell.crest_selector_next import compass_bell_crest_selector_next as s
from research.general.orbits.orbits import EXE


class NextTest(unittest.TestCase):
    def test_receivers(self):
        for args in product((0, 1), repeat=4):
            v, w = (s.word(*args, i) for i in range(2))
            self.assertEqual(s._clock(v, 49, 17), w)
            self.assertEqual(s._clock(w, 49, 17), v)

    def test_command(self):
        for n in range(34):
            for a, b in product((0, 1), repeat=2):
                data = [s.encode("0"*n, a, b, c, d).data for c, d in product((0, 1), repeat=2)]
                self.assertEqual(len({x[:2] for x in data}), 4)
                self.assertEqual(len({x[2:] for x in data}), 1)

    @unittest.skipUnless(EXE.is_file(), "needs exact orbit tools")
    def test_orbit(self):
        for w in ("", "0", "1", "101", "0001", "111100"):
            for a, b, c, d in product((0, 1), repeat=4):
                g = s.replay(w, a, b, c, d)
                self.assertEqual(g.cells, 283+510*len(w))
                self.assertEqual(g.first, (a, b)[w.count("1") % 2])
                self.assertEqual(g.second, (c, d)[g.first])
                self.assertEqual(g.diagnostic[2] != g.second, g.first == 0)
