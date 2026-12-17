import unittest

from research.compass_bell.crest_selector_cascade import compass_bell_crest_selector_cascade as s
from research.general.orbits.orbits import EXE


class CascadeTest(unittest.TestCase):
    def test_patch(self):
        for i, slot in enumerate(("00", "01", "10", "11")):
            r = s.encode("", 0, 1, 1, 0, "00"+slot+"11")
            self.assertEqual(r.data[2:4], ("11", "00", "10", "01")[i])

    @unittest.skipUnless(EXE.is_file(), "needs exact orbit tools")
    def test_orbit(self):
        for args in (("", 1, 0, 1, 0, ""), ("1", 0, 1, 0, 1, "0011"),
                     ("000", 0, 1, 1, 0, "10000111010100"),
                     ("11010", 1, 0, 0, 1, "10110111"*4)):
            g = s.replay(*args)
            self.assertEqual(g.cells, 283+510*len(args[0])+len(args[-1]))
            self.assertEqual(len(g.states), len(g.slots)+1)
