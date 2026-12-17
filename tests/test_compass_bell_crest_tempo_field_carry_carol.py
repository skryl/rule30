import unittest

from research.tempo.field_carry_carol import compass_bell_crest_tempo_field_carry_carol as carol
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


class CarolTests(unittest.TestCase):
    def test_small(self):
        for w in words(3):
            r = carol.replay(w, through=750)
            k = w.find("1")
            if k < 0:
                self.assertEqual(r.misses, 2*len(w)+5)
                self.assertIsNone(r.launch)
            else:
                j = len(w)+2+k
                self.assertEqual(r.misses, j)
                self.assertEqual(r.launch, 182+26*(8*j+5))
                self.assertEqual(r.written, r.launch+170)
                self.assertEqual(r.front, r.launch+182)
            self.assertIsNone(r.first_0010)

    def test_locality(self):
        a = carol.install("010")
        b = carol.install("011")
        before = carol.cut(carol.slot(7))
        self.assertEqual(a.data[:before], b.data[:before])
        self.assertNotEqual(a.data[before:], b.data[before:])
        self.assertEqual(a.left, a.right[::-1])
        self.assertEqual(list(carol.source("010", 10)), [(0, "")]*6+[(1, "0110")])

    def test_diagnostics(self):
        r = carol.replay("001", controls=True)
        self.assertEqual((r.misses, r.written, r.front), (7, 1938, 1950))
        self.assertEqual(r.expected, 2374215)

    @unittest.skipUnless(EXE.is_file(), "needs the fast sampler")
    def test_receiver(self):
        r = carol.replay("1", full=True)
        self.assertEqual(r.first_0010, 716507)
        self.assertEqual(r.checked_through, r.first_0010)
