from unittest import TestCase

from research.copper_guard.beacon.copper_guard_beacon import WORD, bars, decode, direct, exhaustive, replay, table
from research.copper.twice.copper_twice import age
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, words


class TestGuardBeacon(TestCase):
    def test_compiler(self):
        p = Program(("1", "01"))
        self.assertEqual(bars("01"), "0111")
        self.assertEqual(table(p).rules, ("", "11", "", "0111"))
        self.assertEqual(exhaustive(), (840, 476, 2703624))

    def test_boundaries(self):
        p = Program(("1",))
        for n in range(5):
            r = replay(p, "0"*n, n)
            self.assertTrue(r.terminal)
            self.assertTrue(r.heads.endswith(WORD))
            self.assertEqual(len(r.heads), r.first+48*n+25)
        run = replay(p, "1", 256)
        self.assertFalse(run.terminal)
        self.assertNotIn(WORD, run.heads)
        self.assertEqual(len(run.heads), run.first+48*256+25)

    def test_decode(self):
        for w in words(9):
            self.assertEqual(decode((age(0, w)-5)//2), w)

    def test_physical_strip(self):
        name, n, (a, b, c) = direct(native=EXE.is_file())
        self.assertTrue(name)
        self.assertEqual(n, 54)
        self.assertEqual(a[0], WORD)
        self.assertEqual(b[0], "0"*12+"1")
        self.assertEqual(c[0], "010000100001")
        self.assertEqual((a[1][0], b[1][0], c[1][0]), (8197, 8195, 15))
        self.assertEqual(a[1][1:], b[1][1:])
        self.assertEqual(a[1][-1], 22792)
        self.assertLess(c[1][6], a[1][0])
        self.assertGreater(c[1][7], a[1][0])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay(Program(("",)), "2")
        with self.assertRaises(ValueError):
            replay(Program(("",)), "", -1)
