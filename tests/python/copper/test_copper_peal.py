from itertools import product
from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.copper.peal.copper_peal import HIGH, WORDS, command, pins, state, step, trace
from research.general.orbits.orbits import EXE


class TestPeal(TestCase):
    def test_symbolic(self):
        for a, b, c in product(range(2), repeat=3):
            triple = pins(a, b, c)
            for j in range(120):
                triple = WORDS[int(command(j)[WORDS.index(step(triple))])]
                self.assertEqual(triple, state(j) if a and b and c else "000")
                self.assertEqual(triple[2] == "1", bool(a and b and c and j % 40 in HIGH))
                self.assertEqual(triple == "110", bool(a and b and c and j % 40 == 39))

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_initial(self):
        for a, b, c in product(range(2), repeat=3):
            result = trace(a, b, c, 2)
            self.assertEqual(result.triples[1:], ("001", "010") if a and b and c else ("000", "000"))
            self.assertFalse(result.alarms)
