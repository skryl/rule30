from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.copper.carillon.copper_carillon import WORDS, step
from research.copper.coda.copper_coda import SPIN, reports, station
from research.general.orbits.orbits import EXE


class TestCoda(TestCase):
    def test_spin(self):
        for start in WORDS:
            state = start
            seq = []
            for _ in range(9):
                state = WORDS[int(SPIN[WORDS.index(step(state))])]
                seq.append(state)
            self.assertEqual(set(seq), {"000", "001", "010"})
            self.assertEqual(seq, seq[:3] * 3)
            for j in range(3):
                self.assertNotEqual(seq[2**j - 1], seq[2**(j+1) - 1])

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_native(self):
        for word, hits in (("0", (266503,)), ("01110", ())):
            trace = station("111", word, 21, 6)
            self.assertEqual(reports(trace), hits)
            self.assertEqual(trace.triples[-6:], ("000", "001", "010") * 2)
