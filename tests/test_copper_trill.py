from itertools import product
from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.copper.trill.copper_trill import (ANCHOR, CLEAR, HOT, PAYLOAD, PERIOD, WORDS, dates, maps,
                          source, step, trace, word)
from research.general.orbits.orbits import EXE


class TestTrill(TestCase):
    def test_input(self):
        for depth in range(4):
            onset = 840 * ((1 << depth) - 1) + 1320
            for bits in product(range(2), repeat=3):
                for fill in ("0", "1"):
                    trial = word(bits, depth, fill)
                    src = source(PAYLOAD, trial, onset + 130)
                    expected = tuple(range(onset + 20, onset + 130, 40)) if sum(bits) % 2 == 0 else ()
                    self.assertEqual(tuple(k for k in src.alarms() if k >= onset + 20), expected)

    def test_rotation(self):
        for bits in product(range(2), repeat=3):
            state = CLEAR
            alarms = []
            for i, m in enumerate(maps(bits, 361)):
                state = int(m[WORDS.index(step(WORDS[state]))])
                if state == HOT:
                    alarms.append(ANCHOR + i * PERIOD)
            expected = tuple(40913 + 530800 * i for i in range(9)) if sum(bits) % 2 == 0 else ()
            self.assertEqual(dates(alarms), expected)

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_native(self):
        # Prefix ending just beyond the first complete packet.
        self.assertEqual(dates(trace((0, 1, 1), 32).alarms), (40913,))
