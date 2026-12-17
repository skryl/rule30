from itertools import product
from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.copper.chord.copper_chord import (ANCHOR, HOT, PERIOD, WORDS, block, encode, initial,
                          reports, source, step, table, trace)
from research.double_relay_bobbin_track.three.double_relay_bobbin_track_three import signals
from research.general.orbits.orbits import EXE


class TestChord(TestCase):
    def test_source(self):
        for h, bit in product(range(3), range(2)):
            states = list(source(h, bit, 4500))
            self.assertEqual(states[6], (6, encode(block(h)+"0"*bit)))
            highs = list(signals(tape[0] for _, tape in states))
            if bit:
                self.assertGreater(len(highs), 20)
                self.assertEqual(highs[-20:], list(range(highs[-20], 4501, 40)))
            else:
                self.assertFalse(highs)

    def test_lamps(self):
        for bit, calibration in product(range(2), repeat=2):
            bits = initial(bit, calibration)
            lamps = []
            for i in range(320):
                token = int(table(i)[WORDS.index(step(bits))])
                bits = WORDS[token]
                if token == HOT:
                    lamps.append(ANCHOR + i*PERIOD)
            start = ANCHOR + PERIOD*(4+10*calibration)
            expected = tuple(start + 530800*k for k in range(8)) if bit else ()
            self.assertEqual(reports(lamps, 320), expected)

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_native(self):
        for bit in range(2):
            for calibration in range(2):
                expected = (54183 + 132700*calibration,) if bit else ()
                trial = trace(bit, calibration)
                self.assertEqual(reports(trial.alarms, 19), expected)
