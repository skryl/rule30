import unittest

from research.tempo.field_carry_peal import compass_bell_crest_tempo_field_carry_peal as peal
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words
from research.watch_head.fork.watch_head_fork import PRELOAD


class PealTests(unittest.TestCase):
    def test_literal(self):
        for word in words(5):
            data = peal.deck(word)
            pairs = peal.chime.source(data, len(data)+6)
            step = next((i+1 for i, a, b in pairs if a and b), None)
            if "1" not in word:
                self.assertIsNone(step)
            else:
                i = word.index("1")
                self.assertEqual(step, 96*len(data)+72+64*i+113)

    @unittest.skipUnless(PRELOAD.is_file() and EXE.is_file(), "needs fast tools")
    def test_heartbeat(self):
        quiet = peal.replay("0")
        bright = peal.replay("1")
        self.assertEqual(quiet.cells, bright.cells)
        self.assertIsNone(quiet.first_loss)
        self.assertIsNone(quiet.first_report)
        self.assertEqual(bright.source_step, 761)
        self.assertEqual(bright.first_loss, 738907)
        self.assertEqual(bright.raw_mark, 747206)
        self.assertEqual(bright.first_report, 786624)
