import unittest

from research.tempo.field_carry_alto import compass_bell_crest_tempo_field_carry_alto as alto
from research.general.orbits.orbits import EXE
from research.watch_head.fork.watch_head_fork import PRELOAD


class AltoTests(unittest.TestCase):
    def test_patterns(self):
        patterns = {alto.word(s, p) for s in range(2) for p in range(14)}
        self.assertEqual(len(patterns), 28)
        self.assertEqual(len(alto.LEFT), 728)

    @unittest.skipUnless(PRELOAD.is_file() and EXE.is_file(), "needs fast tools")
    def test_empty_edits(self):
        for e in (0, 1):
            for f in (0, 1):
                result = alto.replay("", 10, edit=(0, e, f))
                self.assertEqual(result.last_break, 158459)
                self.assertEqual([p[-1] for p in result.pairs], [0, e ^ f, 0]*10)

    @unittest.skipUnless(PRELOAD.is_file() and EXE.is_file(), "needs fast tools")
    def test_comparison(self):
        result = alto.replay("0001", 12)
        self.assertEqual(result.onsets, (1799880,))
        self.assertEqual(result.reports, (1799971,)+result.marks)
        self.assertEqual([p[-1] for p in result.pairs], [0, 1, 0]*12)
