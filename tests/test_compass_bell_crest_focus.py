"""Every local command input and all phases of the moving marked bit."""
import unittest

from research.compass_bell.crest_focus import compass_bell_crest_focus as focus
from research.general.orbits.orbits import EXE


class FocusTest(unittest.TestCase):
    def test_all_inputs(self):
        self.assertEqual(focus.all_inputs(), 384)

    def test_silent(self):
        r = focus.replay(0, 0, "", extra=75)
        self.assertIsNone(r.first)
        self.assertGreater(r.head_reads, 13)

    @unittest.skipUnless(EXE.is_file(), "requires orbit_fast for extended replay")
    def test_report(self):
        r = focus.replay(1, 1, "1")
        self.assertEqual(r.first, 13*focus.series.command(1, 0)+11)
        self.assertEqual(r.head_reads, 689*13)
