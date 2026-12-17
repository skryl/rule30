import unittest

from research.tempo.field_carry_trill import compass_bell_crest_tempo_field_carry_trill as trill
from research.hidden_tile.oak.hidden_tile_oak import _wave
from research.general.orbits.orbits import EXE
from research.watch_head.fork.watch_head_fork import PRELOAD


class TrillTests(unittest.TestCase):
    def test_handoff(self):
        for phase in (0, 1):
            self.assertEqual(tuple(trill.transfers(_wave(phase, 200000))), (168043,))

    @unittest.skipUnless(PRELOAD.is_file() and EXE.is_file(), "needs fast tools")
    def test_stationary_edits(self):
        for e in (0, 1):
            for f in (0, 1):
                run = trill.replay("", 10, edit=(0, e, f), full=True)
                self.assertEqual(len(run.pairs), 30)
                self.assertEqual([p[-1] for p in run.pairs], [0, e ^ f, 0]*10)

    @unittest.skipUnless(PRELOAD.is_file() and EXE.is_file(), "needs fast tools")
    def test_late_comparison(self):
        run = trill.replay("0001", 12)
        self.assertEqual(len(run.pairs), 36)
        self.assertEqual([p[-1] for p in run.pairs], [0, 1, 0]*12)
