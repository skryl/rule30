import unittest

from research.tempo.field_carry_coda import compass_bell_crest_tempo_field_carry_coda as coda
from research.general.orbits.orbits import EXE
from research.watch_head.fork.watch_head_fork import PRELOAD


class CodaTests(unittest.TestCase):
    def test_alignment(self):
        for n in range(1000):
            w = coda.width(n)
            t = coda.PERIOD*n+9184
            self.assertLessEqual(8800+7*t, w)
            self.assertLessEqual(w, 8900+7*t)
            self.assertEqual((100-10*t-w) % 101, 0)

    @unittest.skipUnless(PRELOAD.is_file() and EXE.is_file(), "needs fast tools")
    def test_full(self):
        run = coda.replay("", full=True, tail=3*coda.PERIOD)
        self.assertEqual(run.tested_cells, run.full_cells)
        self.assertEqual(run.onsets, ())
        self.assertEqual(run.alarms, ())

    @unittest.skipUnless(PRELOAD.is_file() and EXE.is_file(), "needs fast tools")
    def test_comparison(self):
        run = coda.replay("0001")
        self.assertEqual(run.alarms, (11*coda.PERIOD+9228,))
        self.assertEqual(run.onsets, (12*coda.PERIOD+9228,))
        self.assertEqual(coda.replay("0001", edit=(1, 0, 1)).alarms, ())
