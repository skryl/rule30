import unittest

from research.tempo.field_carry_echo import compass_bell_crest_tempo_field_carry_echo as echo
from research.general.orbits.orbits import EXE
from research.watch_head.fork.watch_head_fork import PRELOAD


class EchoTests(unittest.TestCase):
    def test_arbitrary_phase(self):
        p = echo.PERIOD
        for phase in (10, 777, p-1):
            history = [phase, phase+4*p, phase+5*p]
            self.assertEqual(echo.reports(history, 6*p), (phase+2*p, phase+3*p))

    @unittest.skipUnless(PRELOAD.is_file() and EXE.is_file(), "needs fast tools")
    def test_two_ones(self):
        p = echo.PERIOD
        run = echo.replay("11")
        changed = echo.replay("11", edit=(0, 1, 0))
        self.assertEqual(run.data, tuple(755333+i*p for i in range(6)))
        self.assertEqual(changed.data, run.data[3:])
        self.assertEqual(run.marks, run.data[:2])
        self.assertEqual(changed.marks, run.data[3:5])
        self.assertEqual(run.selectors[:6], changed.selectors[:6])
        self.assertTrue(all(a != b for a, b in zip(run.selectors[6:], changed.selectors[6:])))
