import unittest

from research.tempo.field_carry_arco import compass_bell_crest_tempo_field_carry_arco as arco
from research.general.orbits.orbits import EXE
from research.watch_head.fork.watch_head_fork import PRELOAD


@unittest.skipUnless(PRELOAD.is_file() and EXE.is_file(), "needs fast tools")
class ArcoTests(unittest.TestCase):
    def test_first(self):
        run = arco.replay("", 12, edit=0, switch=True)
        self.assertEqual(len(run.pairs), 37)
        self.assertEqual(sum(p[-1] for p in run.changed), 1)

    def test_late(self):
        run = arco.replay("0001", 21, edit=13)
        self.assertEqual(len(run.pairs), 64)
        self.assertEqual(sum(p[-1] for p in run.changed), 14)
