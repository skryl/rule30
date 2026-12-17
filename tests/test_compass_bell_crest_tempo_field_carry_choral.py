import unittest

from research.tempo.field_carry_choral import compass_bell_crest_tempo_field_carry_choral as choral
from research.general.orbits.orbits import EXE
from research.watch_head.fork.watch_head_fork import PRELOAD


@unittest.skipUnless(PRELOAD.is_file() and EXE.is_file(), "needs fast tools")
class ChoralTests(unittest.TestCase):
    def test_missing_beat(self):
        quiet = choral.replay("0")
        bright = choral.replay("1")
        self.assertEqual(quiet.cells, bright.cells)
        self.assertIsNone(quiet.first_loss)
        self.assertEqual(quiet.marks, ())
        self.assertEqual(quiet.reports, ())
        self.assertEqual(bright.source_step, 761)
        self.assertEqual(bright.first_loss, 754821)
        self.assertEqual(bright.marks, (754720, 903941))
        self.assertEqual(bright.reports, (786624, 935845))

    def test_single_flips(self):
        for flags, loss in [((1, 0), 755462), ((0, 1), 755466)]:
            out = choral.replay("0", edit=(5, *flags))
            self.assertEqual(out.first_loss, loss)
            self.assertEqual(out.reports, (786624, 935845))
