import unittest

from research.tempo.field_carry_lilt import compass_bell_crest_tempo_field_carry_lilt as lilt
from research.general.orbits.orbits import EXE
from research.watch_head.fork.watch_head_fork import PRELOAD


class LiltTests(unittest.TestCase):
    def test_cover(self):
        self.assertEqual(tuple(lilt.beats(lilt.KEY+lilt.KEY[1:])), (10, 20))
        self.assertEqual(lilt.first_change((10, 10+lilt.LAG)), 10+2*lilt.LAG)
        self.assertEqual(lilt.first_change((20+lilt.LAG,)), 20+lilt.LAG)

    @unittest.skipUnless(PRELOAD.is_file() and EXE.is_file(), "needs fast tools")
    def test_taps(self):
        baseline = [lilt.replay(str(i)) for i in (0, 1)]
        quiet, bright = baseline
        self.assertIsNone(quiet.masked_loss)
        self.assertTrue(quiet.history)
        self.assertIn(755333, quiet.history)
        self.assertNotIn(755333, bright.history)
        self.assertEqual(bright.masked_loss, 755333)
        self.assertEqual(bright.reports[0], 786624)
        for b in (0, 1):
            for e, f in ((0, 1), (1, 0), (1, 1)):
                with self.subTest(b=b, e=e, f=f):
                    r = lilt.replay(str(b), edit=(5, e, f))
                    expected = baseline[b ^ e ^ f]
                    self.assertEqual(r.raw_loss, 754821 if b else (755462 if e else 755466))
                    self.assertEqual(r.masked_loss, expected.masked_loss)
                    self.assertEqual(r.history, expected.history)
                    self.assertEqual(r.reports, expected.reports)
                    self.assertEqual(r.selectors, expected.selectors)
