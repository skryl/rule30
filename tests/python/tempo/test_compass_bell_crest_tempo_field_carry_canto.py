import unittest

from research.tempo.field_carry_canto import compass_bell_crest_tempo_field_carry_canto as canto
from research.general.orbits.orbits import EXE
from research.watch_head.fork.watch_head_fork import PRELOAD


class CantoTests(unittest.TestCase):
    def test_stream(self):
        for controls in ("", "0", "1", "111", "100100100110"):
            self.assertEqual(canto.stream(controls, 40), canto.chime.source(controls, 40))

    @unittest.skipUnless(PRELOAD.is_file() and EXE.is_file(), "needs fast tools")
    def test_sync(self):
        # A separate diagnostic on the empty input starts in the high regime.
        for kind, lag in (("first", 1), ("second", 3)):
            result = canto.replay("", 3, kind, prime=True, after=10800)
            self.assertEqual(result.losses, (result.launch+lag,))
            self.assertEqual(result.pairs, 32412)
            self.assertEqual(len(result.reports), 4)
            self.assertEqual(len(result.spatial), 3)

    @unittest.skipUnless(PRELOAD.is_file() and EXE.is_file(), "needs fast tools")
    def test_late(self):
        result = canto.replay("0001", 50, "second", after=30)
        self.assertEqual(result.losses, (2099065,))
        self.assertEqual(result.reports[0], 1799971)
        self.assertEqual(result.reports[-1], 2099063)
        self.assertEqual(len(result.spatial), 50)
