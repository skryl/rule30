import unittest

from research.general.orbits.orbits import EXE
from research.track_chime.short_rescue.track_chime_short_rescue import verify


class CausalTest(unittest.TestCase):
    @unittest.skipUnless(EXE.is_file(), "run make orbit_fast for native replay")
    def test_different_retry_numbers(self):
        for fixture, result in ((0, (7, 9, 7)), (1, (13, 6, 6))):
            r = verify(fixture, 0, 3, 7)
            self.assertEqual((r.primary, r.secondary, r.edited), result)

    @unittest.skipUnless(EXE.is_file(), "run make orbit_fast for native replay")
    def test_clock_loss_only(self):
        for fixture in (0, 1):
            r = verify(fixture, 1)
            self.assertEqual(r.edited < r.secondary, fixture == 1)
            self.assertEqual(r.edited, min(r.primary, r.secondary))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            verify(0, 0, -1)
