from unittest import TestCase, skipUnless

from research.general.grid_revisit.grid_revisit_clock_rail_counter import PIN
from research.general.orbits.orbits import EXE
from research.track.spool.spindle_portal_shade_latch_rotor_alarm import install, replay


@skipUnless(PIN.is_file() and EXE.is_file(), "needs native runners")
class AlarmTest(TestCase):
    def test_stationary(self):
        rows = [install("", b, "Q", 0x04) for b in (0, 1)]
        self.assertEqual(rows[0].row.start, rows[1].row.start)
        self.assertEqual(rows[0].until, rows[1].until)
        self.assertEqual(rows[0].decision, rows[1].decision)
        for b, a in enumerate(rows):
            self.assertEqual((a.row.left, a.row.right), ("01", "0"))
            _, q, bit, t = replay(a)
            self.assertEqual(q, (5, 2)[b])
            self.assertEqual(bit, 1-b)
            self.assertEqual(t, a.until-232-1913 if b else None)
            _, q1, bit1, t1 = replay(a, flip=True)
            self.assertEqual((q1, bit1), (q, bit))
            self.assertEqual(t1, None if b else a.until-232-1913)
