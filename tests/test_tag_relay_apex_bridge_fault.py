import os
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.beat.tag_relay_apex_beat import baseline
from research.tag_relay_apex.bridge_fault.tag_relay_apex_bridge_fault import CHANGES, L, WINDOW, check, collision, counter
from research.tag_relay_apex.loss_detect.tag_relay_apex_loss_detect import missed


class BridgeFaultTests(unittest.TestCase):
    def test_changes(self):
        self.assertEqual(len(CHANGES), 19)
        self.assertEqual(CHANGES, tuple(t for t in range(2066, 2162)
                                       if missed(t) != (t == 2115 or baseline(t))))
        self.assertIn(2115, CHANGES)

    def test_limits(self):
        with self.assertRaises(ValueError):
            check(None, 0, (), (), ())
        with self.assertRaises(ValueError):
            check(None, 0, ((),), (), (0,))
        with self.assertRaises(ValueError):
            counter(3)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_two_edits_in_one_visit(self):
        base, changed = collision()
        self.assertEqual(base.phases, (5, 3))
        self.assertEqual(changed.phases, base.phases)
        self.assertEqual(base.intact, (2109,))
        self.assertEqual(changed.damaged, (2104,))
        self.assertEqual(changed.intact, ())
        self.assertEqual(changed.accepted, base.accepted)
        self.assertEqual(len(base.column), L+WINDOW)

    @unittest.skipUnless(os.environ.get("APEX_DUAL_FULL"), "two 1,774,112-tick cones")
    def test_counter(self):
        live, quiet = counter(), counter(4)
        self.assertEqual(live.phases, (9, 3, 5, 5))
        self.assertEqual(live.generated, ("0000", "0000", "0110", "0110"))
        self.assertEqual(live.damaged, (2*L+2104,))
        self.assertEqual(live.intact, (3*L+2109,))
        self.assertEqual(live.accepted, (2*L+2104, 3*L+2104))
        self.assertEqual(quiet.phases, (11, 15, 4, 2))
        self.assertEqual(quiet.accepted, ())
        self.assertEqual(len(quiet.column), 3*L+WINDOW)
