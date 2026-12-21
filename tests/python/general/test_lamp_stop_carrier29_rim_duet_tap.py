from os import environ
from unittest import TestCase, main, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.general.lamp_stop import carrier29_rim_duet_tap as tap
from research.general.lamp_stop.carrier29_twist import Banks
from research.general.orbits.orbits import EXE


@skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
class DuetTap(TestCase):
    def test_appointment(self):
        bank = Banks("0", "1")
        normal = tap.observe(427, bank, 2, 70)
        tap.check(normal, 427, bank)
        self.assertEqual(normal.moving, ((7482, 1), (37962, 0)))
        self.assertEqual(normal.earlier[-1], tap.Entry(70, 39962, 1, 0, 3, 2, 1))
        edited = tap.observe(427, bank, 2, 70, edit=True)
        tap.check(edited, 427, bank, edit=True)
        self.assertEqual(normal.moving, edited.moving)
        self.assertEqual(normal.earlier[:-1], edited.earlier[:-1])
        self.assertEqual(edited.earlier[-1], tap.Entry(70, 39962, 1, 0, 1, 2, 3))
        for bad in (71, -2, 428):
            with self.assertRaises(ValueError):
                tap.observe(427, bank, 2, bad)

    @skipUnless(environ.get("RULE30_BRIDGE_LATE"), "set RULE30_BRIDGE_LATE=1 for 14 moving decisions")
    def test_delayed(self):
        bank = Banks("0", "1")
        for edit in (False, True):
            a, b = (tap.observe(r, bank, 14, 854, edit=edit) for r in (854, 1281))
            tap.check(a, 854, bank, edit=edit)
            tap.check(b, 1281, bank, edit=edit)
            self.assertEqual(a.moving, b.moving)
            self.assertEqual(a.moving[-1], (403722, 0))
            self.assertEqual(a.earlier[:-1], b.earlier[:-1])
            self.assertEqual(a.earlier[-1], tap.Entry(854, 403738, 0, 0, 1+2*edit, 2, 3-2*edit))
            self.assertEqual(b.earlier[-1], tap.Entry(854, 403738, 1, 0, 3-2*edit, 2, 1+2*edit))


if __name__ == "__main__":
    main()
