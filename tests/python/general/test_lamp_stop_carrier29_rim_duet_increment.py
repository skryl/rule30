from os import environ
from unittest import TestCase, main, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.general.lamp_stop import carrier29_rim_duet_increment as inc
from research.general.orbits.orbits import EXE


@skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
class DuetIncrement(TestCase):
    def check(self, m, offset):
        values = [inc.observe("1"*m, a, 1, offset, flip=f) for a in (0, 1) for f in (0, 1)]
        self.assertEqual(len({v.date for v in values}), 1)
        self.assertEqual({v.old_digits for v in values}, {f"{m % 16:04b}"})
        for i, v in enumerate(values):
            self.assertEqual(v.command, i >> 1)
            self.assertEqual(int(v.increment, 2), (m+int(i in (1, 2))) % 4)
        a, b, c, d = values
        self.assertEqual((a.toggle, a.carry), (d.toggle, d.carry))
        self.assertEqual((b.toggle, b.carry), (c.toggle, c.carry))
        self.assertEqual(a.toggle != b.toggle, bool(m % 2))
        self.assertEqual(a.carry != b.carry, m % 8 == 7)

    def test_decisions(self):
        self.check(0, 0)
        self.check(1, 11)

    @skipUnless(environ.get("RULE30_DIAL_WIDE") == "1", "set RULE30_DIAL_WIDE=1")
    def test_carries(self):
        self.check(3, 5)
        self.check(7, 1)


if __name__ == "__main__":
    main()
