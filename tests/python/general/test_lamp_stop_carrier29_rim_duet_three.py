from os import environ
from unittest import TestCase, main, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.general.lamp_stop import carrier29_rim_duet_three as three
from research.general.orbits.orbits import EXE


@skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
class DuetThree(TestCase):
    def test_unchanged_west(self):
        x = three.board("000", 1, 1)
        y = three.board("111", 1, 1)
        self.assertEqual(x.start, -33411)
        self.assertEqual(x.data[:33410], y.data[:33410])
        self.assertEqual(x.right, y.right)
        self.assertEqual(x.left, "0")

    def test_command(self):
        for p in (0, 1):
            for q in (0, 1):
                r = three.observe("101", p, q)
                self.assertEqual((r.command, int(r.sum_bits, 2)), (p & q, 2+(p & q)))

    @skipUnless(environ.get("RULE30_DIAL_WIDE") == "1", "set RULE30_DIAL_WIDE=1")
    def test_carry(self):
        for m in range(9):
            for a in (0, 1):
                r = three.observe("1"*m+"0"*(8-m), a, 1)
                self.assertEqual(int(r.sum_bits, 2), (m+a) % 8)


if __name__ == "__main__":
    main()
