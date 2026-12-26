from os import environ
from unittest import TestCase, main, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.general.lamp_stop import carrier29_rim_duet_four as four
from research.general.orbits.orbits import EXE


@skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
class DuetFour(TestCase):
    def test_unchanged_west(self):
        x = four.board("000", 1, 1)
        y = four.board("111", 1, 1)
        self.assertEqual(x.start, -18986)
        self.assertEqual(x.data[:18985], y.data[:18985])
        self.assertEqual(x.right, y.right)
        self.assertEqual(x.left, "0")

    def test_command(self):
        for p in (0, 1):
            for q in (0, 1):
                r = four.observe("101", p, q)
                self.assertEqual((r.command, int(r.sum_bits, 2)), (p & q, 2+(p & q)))

    @skipUnless(environ.get("RULE30_DIAL_WIDE") == "1", "set RULE30_DIAL_WIDE=1")
    def test_carry(self):
        for m in (3, 7, 15):
            for a in (0, 1):
                r = four.observe("1"*m, a, 1)
                self.assertEqual(int(r.sum_bits, 2), (m+a) % 16)


if __name__ == "__main__":
    main()
