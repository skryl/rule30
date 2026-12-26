from os import environ
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_rim_duet_checker as ck
from research.general.orbits.orbits import EXE


class DuetChecker(TestCase):
    def test_initial_pins(self):
        x = ck.board("101", 0, 0)
        y = ck.board("101", 1, 1)
        self.assertEqual(x.start, -2022)
        self.assertEqual(x.data[:2], "00")
        self.assertEqual(y.data[:2], "11")
        self.assertEqual(x.data[2:], y.data[2:])
        self.assertEqual(x.left, "0")
        self.assertEqual(len(x.right), 35)
        self.assertEqual(sum(a != b for a, b in
                             zip(x.data, ck.board("101", 0, 0, False).data)), 1)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_first(self):
        self.assertEqual(ck.observe("", 0, 0)[1:4], (1435, -585, "011"))
        self.assertEqual(ck.observe("", 0, 0, edit=True).cells, "010")
        self.assertIsNone(ck.observe("", 0, 1, fire=False).contact)
        self.assertEqual(ck.observe("1", 1, 0).cells, "110")

    @skipUnless(EXE.is_file() and environ.get("RULE30_CHECKER_WIDE") == "1",
                "set RULE30_CHECKER_WIDE=1 to replay every input and operand pair")
    def test_digit_selection(self):
        for w in ("000", "100", "110", "111"):
            for p in (0, 1):
                for q in (0, 1):
                    active = ck.observe(w, p, q)
                    altered = ck.observe(w, p, q, edit=True)
                    self.assertNotEqual(active.cells[-1], altered.cells[-1])
                    self.assertEqual(active.cells[:2], altered.cells[:2])
            self.assertIsNone(ck.observe(w, 0, 1, fire=False).contact)


if __name__ == "__main__":
    main()
