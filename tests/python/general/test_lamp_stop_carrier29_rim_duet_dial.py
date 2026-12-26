from os import environ
from unittest import TestCase, main, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.general.lamp_stop import carrier29_rim_duet_dial as dial
from research.general.orbits.orbits import EXE


class DuetDial(TestCase):
    def test_weight(self):
        for i in range(32):
            w = dial.weight(i)
            self.assertEqual(w % 2, 1)
            self.assertGreater(4 << i, w)
            self.assertEqual((29*(w//2)+26) % (2 << i), 0)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_taps(self):
        self.assertEqual([dial.tap(i) for i in range(9)], [3, 4, 6, 7, 9, 15, 16, 24, 25])

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_launch(self):
        for i in (2, 3):
            for d in (0, 1):
                a = dial.observe(i, str(d), 1, 1)
                b = dial.observe(i, str(d), 1, 1, edit=True)
                self.assertEqual((a.word, b.word), ("1011", "0011"))
                self.assertEqual(a.result == b.result, i == 2 and d == 1)

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_arithmetic(self):
        for m in range(4):
            for a in range(2):
                _, _, first, second = dial.update("1"*m+"0"*(3-m), a, 1)
                self.assertEqual(int(first[0]+second[1], 2), (m+a) % 4)
                self.assertEqual(int(second[0]), 1-m//2)

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file() and
                environ.get("RULE30_DIAL_WIDE") == "1", "set RULE30_DIAL_WIDE=1")
    def test_long(self):
        for i in range(4, 8):
            for d in (0, 1):
                for a in (0, 1):
                    x = dial.observe(i, str(d), a, 1)
                    y = dial.observe(i, str(d), a, 1, edit=True)
                    self.assertEqual(x.digit, d)
                    self.assertEqual(x.result == y.result, not x.tap % 2 and d == 1)


if __name__ == "__main__":
    main()
