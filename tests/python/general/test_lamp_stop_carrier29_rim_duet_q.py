from itertools import product
from unittest import TestCase, main, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.general.lamp_stop import carrier29_rim_duet_q as stage
from research.general.orbits.orbits import EXE


class DuetClock(TestCase):
    def test_lengths(self):
        self.assertEqual(tuple(map(len, stage.PERIODS)), (29, 29))
        self.assertEqual(stage.source("01", 2, 6), "110100")
        with self.assertRaises(ValueError):
            stage.source("11", 1, 2)
        with self.assertRaises(ValueError):
            stage.source("", -1, None)

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_register(self):
        for bits, index, operand in product(("", "00", "01", "111"), (0, 9), (0, 1)):
            with self.subTest(bits=bits, index=index, operand=operand):
                task = (bits, index, operand, "10111")
                report = stage.observe(*task, capacity=35)
                stage.check(report, *task)
                self.assertEqual(report.startup, 17086)

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_earlier(self):
        stock = stage.patch(35, 29, 1, "")
        for bits in ("0", "1", "00111", "111111"):
            with self.subTest(bits=bits):
                row = stage.board(bits, 29, capacity=35)
                self.assertTrue(row.data.startswith(stock))
                report = stage.observe(bits, 29, capacity=35)
                stage.check(report, bits, 29)
                self.assertEqual(report.next_high, int("1" in bits))
                self.assertEqual(report.nands[-1], "0")


if __name__ == "__main__":
    main()
