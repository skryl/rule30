from itertools import product
from unittest import TestCase

from research.compass_bell.overview.compass_bell import Target, encode_program
from research.compass_bell.duet.compass_bell_duet import EXAMPLE, cadence, check, extra, replay, scale
from research.general.rule30.rule30 import Program


class TestCompassBellDuet(TestCase):
    def test_tables(self):
        self.assertEqual(check(5), 4930)

    def test_alignment_and_cadence(self):
        self.assertEqual((scale(0), extra(0)), (16, 1))
        for z in (0, 1, 2, 9, 42, encode_program(EXAMPLE), (1 << 300)+11):
            c, y = 13+26*z, 14+26*z
            for _ in range(extra(z)):
                y += y & -y
            self.assertEqual(y, scale(z))
            self.assertLess(c, scale(z))
            for i, fresh, bit in product(range(8), (True, False), "01"):
                m, d = cadence(EXAMPLE, z, i, fresh, bit)
                self.assertLess(0, m)
                self.assertLess(m, d)

    def test_raw_control(self):
        _, empty = replay(EXAMPLE, "", raw=True, backend="python")
        self.assertEqual(len(empty), 1)
        self.assertFalse(empty[0].output.gate)
        _, negative = replay(EXAMPLE, "0", raw=True)
        self.assertEqual([z.output.bit for z in negative], ["0", None])
        self.assertFalse(any(z.output.gate for z in negative))

    def test_written_mark(self):
        _, visits = replay(EXAMPLE, "1")
        self.assertEqual([v.main for v in visits], [1, 52313, 56537])
        self.assertEqual([v.auxiliary for v in visits], [217, 64729, 64729])
        self.assertEqual([v.output.bit for v in visits], ["1", "1", None])
        self.assertEqual([v.output.gate for v in visits], [False, True, False])
        self.assertEqual(visits[1].tick, 1674023)

    def test_long_growth(self):
        p = Target(Program(("110", "011", "101", "11", "10")), 4)
        for packed in (False, True):
            _, visits = replay(p, "11", steps=48, packed=packed)
            self.assertEqual(len(visits), 48)
            self.assertGreater(visits[-1].main, 2**300)
            self.assertTrue(any(v.output.gate for v in visits))
            for x, y in zip(visits, visits[1:]):
                self.assertLessEqual(x.main+64, y.main)
                self.assertLessEqual(x.auxiliary, y.auxiliary)

    def test_invalid(self):
        for bad in (lambda: replay(EXAMPLE, "0", steps=0),
                    lambda: replay(EXAMPLE, "0", width=1), lambda: scale(-1)):
            with self.assertRaises(ValueError):
                bad()
