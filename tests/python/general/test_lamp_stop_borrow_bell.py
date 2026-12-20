"""Stationary three-cell alarm, observations and same-cell diagnostics."""

import random
import unittest

from research.general.lamp_stop import borrow_bell as bell
from research.general.orbits.orbits import EXE


class Bell(unittest.TestCase):
    def test_empty(self):
        self.assertEqual(bell.replay((), extra=141, east="101100")[1:], ((), (), ()))

    def test_literal_positions(self):
        for other in ("", "00", "0110"):
            v = tuple(other[i:i+2] for i in range(0, len(other), 2))
            row = bell.install(("00",)+v)
            self.assertEqual(row.start, -112*(len(v)+1))
            self.assertEqual((row[row.start-1], row[row.start-2]), (0, 1))
            for word, site in (("01", -3), ("10", 0)):
                alt = bell.install((word,)+v)
                diff = [i for i in range(row.start, 1) if row[i] != alt[i]]
                self.assertEqual(diff, [site])

    def test_all_matches(self):
        v = ("11", "00", "01", "10", "11", "10", "10")
        for east in ("0", "1", "10100111"):
            self.assertEqual(bell.replay(v, east=east)[1:], (v, tuple("1110100"), (86, 142, 170)))
        self.assertEqual(bell.replay(v, flip=(1, 0))[1:], (v, tuple("1010100"), (30, 86, 142, 170)))
        self.assertEqual(bell.replay(v, flip=(3, -3))[1:], (v, tuple("1111100"), (142, 170)))
        self.assertEqual(bell.replay(v, backend="python")[1:], bell.replay(v)[1:])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_delayed_hit(self):
        rng = random.Random(25)
        silent = tuple(rng.choices(("00", "01", "11"), k=128))
        v = silent+("10", "00")
        self.assertEqual(bell.replay(v, extra=300)[-1], (28*128+2,))
        self.assertFalse(bell.replay(v, flip=(128, -3), extra=300)[-1])

    def test_bad_arguments(self):
        for entry in ("", "0", "010", "ab"):
            with self.assertRaises(ValueError):
                bell.install((entry,))
        for edit in ((2, 0), (0, -1), (-1, 0)):
            with self.assertRaises(ValueError):
                bell.replay(("01",), flip=edit)
