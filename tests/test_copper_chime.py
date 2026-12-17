from itertools import product
from unittest import TestCase

from research.copper.chime.copper_chime import CODE, age, source, spell, terminal
from research.copper.twice.copper_twice import age as binary_age
from research.general.rule30.rule30 import Program, words


class TestChime(TestCase):
    def test_age(self):
        for w in words(5):
            self.assertEqual(age(7, w), binary_age(7, w))

    def test_only_phase(self):
        phases = [(c, i) for c, w in CODE.items() for i in range(12)
                  if age(i, w[i:]) % 13 == 0]
        self.assertEqual(phases, [("*", 6)])
        for a, b in product(CODE, repeat=2):
            w = spell(a+b)
            self.assertEqual(age(0, w) % 13, 5)
            self.assertEqual(age(0, "10"+w) % 13, 0)
            self.assertEqual([i for i in range(12) if w[i:i+4] == "0110"],
                             [6] if a == "*" else [])

    def test_never(self):
        p = Program(("001", "010", ""))
        self.assertEqual(source(p, 2, "010010", 32), (387, ()))
        self.assertEqual(source(p, 2, "010110", 32)[1], (18, *range(25, 32)))

    def test_empty(self):
        self.assertEqual(source(Program(("",)), 0, "", 100), (3, ()))
        self.assertEqual(source(Program(("",)), 0, "00", 100), (27, ()))

    def test_drain(self):
        n, dates = terminal(Program(("1", "")), 1, "10", 3)
        self.assertEqual(n, 111179)
        self.assertEqual(dates, tuple(range(1334168, 1334253, 12)))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            source(Program(("",)), 1, "", 0)
        with self.assertRaises(ValueError):
            source(Program(("",)), 0, "", -1)
