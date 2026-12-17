from itertools import product
from unittest import TestCase

from research.compass.triad import compass_triad as t
from research.compass.trim import compass_trim as m
from research.general.rule30.rule30 import words


class TestCompassTrim(TestCase):
    def test_short(self):
        for rules in product(words(2), repeat=3):
            program = t.Program(rules)
            for mark in range(3):
                for word in words(3):
                    self.assertEqual(m.first(program, mark, word), t.decide(program, mark, word).first)

    def test_size(self):
        for n in range(6):
            for k in range(6):
                tape = m.tape(n, k)
                self.assertEqual(len(tape), 3*(4**n+4**k))
                phase, colors = t.encode(0, tape)
                self.assertEqual(phase, 0)
                self.assertEqual("".join(map(str, colors)), m.level(0, n)+m.level(1, k))

    def test_delay(self):
        for k in range(7):
            for n in range(k+1):
                binary = next((i for i, *_, hit in m.generations(n, k) if hit), None)
                predicted = n+1 if n < k else None
                self.assertEqual(binary, predicted)
                self.assertEqual(m.first(m.EXAMPLE, 2, m.tape(n, k)), predicted)

    def test_opposite(self):
        a, b, c = m.opposite()
        self.assertEqual(a+b+c, 162)
        self.assertEqual(c, 0)

    def test_bad_input(self):
        for c, d in ((3, 0), (-1, 1), (0, -1)):
            with self.assertRaises(ValueError):
                m.level(c, d)
        with self.assertRaises(ValueError):
            m.limit(-1)
