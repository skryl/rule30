from itertools import product
from unittest import TestCase

from research.general.rule30.rule30 import Program
from research.watch_head_canal.age.watch_head_canal_age import decode, inspect, pair


class Age(TestCase):
    def test_generated(self):
        for rules in (("0", "1"), ("101", "", "10"), ("", ""), ("1",)):
            program = Program(rules)
            seen = {}
            for size in range(6):
                for letters in product("01", repeat=size):
                    w = "".join(letters)
                    for i, age, phase, tape in inspect(program, w, 24):
                        self.assertEqual(decode(age), (i, w[:i]))
                        if size <= i and tape:
                            self.assertEqual(seen.setdefault(age, w), w)

    def test_shared(self):
        for k in (1, 2, 4, 10, 63):
            ages = pair(k)
            self.assertEqual(len(ages), 2*k+2)
            self.assertEqual(decode(ages[-1]), (2*k+1, "10"*k+"1"))

    def test_invalid(self):
        for age in (-1, 5, 15):
            with self.assertRaises(ValueError):
                decode(age)
