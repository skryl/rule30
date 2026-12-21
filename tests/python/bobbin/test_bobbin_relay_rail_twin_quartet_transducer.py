from itertools import product
from unittest import TestCase, skipUnless

from research.bobbin.relay.bobbin_relay_rail_twin_quartet_transducer import (
    CORNERS, SPAN, controls, initial, observe, parse, record, solutions,
)
from research.bobbin.relay.bobbin_relay_rail_twin_quartet_binary import ACTIONS
from research.general.orbits.orbits import EXE


def apply(contacts, x, y, j):
    for symbol in contacts.translate(str.maketrans("XY", f"{x}{y}")):
        j = "ABCD".index(ACTIONS[int(symbol)][j])
    return j


def step(rule, x, y, j):
    n = 0
    for contacts, fold in controls(rule):
        j = apply(contacts, x, y, j)
        n += int(j == 3 and fold.startswith("C"))
        j = min(2, j)
    return j+3*n


RULE = parse("301442045132")


class TransducerTest(TestCase):
    def test_corners(self):
        for perm, *codes in CORNERS:
            for p, code in enumerate(codes):
                self.assertEqual(len(code), 12)
                for x, y, j in product(range(2), range(2), range(4)):
                    self.assertEqual(apply(code, x, y, j), perm[j] if p == x+2*y else j)

    def test_all_entries(self):
        self.assertEqual(set(solutions()), set(product(range(6), repeat=3)))
        for entry in solutions():
            rule = (RULE[0], RULE[1], entry, RULE[3])
            for j in range(3):
                self.assertEqual(step(rule, 0, 1, j), entry[j])
        for x, y, j in product(range(2), range(2), range(3)):
            self.assertEqual(step(RULE, x, y, j), RULE[x+2*y][j])

    def test_wires(self):
        lo, y, x, both = [int(record(RULE, a, b), 2) for a, b in product(range(2), repeat=2)]
        self.assertEqual(lo, x & y)
        self.assertEqual(both, x | y)
        self.assertNotEqual(x, lo)
        self.assertNotEqual(y, lo)
        self.assertEqual(len(initial(2, [(RULE, 1, 0)]).data), SPAN+1223)

    def test_exterior(self):
        common = tuple(map(int, "123"))
        data = record((common,)*4, 0, 0)
        for seed, x, y in product(range(3), range(2), range(2)):
            self.assertEqual(initial(seed, [(RULE, x, y)], common).left, data[::-1])

    @skipUnless(EXE.is_file(), "build orbit_fast for the physical transducer replay")
    def test_orbit(self):
        row = initial(1, [(RULE, 0, 1)])
        self.assertEqual(observe(row, 1)[1], [(0, "B"), (1, "B")])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            parse("412")
        with self.assertRaises(ValueError):
            initial(3, [])
        with self.assertRaises(ValueError):
            record(RULE, 2, 0)
