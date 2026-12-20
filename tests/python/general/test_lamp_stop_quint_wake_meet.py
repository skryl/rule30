"""Exact orbit checks. No guessed output is written into any initial row."""

from itertools import product
import unittest

from research.general.lamp_stop import quint_wake_meet as meet
from research.general.orbits.orbits import EXE, cone, first, sample
from research.hidden_tile.restart.hidden_tile_restart import PIN


class Compiler(unittest.TestCase):
    def test_normalization(self):
        for f, g, b, c in product(range(16), range(16), range(2), range(2)):
            u, v = meet.opcodes(f, g)
            self.assertNotEqual(v, 9)
            self.assertEqual(meet.truth(v, b, meet.truth(u, b, c)),
                             meet.truth(g, b, meet.truth(f, b, c)))

    def test_layout(self):
        with self.assertRaises(ValueError):
            meet.layout(18)
        self.assertEqual(meet.layout(), meet.Geometry(10440, 59940, 63420, 190260))
        with self.assertRaises(ValueError):
            meet.opcodes(0, 16)


@unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
class Receiver(unittest.TestCase):
    def test_two_literal_inputs(self):
        j = meet.layout().pin
        row = meet.cpu(6, 8, 0, 0)
        for b, c in product(range(2), repeat=2):
            initial = meet.cpu(6, 8, b, c)
            self.assertEqual(initial.start, row.start)
            self.assertEqual(initial.left, row.left)
            self.assertEqual(initial.right, row.right)
            self.assertEqual(len(initial.data), len(row.data))
            a = j+9-row.start
            d = j+20-row.start
            self.assertEqual(initial.data, row.data[:a]+str(b)+row.data[a+1:d]+str(c)+row.data[d+1:])

    def test_stationary_decision(self):
        for f, g, b, c, m in [(6, 8, 1, 0, 19), (6, 8, 1, 1, 19),
                              (10, 9, 1, 1, 19), (10, 9, 1, 0, 19),
                              (3, 6, 0, 1, 21), (0, 15, 1, 1, 20)]:
            t = meet.layout(m).arrival
            bit = meet.truth(g, b, meet.truth(f, b, c))
            row = meet.cpu(f, g, b, c, m)
            self.assertEqual(meet.scan(row, t)[1], t+182 if bit else None)

    def test_visible_transfer(self):
        geo = meet.layout()
        for c in (0, 1):
            row = meet.program(6, 8, 1, c)
            self.assertEqual(first(row, "101", geo.arrival+6, site=0, vertical=True)[1],
                             geo.arrival+6)
            digits = sample(row, [(6840, geo.pin-2280+75, 1),
                                   (geo.contact, geo.anchor+75, 1),
                                   (geo.arrival+6, 64, 1)])[1]
            self.assertEqual(digits, [str(1-c)]*3)

    def test_addition_and_common_panel(self):
        west = None
        for a, b, carry in [("1011", "0111", 0), ("0000", "0000", 1),
                            ("0101", "1010", 1), ("0101", "1010", 0)]:
            row, arrival, windows = meet.panel(a, b, carry)
            self.assertEqual(arrival, 149940)
            left = cone(row, row.start, 1)
            if west is None:
                west = left
            self.assertEqual(west, left)
            expected = int(a, 2)+int(b, 2)+carry
            self.assertEqual("".join(reversed(sample(row, windows)[1])), f"{expected:05b}")
            self.assertEqual(meet.scan(row, arrival)[1], arrival+182 if expected >= 16 else None)
