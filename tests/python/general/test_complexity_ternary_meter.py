from itertools import product
from unittest import TestCase, skipUnless

from research.general.complexity.succinct import Copies, Join, Lit
from research.general.complexity.ternary_meter import BLOCK, SOURCES, Meter, State, record
from research.general.orbits.orbits import EXE


class TernaryMeterTest(TestCase):
    def test_record(self):
        base = record((0, 0, 0))
        self.assertEqual(len(base), BLOCK)
        for symbol in product(range(2), repeat=3):
            expected = list(base)
            for i, k in SOURCES.items():
                self.assertEqual(expected[i], "0")
                expected[i] = str(symbol[k])
            self.assertEqual(record(symbol), "".join(expected))

    def test_left_wall(self):
        s = Meter((Lit("101"), Lit("1001"), Lit("")))
        row = s.row()
        self.assertEqual(row.start, -35-4*BLOCK)
        self.assertEqual((len(row.left), row.right), (BLOCK, "0"))
        for i in [*range(-41, 4), *range(row.start-10, row.start+10),
                  *(-36-i-BLOCK*j for i in SOURCES for j in range(6))]:
            self.assertEqual(row[i], s.at(i))

    def test_far(self):
        n = 1 << 183
        s = Meter((Copies(n, Lit("1")), Join(Copies(n, Lit("0")), Lit("1")), Lit("")))
        for j in (n-1, n, n+1):
            for i, k in SOURCES.items():
                self.assertEqual(s.at(-36-i-BLOCK*j), (int(j < n), int(j == n), 0)[k])

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_live(self):
        backend, states, digits = Meter((Lit("11"),)*3).replay(4)
        self.assertIn(backend, ("avx512", "avx2"))
        self.assertEqual(states, [State(0, 0), State(0, 1), State(1, 2),
                                  State(1, 1), State(1, 0)])
        self.assertEqual(digits, [1, 0, 0, 1])
