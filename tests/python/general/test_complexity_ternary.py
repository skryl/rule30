from itertools import product
from unittest import TestCase, skipUnless

from research.general.complexity.succinct import Copies, Join, Lit, encode
from research.general.complexity.ternary import BLOCK, PINS, Stream, Visit, delayed, record
from research.general.orbits.orbits import EXE


class TernaryTest(TestCase):
    def test_pins(self):
        base = record((0, 0, 0))
        self.assertEqual(len(base), BLOCK)
        for digits in product(range(2), repeat=3):
            expected = list(base)
            for b, sites in zip(digits, PINS):
                for p in sites:
                    self.assertEqual(base[p], "0")
                    expected[p] = str(b)
            self.assertEqual("".join(expected), record(digits))

    def test_far(self):
        n = (1 << 181)+7
        a = Join(Copies(n, Lit("0")), Lit("1"))
        s = Stream((a, Copies(1 << 184, Lit("10")), Lit("")))
        self.assertEqual(len(s.code()), sum(len(encode(w)) for w in s.tables))
        for j in (n-1, n, n+1):
            digits = (int(j == n), 1-j % 2, 0)
            self.assertEqual(s.symbol(j), digits)
            for k, sites in enumerate(PINS):
                for p in sites:
                    self.assertEqual(s.at(-36-BLOCK*j-p), digits[k])
            self.assertEqual(s.at(-36-BLOCK*j), int(record(digits)[0]))
        self.assertEqual(delayed(1, 1, 0, n).symbol(n), (0, 1, 0))

    def test_expansion(self):
        for data in (("", "", ""), ("101", "010", "1")):
            s = Stream(tuple(map(Lit, data)))
            x = s.row()
            self.assertEqual(x.start, -35-BLOCK*max(map(len, data)))
            self.assertEqual((len(x.left), x.right), (BLOCK, "0"))
            for i in [*range(-55, 5), *range(x.start-10, x.start+10),
                      *(-36-j-BLOCK for a in PINS for j in a)]:
                self.assertEqual(x[i], s.at(i))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_carry_two(self):
        name, visits = Stream((Lit("11"),)*3).replay(4)
        self.assertIn(name, ("avx512", "avx2"))
        self.assertEqual(visits, [Visit(0, 1, 1), Visit(1, 0, 2),
                                  Visit(2, 0, 1), Visit(1, 1, 0)])

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_delayed(self):
        _, visits = delayed(1, 1, 1, 1).replay(3)
        self.assertEqual(visits, [Visit(0, 0, 1), Visit(1, 0, 1), Visit(1, 0, 1)])
        _, visits = delayed(1, 0, 1, 1).replay(3)
        self.assertEqual(visits[-1], Visit(0, 1, 0))
