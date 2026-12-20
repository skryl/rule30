from itertools import product
from unittest import TestCase, skipUnless

from research.general.complexity import positive as p
from research.general.orbits.orbits import EXE
from research.two.barrington.two_barrington import CYCLES


class PositiveTest(TestCase):
    def test_all_conditional_cycles(self):
        relabel = [0, 1, 3, 2, 4]
        for row, cycle in zip(p.PATTERNS, CYCLES, strict=True):
            for j, word in enumerate(row):
                self.assertLessEqual(len(word), 7 if j == 2 else 12)
                for a, i in product(range(2), range(5)):
                    state = relabel[i]
                    for bit in word.replace("X", str(a)):
                        state = p.finger.UPDATE[int(bit)][state]
                    self.assertEqual(state, relabel[cycle[i] if a != j else i])

    def test_formula(self):
        for a, b, c in product(range(2), repeat=3):
            high = {k for k, x in zip("abc", [a, b, c]) if x}
            for expr, result in [("a", a), ("0", 0), ("1", 1), ("~a", 1-a),
                                 ("~(a&b)|(b&~c)", (1-(a & b)) | (b & (1-c))),
                                 ("(a&~b)|(~a&b)", a ^ b)]:
                self.assertEqual(p.compile_formula(expr).check(high), result)

    def test_only_unsigned(self):
        q = p.compile_formula("a|~b")
        empty = q.row(set())
        for k in "ab":
            other = q.row({k})
            sites = {i+empty.start for i, (a, b) in enumerate(zip(empty.data, other.data, strict=True))
                     if (a, b) == ("0", "1")}
            self.assertEqual(sites, {i for i, name in q.positions().items() if name == k})
            self.assertTrue(sites)
            self.assertTrue(all(a <= b for a, b in zip(empty.data, other.data, strict=True)))

    @skipUnless(EXE.is_file(), "build orbit_fast for raw prefix tests")
    def test_one_periodic_stream(self):
        for data in ("", "1", "001", "11010"):
            state = 2
            expected = "1"
            for bit in data.ljust(10, "0"):
                state = p.finger.UPDATE[int(bit)][state]
                expected += str(int(state == 2))
            self.assertEqual(p.prefixes(data, 10)[1], expected)

    @skipUnless(EXE.is_file(), "build orbit_fast to run the complete light cones")
    def test_raw_nand(self):
        q = p.compile_formula("~(a&b)")
        for bits in ("", "a", "b", "ab"):
            self.assertEqual(q.predict(set(bits))[1], int(bits != "ab"))
