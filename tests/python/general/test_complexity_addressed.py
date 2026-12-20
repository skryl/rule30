from itertools import product
from unittest import TestCase, skipUnless

from research.general.complexity import addressed as addr
from research.general.orbits.orbits import EXE


class AddressedTest(TestCase):
    def test_gate_products(self):
        for a, b in product(range(2), repeat=2):
            truth = {"NAND": 1-a*b, "NOR": 1-(a | b), "AND": a*b, "OR": a | b}
            for name, out in truth.items():
                level = [(name, 0, 1)]*2
                table = addr.high([a, b], [level], 0)
                self.assertEqual(table.bases, (13, 3))
                self.assertEqual(table.stream_check(), out)
                self.assertEqual(table.dynamic_check(), out)

    def test_sharing(self):
        levels = [[("AND", 0, 1), ("OR", 0, 1)], [("NAND", 0, 0), ("OR", 1, 1)],
                  [("AND", 0, 1), ("NOR", 0, 1)]]
        for a, b in product(range(2), repeat=2):
            table = addr.high([a, b], levels, 0)
            self.assertEqual(table.dynamic_check(), a ^ b)
            self.assertEqual(table.stream_check(), a ^ b)

        # This instance is much too big to materialize.
        deep = addr.high([1], [[("NAND", 0, 0)]]*101, 0)
        self.assertEqual(deep.size, 3*13**101)
        self.assertEqual(deep.dynamic_check(), 0)

    def test_quantifiers(self):
        # Every assignment for x has a matching y. One y cannot match both x values.
        formula = "(x & y) | (~x & ~y)"
        for prefix, truth in [([("all", "x"), ("exists", "y")], 1),
                              ([("exists", "y"), ("all", "x")], 0)]:
            low = addr.low(formula, prefix)
            self.assertEqual(low.bases, (13, 13, 439))
            self.assertEqual(low.stream_check(), truth)
            self.assertRaises(ValueError, low.dynamic_check)
        for compact in [True, False]:
            for expr, prefix, truth in [
                    ("0", [], 0), ("1", [], 1), ("x", [], 0), ("~x", [], 1),
                    ("x", [("exists", "x")], 1), ("x", [("all", "x")], 0),
                    ("~x", [("all", "y")], 1), ("x", [("exists", "x"), ("all", "x")], 0)]:
                self.assertEqual(addr.low(expr, prefix, compact).stream_check(), truth)

    def test_illegal(self):
        self.assertRaises(ValueError, addr.Tables, True, 0, "I", (((0, 1),),))
        self.assertRaises(ValueError, addr.high, [1], [[("NOR", 0, 1)]], 0)
        self.assertRaises(IndexError, addr.low("1", []).at, -1)

    @skipUnless(EXE.is_file(), "build orbit_fast for raw cells")
    def test_physical(self):
        for expr, expected in (("0", 0), ("1", 1)):
            # Include an actual quantifier layer even for the constant-zero matrix.
            q = addr.low(expr, [("exists", "x")] if expr == "0" else [], compact=True)
            self.assertEqual(q.predict()[1], expected)
