from itertools import product
import unittest

from research.general.polynomials import polynomial as poly
from research.general.weighted.weighted import reference


class Polynomial(unittest.TestCase):
    def test_effects(self):
        exprs = [
            ("1", lambda x, y: 1),
            ("-x", lambda x, y: -x),
            ("x*y-1", lambda x, y: x*y-1),
            ("(x+1)*(x-y)*y", lambda x, y: (x+1)*(x-y)*y),
            ("x*x+y*y-1", lambda x, y: x*x+y*y-1),
        ]
        for src, spec in exprs:
            expr = poly.parse(src)
            for x, y in product(("", "-.", "++", "+-", "+", "-"), repeat=2):
                args = {"x": x, "y": y}
                u = expr.program(args)
                self.assertEqual(len(u), expr.cost({k: len(w) for k, w in args.items()}))
                z = spec(*(s.count("+")-s.count("-") for s in (x, y)))
                for q, d in enumerate((0, z, -z)):
                    self.assertEqual(reference(u, q), (q, d))

    def test_origin(self):
        expr = poly.parse("x*y-z")
        for z in ("-", "+", "."):
            row = poly.replay(expr, {"x": "+", "y": "-", "z": z})
            self.assertEqual((row["cells"], row["tick"], row["site"]), (444645, 294564, 0))
            self.assertEqual(row["zero"], z == "-")
            self.assertEqual(int(row["raw"][8]), row["bit"])

    def test_simple(self):
        for w in ("", ".", "-", "+"):
            self.assertEqual(poly.replay(poly.parse("x"), {"x": w}, right="01")["zero"],
                             w in ("", "."))

    def test_bad_input(self):
        for source in ("int(x)", "x[0]", "x/y", "x if y else z", "True", "x**y"):
            with self.assertRaises(ValueError):
                poly.parse(source)
        with self.assertRaises(ValueError):
            poly.parse("x").program({"x": "++?"})
