from itertools import product
from unittest import TestCase

from research.compass_bell.reuse.compass_bell_aperture_reuse import encode, replay
from research.general.orbits.orbits import sample


class TestBellApertureReuse(TestCase):
    def test_all_gates(self):
        for x, y, z in product(range(2), repeat=3):
            for change in ("", "a", "b", "ab", "x"):
                result = replay(2, x, y, z, "python", change=change)
                a = x ^ y ^ int("a" in change)
                b = 1 ^ x ^ z ^ int("b" in change) ^ int(change == "x")
                self.assertEqual(result.stage_one, (a, x ^ int(change == "x")))
                self.assertEqual(result.stage_two, b)
                expected = (x == y and (not x or z)) if change == "x" else not (a or b)
                self.assertEqual(result.first, 241 if expected else None)

    def test_literal_input(self):
        n = 4
        o = 25+24*n
        base = encode(n, 0, 0, 0)
        for x, y, z in product(range(2), repeat=3):
            row = encode(n, x, y, z)
            cells = list(base.data)
            for site, bit in ((o+19, x), (o+13, y), (o+21, z)):
                cells[site-base.start] = str(bit)
            self.assertEqual(row.data, "".join(cells))
            self.assertEqual((row.start, row.left, row.right),
                             (base.start, base.left, base.right))

    def test_independent_cone(self):
        n = 7
        o = 25+24*n
        for xyz in ((1, 1, 0), (1, 1, 1), (0, 0, 1), (0, 1, 1)):
            row = encode(n, *xyz)
            for change, flip in (("", None), ("a", (3, o+16)),
                                 ("b", (6, o+21)), ("x", (3, o+18))):
                report = replay(n, *xyz, change=change)
                _, raw = sample(row, [(t, 0, 2) for t in range(report.through+1)], flip=flip)
                self.assertEqual(report.first, raw.index("01") if "01" in raw else None)

    def test_reject(self):
        with self.assertRaises(ValueError):
            encode(-1, 0, 0, 0)
        with self.assertRaises(ValueError):
            replay(0, 0, 0, 1, change="ax")
