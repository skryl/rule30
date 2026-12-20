"""The age-dependent binary dispatcher and a balanced contraction."""
from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_subst as sub
from research.bobbin.logic_return.bobbin_logic_return_fold import drive


class TestSubstitution(TestCase):
    def test_weighted_scan(self):
        for n in range(5):
            for chars in product("01", repeat=n):
                w = "".join(chars)
                for k, p in product((0, 1, 2, 5, 7), range(5)):
                    h = "4" * (3*k+1) + "33"
                    next_p, y = sub.readout(k, w, p)
                    self.assertEqual(drive(h + str(p), w), (h + str(next_p), y))
                    self.assertEqual(len(y), w.count("0"))

    def test_packets(self):
        for branch, d in product(range(2), range(5)):
            w = sub.unpack(sub.PROFILES[branch][d])
            self.assertEqual(w.count("1") % 5, 0)
            self.assertEqual(w.count("0") % 5, 0)
            for k in (0, 1, 5, 6):
                h = sub.active(k)
                output = str(d) if k % 5 == branch else ""
                self.assertEqual(drive(h, w), (h, output))

    def test_programs(self):
        for f in (("", ""), ("01234", ""), ("", "43210"), ("3021", "434")):
            for k in (0, 1, 5, 6):
                self.assertEqual(sub.selected(f, k), f[k % 5])
        self.assertEqual(len(sub.block(("3021", "434"))), 1510)

    def test_balanced_inverse(self):
        for n in range(5):
            for chars in product("02", repeat=n):
                w = "".join(chars)
                for depth in range(4):
                    x = w
                    for _ in range(depth):
                        x = "".join("022" if d == "0" else "220" for d in x)
                    self.assertEqual(len(x), 3**depth * n)
                    if depth:
                        self.assertEqual(x.count("2"), 2*x.count("0"))
                    h = "04444444332" * depth
                    self.assertEqual(drive(h, x), (h, w))

    def test_reject(self):
        for f in (("5", ""), ("01",), ("", "0", "1")):
            with self.assertRaises(ValueError):
                sub.block(f)
        for k in (-1, 2, 3, 4):
            with self.assertRaises(ValueError):
                sub.selected(("", ""), k)
        for args in ((-1, "0"), (1, "2"), (0, "", 5)):
            with self.assertRaises(ValueError):
                sub.readout(*args)
