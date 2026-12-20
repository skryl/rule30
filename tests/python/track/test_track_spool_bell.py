from itertools import product
import unittest

from research.track.spool.bell import last_cone, separated


def words(n):
    return ("".join(w) for w in product("01", repeat=n))


class BellTest(unittest.TestCase):
    def test_vertical_signal_and_edit(self):
        for n in range(1, 7):
            for w in words(n):
                r = last_cone(w, "python")
                self.assertEqual(r.parity, w.count("0") % 2)
                self.assertEqual(r.ordinary, "00" if "0" in w else "01")
                self.assertEqual(r.changed, "01" if "0" in w else "00")
                self.assertEqual("000" in r.spatial, "0" in w)

    def test_literal_and_compressed(self):
        for k in range(10):
            w = "10"*k+"111"
            a = last_cone(w)
            b = last_cone(w, literal=True)
            c = last_cone(w, "python", literal=True)
            self.assertEqual(a, b)
            self.assertEqual(a.ordinary, c.ordinary)
            self.assertEqual(a.changed, c.changed)
            self.assertEqual(a.spatial, c.spatial)

    def test_separated_outputs(self):
        for w in words(5):
            for d in (0, 1, 2):
                rows, (_, p) = separated(w, d)
                self.assertEqual(p, 4*(w.count("0") % 2 == 0))
                q = 1
                for b, row in zip(map(int, w), rows):
                    after = q ^ (1-b)
                    self.assertEqual(tuple(map(int, row)),
                                     (q, after, (1-q)*(1-b), (1-q)*b, q*b))
                    q = after

    def test_inputs(self):
        for w in ("", "120"):
            with self.assertRaises(ValueError):
                last_cone(w)
        with self.assertRaises(ValueError):
            separated("110", -1)
