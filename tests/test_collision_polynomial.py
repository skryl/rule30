import itertools
import os
import unittest

from research.collision.cutoff.collision_cutoff import due
from research.collision.polynomial.collision_polynomial import Term, counter_run, material, program, replay
from research.general.weighted.weighted import reference


class PolynomialTest(unittest.TestCase):
    def test_signed_terms(self):
        for n in range(7):
            for bits in itertools.product("01", repeat=n):
                for neg in (False, True):
                    t = Term(neg, "".join(bits))
                    commands = t.commands()
                    self.assertEqual(len(commands), 5*n+12)
                    self.assertEqual(reference(commands),
                                     (1, 0 if "0" in bits else (-5 if neg else 5)))

    def test_counts(self):
        for n in range(6):
            for bits in itertools.product("01", repeat=n):
                for split in range(n+1):
                    u, v = "".join(bits[:split]), "".join(bits[split:])
                    text = program(material(u, v))
                    x, y = u.count("1"), v.count("1")
                    self.assertEqual(len(text), 22*n*n)
                    self.assertEqual(reference(text), (1, 5*(x-y)**2))
                    last, _, _ = list(counter_run(x, y))[-1]
                    self.assertEqual(last, 4 if x == y else 3)

    def test_disjoint_copies(self):
        initial = program(material("00", "00"))
        seen = set()
        for u, v in (("10", "00"), ("01", "00"), ("00", "10"), ("00", "01")):
            edits = [(i, a, b) for i, (a, b) in enumerate(
                zip(initial, program(material(u, v)), strict=True)) if a != b]
            self.assertEqual(len(edits), 8)
            self.assertTrue(all(a == "M" and b == "A" for _, a, b in edits))
            self.assertTrue(seen.isdisjoint(edits))
            seen.update(edits)

    def test_empty(self):
        self.assertEqual(replay([], "python").alarm, 192)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            material("07", "")

    @unittest.skipUnless(os.getenv("COLLISION_POLYNOMIAL_FULL"), "native raw trajectories")
    def test_raw(self):
        for i, j in itertools.product("01", repeat=2):
            r = replay(material(i, j))
            self.assertEqual(r.alarm, due(216*88) if i == j else None)
        for u, v in (("10", "1"), ("11", "1")):
            r = replay(material(u, v))
            self.assertEqual(r.alarm, 248208 if u == "10" else None)
        a = replay([Term(True, ""), Term(False, "11")])
        b = replay([Term(True, ""), Term(False, "10")])
        self.assertEqual(a.alarm, 110400)
        self.assertIsNone(b.alarm)


if __name__ == "__main__":
    unittest.main()
