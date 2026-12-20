"""Closure of period-34 instructions and the resulting nonlinear timing."""

from itertools import product
from random import Random
import unittest

from research import REPO_ROOT
from research.general.orbits.orbits import EXE
from research.hidden_tile.follow.hidden_tile_follow_phase import (
    CODE, crossings, install, lean, terminal,
)


class PhaseProduct(unittest.TestCase):
    def test_certificates(self):
        self.assertEqual(lean(), (REPO_ROOT/"Rule30/HiddenFollowPhaseCheck.lean").read_text())

    def test_all_words(self):
        for n in range(3):
            for bits in product("01", repeat=2*n):
                a, b = "".join(bits[:n]), "".join(bits[n:])
                count = sum(u == v == "1" for u, v in zip(a, b))
                expected = 4342*n-34*count, CODE["low"][1]
                self.assertEqual(terminal(a, b, "packed")[1:], expected)
                self.assertEqual(terminal(a, b)[1:], expected)

    def test_independent_slots(self):
        length = 18
        z = "0"*length
        ref = install(z, z)
        for i in range(length):
            u = z[:i]+"1"+z[i+1:]
            for k, (a, b) in enumerate(((u, z), (z, u))):
                row = install(a, b)
                self.assertEqual((row.start, len(row.data)), (ref.start, len(ref.data)))
                end = -5736*i-2031*k
                self.assertNotEqual(row[end-360], ref[end-360])
                self.assertEqual(row.data[:end-2031-row.start], ref.data[:end-2031-row.start])
                self.assertEqual(row.data[end-row.start:], ref.data[end-row.start:])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_all_transitions_and_free_exteriors(self):
        rng = Random(702)
        a, b = ("".join(rng.choices("01", k=12)) for _ in range(2))
        rows = crossings(a, b, left="110100", right="01011")
        self.assertEqual(len(rows), 6*len(a))
        self.assertEqual({s for _, _, s in rows}, {"low", "base", "high"})
        expected = 4342*len(a)-34*(int(a, 2) & int(b, 2)).bit_count()
        self.assertEqual(rows[-1], (expected, expected-5736*len(a), "low"))
        self.assertEqual(terminal(a, b, left="110100", right="01011")[1:],
                         (expected, CODE["low"][1]))


if __name__ == "__main__":
    unittest.main()
