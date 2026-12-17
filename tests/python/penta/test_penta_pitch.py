from itertools import product
import unittest

from research.compass.four_signed.compass_four_signed import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.penta.pitch.penta_pitch import Pitch, raw, turns, column
from research.penta.triad.penta_triad import TRANSFER, pass_once, base, encode, visit


class PitchTest(unittest.TestCase):
    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build both fast runners")
    def test_return(self):
        for R in (6, 11):
            for q, b, t in product((False, True), repeat=3):
                self.assertEqual(len(turns(R, t)), 60*R)
                _, data, state = raw(R, q, b, t)
                self.assertEqual(state, q ^ (b and t))
                for r in (False, True):
                    self.assertEqual(data[column(r)::5], str(int(b and q == r))*(3*R))

    def test_masks(self):
        p = TRANSFER+(("incX", 3), ("decY", 0, 1))
        m = Pitch(p)
        for v, mask in m.mask.items():
            self.assertEqual(len(mask), len(set(mask)))
            self.assertTrue(all(0 <= k < 15*m.R and k % 5 in (2, 4) for k in mask))
            for q in (False, True):
                actual = [m.label[k % m.R] for k in mask if k % 5 == column(q)]
                expected = [t for t in visit(p, q, v)[1] if t is not None]
                self.assertEqual(actual, expected)


    def test_geometry(self):
        m = Pitch(TRANSFER)
        for x in range(4):
            q, word = False, base(encode(0, x, 0))
            N = len(word)*m.R
            for i, (w, carry, alarms, future) in enumerate(m.train(0, x, 0, 5*x+7)):
                self.assertEqual(w, word)
                q, word, hits = pass_once(TRANSFER, q, word)
                self.assertEqual(carry, q)
                self.assertEqual(len(alarms), len(hits))
                self.assertEqual(bool(alarms), i >= 5*x+4)
                self.assertEqual(tuple(sorted(set(future))), future)
                self.assertEqual(len(future), len(word))
                for j, a in zip(future, word):
                    self.assertEqual(m.label[j % m.R], a)
                    k = j-N
                    self.assertGreater(m.D*(k+N), k)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            turns(1, True)
        with self.assertRaises(ValueError):
            raw(6, 2, False, True)
