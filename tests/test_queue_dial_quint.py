import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.queue_dial.quint.queue_dial_quint import addresses, medium, replay, window


class Quint(unittest.TestCase):
    def test_affine(self):
        for size in (2, 10, 42):
            for j in range(19):
                for i, (a, b) in enumerate(addresses(size, j)):
                    self.assertEqual(a, 5*j+2+i)
                    self.assertEqual(b, 5*(size+3*j+i))
                    self.assertLess(a, b)
                    self.assertEqual(window(b)[0]-window(a)[0],
                                     234*(5*size+10*j+4*i-2))
        with self.assertRaises(ValueError):
            addresses(3, 0)

    def test_same_west(self):
        self.assertTrue(medium(4).endswith(medium(3)))
        self.assertEqual(len(medium(4)), 342*4)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "large native cones")
    def test_independent_edits(self):
        for a, b, j in product(range(2), repeat=3):
            x, y = (a, b) if not j else (b, a)
            expected = tuple(f"{x^u}{y^v}{x^u}" for u, v in
                             ((0, 0), (1, 0), (0, 1), (1, 0), (1, 1)))
            self.assertEqual(replay(10, j, a, b)[1:], expected)
