from itertools import product
from unittest import TestCase

from research.double.counter.double_counter import BASE, State


class Coordinates(TestCase):
    def test_enumeration(self):
        for k, mask in product(range(3), [BASE, 0, 0xffff]):
            modulus = 4 << k
            seen = set()
            for c in range(modulus):
                initial = State(0, 0, c, mask)
                state = initial
                for n in range(16*modulus):
                    u = state.residue(k)
                    self.assertEqual(u.coordinates(k), (c, n))
                    self.assertNotIn(u, seen)
                    seen.add(u)
                    state = state.advance()
                self.assertEqual(state.residue(k), initial)
            self.assertEqual(len(seen), 16*modulus**2)

    def test_signed(self):
        for k, a, mask in product((0, 1, 7, 256, 1024), range(16), (0, 0x64e5, 1, 0xfffe)):
            s = State(a, -(1 << 300)+a, 3**300-4*a, mask)
            c, n = s.coordinates(k)
            self.assertTrue(0 <= c < (4 << k))
            self.assertTrue(0 <= n < (64 << k))
            reached = State(0, 0, c, mask).at(n)
            self.assertEqual(reached.residue(k), s.residue(k))
            self.assertEqual(s.residue(k).coordinates(k), (c, n))
            self.assertEqual(s.advance().coordinates(k), (c, (n+1) % (64 << k)))

    def test_negative(self):
        with self.assertRaises(ValueError):
            State(1, 2, 3).coordinates(-1)
        with self.assertRaises(ValueError):
            State(1, 2, 3).residue(-1)
