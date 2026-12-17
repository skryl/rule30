"""Raw periodic guard samples on the full unedited Rule 30 light cone."""

from itertools import product
import unittest

from research.quad.guard import quad_guard as g
from research.general.orbits.orbits import EXE


class GuardTests(unittest.TestCase):
    def test_phase(self):
        self.assertEqual(len(g.background()), 426236)
        x, y = g.seed('ZID'), g.seed('ZDD')
        self.assertEqual(x.left, y.left)
        self.assertEqual(x.data[:g.WIDTH], y.data[:g.WIDTH])
        self.assertEqual(x.data[2*g.WIDTH:], y.data[2*g.WIDTH:])
        u = g.seed('I'*23).data[:-42]
        v = g.seed('D'*23).data[:-42]
        self.assertEqual(g.seed('I'*46+'D'*23).data[:-42], v+u+u)
        a = g.seed('')
        for i in range(-960000, -3*g.WIDTH, 157):
            self.assertEqual(a[i], x[i])
        self.assertEqual(x.right, '0')

    @unittest.skipUnless(EXE.is_file(), 'native orbit runner required for batch')
    def test_all_pairs(self):
        for ops in product('IDZ.', repeat=2):
            word = ''.join(ops)
            with self.subTest(word=word):
                self.assertEqual(g.replay(word)[1], g.expected(word))

    def test_compare(self):
        for n, m in ((0, 0), (0, 3), (1, 1), (2, 1), (3, 4)):
            self.assertEqual(g.replay(n*'I'+m*'D')[1], 2*n if m > n else None)
        self.assertEqual(g.replay('IID.ZD.Z')[1], 7)

    def test_redirect(self):
        for n in (0, 2):
            for b in (0, 1):
                w = ('ID' if b else 'II')+n*'I'+(n+1)*'D'
                self.assertEqual(g.replay(w)[1], 2*n+2 if b else None)
                self.assertEqual(g.replay(w, flip=True)[1], None if b else 2*n+2)

    def test_reference(self):
        self.assertEqual(g.replay('Z', 'python', extra=0)[1], 0)
        self.assertIsNone(g.replay('I', 'python', extra=0)[1])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            g.seed('DI?')
        with self.assertRaises(ValueError):
            g.detector('', 0)
        with self.assertRaises(ValueError):
            g.replay('DD', flip=True)
        with self.assertRaises(ValueError):
            g.replay('D', extra=-1)
