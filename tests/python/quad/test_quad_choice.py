"""Timing choices and restored pairs on literal Rule 30 light cones."""

from itertools import product
import unittest

from research.quad.choice import quad_choice as m


class ChoiceTests(unittest.TestCase):
    def test_seed(self):
        row = m.initial((), 0, '00')
        self.assertEqual(len(row.left), 639354)
        for d in m.PATHS:
            r = m.initial((d, '01'), 0, '11')
            self.assertEqual(r[-65], 1)
            self.assertEqual(r[-18], 1)
            for i in range(-31000, -6513-2*m.STRIDE, 43):
                self.assertEqual(row[i], r[i])
            for i in range(-6513, 43):
                self.assertEqual(row[i] ^ r[i], int(i in (-65, -18)))

    def test_rates(self):
        for q, a, b in product((0, 1), repeat=3):
            v = (a, b)[q]
            _, launches = m.replay((), q, f'{a}{b}', 6)
            self.assertEqual(launches[::3], [(4974+46*v+i*(21356-46*v), 1-v)
                                             for i in range(3)])
            self.assertEqual([p for _, p in launches], [1-v, v, v, 1-v, v, v, 1-v])

    def test_undo(self):
        for q in (0, 1):
            normal = m.replay((), q, '10', 6)[1]
            for tag in ('a', 'b', 'undo', 'write'):
                later = m.replay((), q, '10', 6, edit=(2, tag))[1]
                altered = tag in ('undo', 'write', 'ab'[q])
                self.assertEqual(later[:3], normal[:3])
                self.assertEqual(later[3], (normal[3][0]+(2*q-1)*46*altered, q ^ altered))
                self.assertEqual([b for _, b in later[3:]], [b ^ altered for _, b in normal[3:]])
                self.assertEqual(later[6][0]-later[3][0], 21310+46*(q ^ altered))

    def test_positive(self):
        program = ('00', '00', '01', '10', '11')
        for p in (0, 1):
            _, seq = m.replay(program, 1, '10', 5, edit=(2, f'early{p}'))
            self.assertEqual(seq[2], (4974+2*m.TICKS+92, 0))
            self.assertEqual(seq[3], (4974+3*m.TICKS+46*(1-p), p))
            self.assertEqual([q for _, q in seq], [1, 0, 0, p, 1-p, 1])

    def test_reference(self):
        self.assertEqual(m.replay(('11',), 0, '01', 1, 'python')[1],
                         [(4974, 1), (12062, 1)])

    def test_input_errors(self):
        with self.assertRaises(ValueError):
            m.initial(('01', '110'), 0, '10')
        with self.assertRaises(ValueError):
            m.replay((), 0, '00', 2, edit=(0, 'early0'))
        with self.assertRaises(ValueError):
            m.replay((), 1, '00', 2, edit=(2, 'a'))


if __name__ == '__main__':
    unittest.main()
