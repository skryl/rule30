"""Carry detection, physical writes, closed returns and diagnostic reversals."""

from itertools import product
import unittest

from research.general.orbits.orbits import sample
from research.quad.wave import quad_wave as m


class WaveTests(unittest.TestCase):
    def test_wall(self):
        row = m.machine(1, '001', '10111000101111')
        for i in range(-120, row.start):
            self.assertEqual(row[i], (3166 >> (i % 17)) & 1)
        self.assertEqual([row[i] for i in range(-1, -5, -1)], [1, 1, 0, 1])
        for i in range(70):
            self.assertEqual(row[i], (0x4516f2 >> i) & 1)

    def test_load(self):
        row = m.seed('1100', '110111001011')
        for j, t in ((-1, 200), (-9, 2), (-33, 100), (-815, m.delay(-815))):
            for header in ('0000', '0101', '1111'):
                patched = m.load(row, j, t, header)
                for i in range(-860, 60):
                    if not j-3 <= i <= j:
                        self.assertEqual(row[i], patched[i])
                self.assertEqual(sample(patched, [(t, t+j-3, 4)])[1], [header[::-1]])

    def test_gates(self):
        for i, j in product(range(16), (-1, -804)):
            for flip in (None, 'b', 'a'):
                m.gate(f'{i:04b}', j, flip=flip)

    def test_controller(self):
        for a, v in product((0, 1), range(8)):
            data = f'{v:03b}'
            trace = m.replay(a, data)[1]
            self.assertEqual(trace[:2], [(t-8192, *state) for t, *state in trace[2:]])
            for _, j, d, e, p, q, _ in trace:
                self.assertEqual((j, d ^ p, e ^ q), (-6+2*a, a, 1-a))
            self.assertEqual(trace[0][3] ^ trace[1][3], a)

    def test_redirect(self):
        for a, v in product((0, 1), range(8)):
            data = f'{v:03b}'
            expected = m.replay(1-a, data, 1)[1]
            self.assertEqual(m.replay(a, data, 1, flip='selector')[1], expected)
            before = m.replay(a, data, 1)[1][0]
            after = m.replay(a, data, 1, flip='undo')[1][0]
            self.assertEqual(before[:-1], after[:-1])
            self.assertNotEqual(before[-1], after[-1])

    def test_taps(self):
        for a, j in ((1, [-1, -4, -6, -8, -13, -15, -16]), (0, [-1, -6, -9, -11, -12, -20, -21])):
            self.assertEqual(m.taps(m.machine(a, '010'), len(j))[1], j)

    def test_reference(self):
        self.assertEqual(m.replay(0, '100', 1, 'python')[1], m.replay(0, '100', 1)[1])
        m.gate('0100', -784, 'python', 'a')
        m.gate('1010', -1, 'python')

    def test_input_errors(self):
        with self.assertRaises(ValueError):
            m.gate('1111', -40)
        with self.assertRaises(ValueError):
            m.replay(0, '1010')
        with self.assertRaises(ValueError):
            m.machine(2, '001')
        with self.assertRaises(ValueError):
            m.taps(m.seed('1100'), 0)


if __name__ == '__main__':
    unittest.main()
