"""Independent exact-cone checks for the eight-tick command and archive."""

from itertools import product
import unittest

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.quad.amp import quad_amp as amp


class AmpTests(unittest.TestCase):
    def test_fixed_wall(self):
        for program in ('', '111', '110010011001111'):
            row = amp.initial(1, program)
            self.assertEqual(row.start, -506-414*len(amp.words(program)))
            self.assertEqual([row[i] for i in range(4)], [1, 1, 0, 0])
            for i in range(row.start-156, row.start):
                self.assertEqual(row[i], (amp.TILE >> (i % 46)) & 1)

    def test_complete_cones(self):
        # Pack all the local cases side by side, with disjoint cones.
        cases = list(product(range(8), amp.MARKERS, range(4)))
        blocks = []
        for op, marker, high in cases:
            packet = amp.packet(f'{op:03b}')
            blocks.append(f'{(high << 21 | marker << 16 | packet << 2 | 3):032b}'[::-1])
        windows = [(2, 32*i+2, 19) for i in range(len(cases))]
        _, middle = sample(Row(''.join(blocks)), windows)
        for bits, (op, marker, _) in zip(middle, cases):
            q = marker & 1
            self.assertEqual((int(bits[14]), int(bits[12])),
                             (op >> 2 ^ (1-q), op >> 1 & 1 ^ q))

        # All four simultaneous post-write substitutions.
        low = {}
        for u, v in product((0, 1), repeat=2):
            edited = []
            for bits in middle:
                b = list(bits)
                for i, flip in ((14, u), (12, v)):
                    b[i] = str(int(b[i]) ^ flip)
                edited.append(''.join(b))
            _, next_bits = sample(Row(''.join(edited)),
                                  [(6, 19*i+6, 7) for i in range(len(cases))])
            for source, dest, (op, _, _) in zip(edited, next_bits, cases):
                self.assertIn(int(dest[2:][::-1], 2), amp.MARKERS)
                self.assertEqual(int(dest[2]), int(source[12]) ^ (op & 1))
                self.assertEqual(low.setdefault(op & 5, dest[:2]), dest[:2])

    def test_program(self):
        program = ''.join(f'{k:03b}' for k in range(8))
        for q in (0, 1):
            rows = amp.replay(q, program, 56)[1]
            self.assertEqual([r[2] for r in rows[8:]], [q, q ^ 1]*24)
            self.assertEqual(amp.replay(q, program, 56, 'python')[1], rows)

    def test_seed_locality(self):
        for q, d, z in product((0, 1), repeat=3):
            a = amp.initial(q, f'{d}0{z}100101110')
            b = amp.initial(q, f'{d}1{z}100101110')
            changed = [j for j in range(a.start, 10) if a[j] != b[j]]
            self.assertEqual(changed, [-7, -5, -4] if d else [-4])

    def test_propagate(self):
        program = '010110001101'
        normal = amp.replay(1, program, 24)[1]
        for i in (0, 1, 3, 9):
            changed = amp.replay(1, program, 24, flip=(i, 'E'))[1]
            self.assertEqual([r[2] for r in changed[i+1:]], [1-r[2] for r in normal[i+1:]])
            self.assertNotEqual(changed[i][4], normal[i][4])
            other = amp.replay(1, program, 24, flip=(i, 'D'))[1]
            self.assertEqual(other[i+1:], normal[i+1:])
            self.assertNotEqual(other[i][3], normal[i][3])

    def test_second_epoch(self):
        ordinary, changed, other = (
            amp.archive(1, '010110001', change=f)[1] for f in (None, 'E', 'D'))
        for first, old, new in (ordinary, changed, other):
            self.assertEqual((first[1], old[1], new[1]), (0, 65536, 65536))
            self.assertEqual(first[2:], old[2:])
        self.assertNotEqual(ordinary[2][2], changed[2][2])
        self.assertEqual(ordinary[2], other[2])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            amp.initial(2, '000')
        with self.assertRaises(ValueError):
            amp.replay(1, '11', 3)
        with self.assertRaises(ValueError):
            amp.replay(1, '', 3, flip=(4, 'D'))
        with self.assertRaises(ValueError):
            amp.replay(0, '', 1, flip=(0, 'X'))


if __name__ == '__main__':
    unittest.main()
