from itertools import product
from unittest import TestCase

from research.compass_bell.ternary.compass_bell_aperture_ternary import BASES, encode, replay


class TestBellApertureTernary(TestCase):
    def test_all_truth_tables(self):
        self.assertEqual(len(BASES), 256)
        for g in range(256):
            for x, y, z in product(range(2), repeat=3):
                t = replay(0, x, y, z, "python", gate=g)
                bit = (g >> (x+2*y+4*z)) & 1
                self.assertEqual(t.first, 359 if bit else None)

    def test_every_turn(self):
        for g in (None, 0x18, 0x96, 0xe8):
            for x, y, z in product(range(2), repeat=3):
                t = replay(3, x, y, z, "python", gate=g)
                for j in range(t.turns):
                    u = replay(3, x, y, z, "python", gate=g, change=j)
                    self.assertEqual(u.answer, 1-t.answer)
                    self.assertEqual(u.first, None if t.first else 719)

    def test_common_layout(self):
        n = 1
        rows = [encode(n, 0, 0, 0, gate=g) for g in range(256)]
        offset = 1+12*(4*n+9)
        for g, base in enumerate(rows):
            self.assertLess(BASES[g], 2**33)
            self.assertEqual((base.start, base.left, base.right),
                             (rows[0].start, rows[0].left, rows[0].right))
            site = offset - base.start
            self.assertEqual(base.data[:site], rows[0].data[:site])
            cells = list(base.data.ljust(site+33, "0"))
            for k in (1, 17, 18):
                self.assertEqual(cells[site+k], "0")
                cells[site+k] = "1"
            literal = encode(n, 1, 1, 1, gate=g)
            self.assertEqual(literal.data.ljust(site+33, "0"), "".join(cells))

    def test_full_cone(self):
        for g in (None, 0x18, 0x5a):
            for j in (None, 0, 2):
                t = replay(4, 1, 1, 0, gate=g, change=j)
                self.assertEqual(replay(4, 1, 1, 0, gate=g, change=j, full=True), t)

    def test_reject(self):
        with self.assertRaises(ValueError):
            encode(-1, 0, 0, 0)
        with self.assertRaises(ValueError):
            replay(0, 1, 0, 0, gate=256)
        with self.assertRaises(ValueError):
            replay(0, 1, 0, 0, gate=0x96, change=0)

    def test_fixed_projection(self):
        for j in range(3):
            for phase in range(4):
                edits = set()
                for gate in (0x18, 0x96, 0xe8):
                    for x, y, z in product(range(2), repeat=3):
                        t = replay(4, x, y, z, "python", gate=gate, project=(j, phase))
                        bit = (1-x, 0, x, 1)[phase]
                        self.assertEqual(t.first, 839 if bit else None)
                        edits.add(t.edited)
                step = 4*j+phase
                self.assertEqual(edits, {(270+30*step, 18+12*(16-step))})

    def test_bad_project(self):
        for p in ((-1, 0), (0, 4), (1, 1)):
            with self.assertRaises(ValueError):
                replay(2, 1, 0, 1, gate=0x96, project=p)
        with self.assertRaises(ValueError):
            replay(4, 1, 0, 1, gate=0x96, change=0, project=(1, 0))
