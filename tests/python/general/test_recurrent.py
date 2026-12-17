from itertools import product
import unittest

from research.general.recurrent import recurrent as rc


class RecurrentTests(unittest.TestCase):
    def test_raw_sites(self):
        base = rc.start(0, 0, 0)
        self.assertEqual((len(base.left), len(base.right)), (12238, 1))
        self.assertEqual(base.start, -272)
        for bits in product((0, 1), repeat=3):
            row = rc.start(*bits)
            self.assertEqual(tuple(row[j] for j in rc.TAPS), bits)
            self.assertEqual(row.left, base.left)
            self.assertEqual(row.right, base.right)
            for i in range(-272, 256):
                if i not in rc.TAPS:
                    self.assertEqual(row[i], base[i])

    def test_cone(self):
        row = rc.start(1, 0, 1)
        visits = list(rc.replay(row, 8))
        lo, hi = visits[-1].site-10, visits[0].site+2
        for t, line in enumerate(row.cone(lo, hi, visits[-1].tick+3)):
            if t < 523:
                continue
            k, dt = divmod(t-523, 13)
            v = visits[k]
            i = v.site-lo
            if dt == 0:
                self.assertEqual(v.inputs, line[i:i+3])
                self.assertEqual(v.register[:2], (line[i-10], line[i-4]))
            elif dt == 1:
                self.assertEqual(v.gate, line[i+1])
            elif dt == 3:
                self.assertEqual(v.stored, line[i+2])

    def test_orbit(self):
        for u, v, w in product((0, 1), repeat=3):
            visits = list(rc.replay(rc.start(u, v, w), 72))
            self.assertEqual(visits[0].register, (u, v, 1-w))
            self.assertEqual(len({z.inputs for z in visits[:8]}), 8)
            for k, z in enumerate(visits[:-8]):
                a, b, c = z.inputs
                i, j, d = z.register
                self.assertEqual(z.gate, a ^ (b | c))
                self.assertEqual(z.gate, i if d else 1-j)
                self.assertEqual(z.stored, d)
                self.assertEqual(visits[k+1].inputs, (b, 1-c, 1-z.gate))
                self.assertEqual(visits[k+1].register, (1-i, j ^ i, d ^ (i & j)))
                self.assertEqual(visits[k+2].inputs[1], z.gate)
                self.assertEqual(visits[k+3].inputs[0], z.gate)
                self.assertEqual(visits[k+8].packet, z.packet)

    def test_write(self):
        for w, operand in product((0, 1), repeat=2):
            row = rc.start(0, 0, w)
            ref = list(rc.replay(row, 88))
            for k in (0, 4, 40):
                alt = list(rc.replay(row, len(ref), k, operand))
                self.assertEqual(ref[:k], alt[:k])
                self.assertEqual(alt[k].gate, 1-ref[k].gate)
                self.assertEqual(alt[k+3].inputs, (1-ref[k].gate, 1, 1))
                self.assertNotEqual(alt[k+3].gate, ref[k+3].gate)
                for n in range(k+1, len(ref)):
                    i, j, d = ref[n].register
                    self.assertEqual(alt[n].register, (i, j, 1-d))
                    phase = ref[(n+4) % 8]
                    self.assertEqual(alt[n].inputs, phase.inputs)
                    if n >= k+20:
                        self.assertEqual(alt[n].packet, phase.packet)


if __name__ == "__main__":
    unittest.main()
