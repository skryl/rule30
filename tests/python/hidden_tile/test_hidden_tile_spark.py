from itertools import product
from unittest import TestCase

from research.hidden_tile.spark import hidden_tile_spark as sp


class HiddenSparkTests(TestCase):
    def test_literal_inputs(self):
        for m in (0, 3, 50):
            word = "1"*m
            base = sp.install(0, 0, word)
            for a, b in product(range(2), repeat=2):
                x = sp.install(a, b, word)
                self.assertEqual((x.left, x.right), (base.left, base.right))
                self.assertEqual(len(x.data), 156+78*m)
                self.assertEqual(x.start, -68*m)
                diff = [x.start+i-10*m for i, c in enumerate(x.data) if base.data[i] != c]
                self.assertEqual(diff, list(a*sp.A+b*sp.B))

    def test_light_cones(self):
        for a, b in product(range(2), repeat=2):
            word = "010"
            x = sp.install(a, b, word)
            stored = sp.cone(x, -350, 350)
            self.assertEqual([stored >> i & 1 for i in range(701)],
                             [x[i] for i in range(-350, 351)])
            h = list(x.cone(131+30, 138+30, 13))
            self.assertEqual(h[2][0], 1-a)
            self.assertEqual(h[9][-1], a ^ b)
            self.assertEqual(h[13][-1], a & b)

    def test_activation(self):
        for word in ("", "0", "1", "10110", "0"*32+"1"):
            for a, b in product(range(2), repeat=2):
                active = a & b
                result = sp.replay(a, b, word, extra=100)
                self.assertEqual((result.intermediate, result.xor, result.carry),
                                 (1-a, a ^ b, active))
                self.assertEqual(result.first, 917+68*len(word) if active else None)
                self.assertEqual(result.transfers, tuple((active*int(c),)*2 for c in word))

    def test_generated_site_is_unique(self):
        w = "00111"
        for b in (0, 1):
            x, y = [sp.cone(sp.install(a, b, w), -400, 400) for a in (0, 1)]
            x, y = sp.update(sp.update(x)), sp.update(sp.update(y))
            # Discard the two rows' invalid eastern boundary bits.
            self.assertEqual((x ^ y) & ((1 << 797)-1), 1 << (400+10*len(w)+129))
            for a in (0, 1):
                p = sp.replay(a, b, w, flip=True, extra=500)
                q = sp.replay(1-a, b, w, extra=500)
                self.assertEqual((p.xor, p.carry, p.transfers, p.first),
                                 (q.xor, q.carry, q.transfers, q.first))

    def test_delayed(self):
        for n in (1, 2, 5):
            self.assertEqual(sp.replay(0, 1, "101", flip=True, wait=n).first,
                             917+68*3+1326*n)
            self.assertIsNone(sp.replay(0, 0, "101", flip=True, wait=n).first)

    def test_initial_digit_cycle(self):
        sites, values = sp.register(1, 1, "10110", 4)
        self.assertEqual(sites, [172, 171, 168, 167])
        self.assertEqual(len(set(values)), 16)

    def test_unbounded_family(self):
        for word in ("", "10110", "11010010"):
            sites, values = sp.register(1, 1, word, 6)
            self.assertEqual(len(sites), 6)
            self.assertTrue(all(a > b for a, b in zip(sites, sites[1:])))
            self.assertEqual(len(set(values)), 64)
            for i in range(6):
                for t in range(64-(1 << i)):
                    self.assertNotEqual(values[t][i], values[t+(1 << i)][i])
            for a, b in ((0, 0), (0, 1), (1, 0)):
                self.assertEqual(sp.register(a, b, word, 3)[0], [])

    def test_ordinary_transfer(self):
        word = "10110"
        x = sp.install(1, 1, word)
        for i, c in enumerate(word):
            j = 10*len(word)+119-10*i
            t = 119+68*i+24
            row = sp.cone(x, -800, 800)
            for _ in range(t):
                row = sp.update(row)
            left = -800+t
            self.assertEqual(row >> (j+6-left) & 1, int(c))
            for bit in (0, 1):
                edited = row ^ ((int(c) ^ bit) << (j+6-left))
                for _ in range(10):
                    edited = sp.update(edited)
                self.assertEqual(edited >> (j+3-left-10) & 1, bit & int(c))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            sp.replay(1, 1, "2")
        with self.assertRaises(ValueError):
            sp.replay(0, 1, "0", wait=2)
        with self.assertRaises(ValueError):
            sp.register(1, 1, "", 0)
