from itertools import combinations, product
from unittest import TestCase

from research.general.counter.fanout import advance
from research.general.counter_spread import counter_spread as cs
from research.general.rule30.rule30 import Row


class CounterSpreadTests(TestCase):
    def test_taps(self):
        self.assertEqual([cs.tap(i) for i in range(4)], [3, 8, 29, 400])
        with self.assertRaises(ValueError):
            cs.tap(3, sites=399)

    def test_literal(self):
        x, y = 1, 9
        for t in range(4096):
            if t >= 14:
                self.assertEqual((x ^ y) & 511, 256)
            x, y = advance(x, 511), advance(y, 511)

    def test_raw_cones(self):
        for w in list(cs.run(2))[:4]:
            self.assertNotEqual(w.left, w.right)
            for row, output in ((Row("1"), w.left), (Row("1001"), w.right)):
                steps = list(row.cone(w.site, w.site+1, w.tick))
                self.assertEqual(steps[-2][1], w.old)
                self.assertEqual(steps[-1][0], output)

    def test_arbitrary_start_in_replay(self):
        for n in (2, 3):
            for k in (None, *range(n)):
                j = cs.tap(n)
                v = cs.tap(k) if k is not None else 8
                wait = 0 if k is None else (v-1)*(1 << k)
                start = wait+(j-1)*(1 << n)
                duration = 8*max(j-2-v, (1 << n)+1)
                writes = list(cs.run(n, blocks=5, edit=k))
                self.assertTrue(all(w.left != w.right and j-2 <= w.ray <= j for w in writes))
                stamps = [start, *(w.tick for w in writes), start+5*duration+1]
                self.assertLessEqual(max(b-a for a, b in zip(stamps, stamps[1:])), duration)

    def test_targets(self):
        for n, w in ((2, cs.Write(115, 29, 0, 1, 0)), (3, cs.Write(3198, 400, 0, 0, 1))):
            first = next(z for z in cs.run(n) if z.ray == cs.tap(n))
            self.assertEqual(first, w)

    def test_finite_word(self):
        for n in (1, 2, 3):
            for bits in product("01", repeat=n):
                w = "".join(bits)
                x = cs.load(w)
                self.assertEqual(x.bit_length(), cs.tap(n-1)+2)
                self.assertEqual(x & 1, 1)
                self.assertEqual("".join(str(x >> cs.tap(i) & 1) for i in range(n)), w)

    def test_higher_digits(self):
        for width, level in ((1, 2), (1, 3), (2, 3), (3, 3)):
            p = 1 << level
            for a, b in combinations(product("01", repeat=width), 2):
                x, y = cs.load("".join(a)), cs.load("".join(b))
                samples = list(cs.digit(x, y, level))
                for start in range(2*p):
                    offsets = [i for i in range(start, start+p) if samples[i][1] ^ samples[i][2] == 1]
                    self.assertTrue(offsets)
                    for i in offsets:
                        _, u, v = samples[i]
                        self.assertEqual(samples[i+p][1:], (u ^ 4, v ^ 4))
                        self.assertNotEqual(samples[i+1][1] >> 2, samples[i+1][2] >> 2)

    def test_bad_parameters(self):
        with self.assertRaises(ValueError):
            cs.tap(-1)
        for args in ((4,), (3, 0), (2, 1, 2), (2, 1, -1)):
            with self.assertRaises(ValueError):
                list(cs.run(*args))
