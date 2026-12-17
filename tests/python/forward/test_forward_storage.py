import random
import unittest
from itertools import product

from research.forward.storage import forward_storage as storage
from research.general.ring_scan.ring_scan import bits, direct, pack, passes, scan


PAIRS = tuple(product((0, 1), repeat=2))


class ForwardStorage(unittest.TestCase):
    def test_header(self):
        for h in PAIRS:
            y, t = scan(storage.header(h))
            z, u = scan(y)
            self.assertEqual((t, u), (0, 2*(1 - h[0]*h[1])))
            self.assertEqual(z[8], 1 - h[0]*h[1])
            self.assertEqual(direct(pack(z), 9, 2), pack(storage.header(h)))

    def test_local(self):
        for s, d in product(range(2), PAIRS):
            x = storage.record(d)
            y, t = scan(x)
            z, u = scan(y, 2*s)
            self.assertEqual(len(x), 50)
            self.assertEqual((t, u), (0, 0))
            self.assertEqual((z[0], z[49]), (s, 0))
            self.assertEqual((x[7], x[29]), d)
            self.assertEqual((y[7], y[29]), d)
            self.assertEqual((z[7], z[29]), storage.update(s, d))
            for e, a, b in product(PAIRS, range(3), range(3)):
                modified = list(z)
                modified[7], modified[29] = e
                p, q = scan(modified, a)
                w, v = scan(p, b)
                self.assertEqual((q, v), (0, 2*e[s]))
                self.assertEqual((w[38], w[49]), (e[s], e[s]))

    def test_first_two(self):
        for h, a, b in product(PAIRS, repeat=3):
            p = (a, b)
            x, = storage.sweep(h, p, 0)
            y, x2 = storage.sweep(h, p, 1)
            self.assertEqual(x.selector, 1 - h[0]*h[1])
            self.assertEqual((x2.old, x2.written), (x.old, x.written))
            self.assertEqual(y.selector, x.written[x.selector])
            for e in PAIRS:
                z, = storage.probe(h, p, 0, e, 1)
                self.assertEqual(z.selector, e[x.selector])
                self.assertEqual(z.written[z.selector], 1 - b[z.selector])
                self.assertEqual(z.written[1 - z.selector], b[1 - z.selector])

    def test_physical_prefix(self):
        # Literal forward ticks on a short prefix including the first target.
        for h, d in product(PAIRS, repeat=2):
            x = storage.seed(h, [d], 17)
            y = direct(pack(x), 17, (1 << 17) - 2)
            self.assertEqual(y, pack(passes(x, 2)))
            self.assertEqual(y >> 16, d[0] ^ (h[0]*h[1]))
            self.assertEqual(direct(y, 17, 2), pack(x))

    def test_replay(self):
        rng = random.Random(72)
        p = [rng.choice(PAIRS) for _ in range(12)]
        h = (0, 1)
        seen = {}
        for n in range(18):
            self.assertLess(storage.stamp(n) + 2*(n + 1), storage.stamp(n + 1))
            x = storage.start(h, p, n)
            if n:
                old = storage.start(h, p, n - 1)
                self.assertEqual(storage.advance(old), x[:len(old)])
                self.assertEqual(direct(pack(x), len(old), 2), pack(old))
            for event in storage.sweep(h, p, n):
                value = event.selector, event.old, event.written
                self.assertEqual(event.offset, 2*(n - event.index))
                self.assertEqual(value, seen.setdefault(event.index, value))

    def test_unselected_and_selected(self):
        rng = random.Random(512)
        for i in (0, 1, 3, 8, 17):
            p = [rng.choice(PAIRS) for _ in range(i+1)]
            h = rng.choice(PAIRS)
            n = i + 13
            base = storage.base(i)
            x = passes(storage.seed(h, p, storage.width(n)), storage.phase(i))
            s = x[base]
            d = storage.read(x, i)
            ordinary = list(storage.sweep(h, p, n))[:n-i][::-1]
            for q in (0, 1):
                e = storage.update(q, d)
                y = storage.edit(x, i, e)
                self.assertEqual(pack(x) ^ pack(y), 1 << (base + storage.PORTS[q]))
                altered = list(storage.probe(h, p, i, e, n))
                self.assertEqual(len(altered), len(ordinary))
                for v, w in zip(ordinary, altered):
                    self.assertEqual(v.old, w.old)
                    self.assertEqual(v.selector != w.selector, q == s)
                    self.assertEqual(v.written != w.written, q == s)
                    y = storage.advance(y)
                    self.assertEqual(storage.read(y, v.index), w.written)
                restored = bits(direct(pack(y), len(y), 2*(n-i)), len(y))
                self.assertEqual(restored, storage.edit(x, i, e))

    def test_background(self):
        size = 2250
        h = (1, 1)
        d = storage.seed(h, [], size)
        self.assertEqual(d[59:], bits(direct(pack(d[9:]), size, 2), size - 59))
        for p in ([], PAIRS, PAIRS*5):
            x = storage.seed((0, 0), p, size)
            k = 9 + 54*len(p)
            self.assertEqual(x[k:], d[k:])
            for n in (0, 8, 9, 10, 58, 59, 60, 2070):
                self.assertEqual(x[:n], storage.seed((0, 0), p, n))

    def test_errors(self):
        with self.assertRaises(ValueError):
            storage.pair("001")
        with self.assertRaises(ValueError):
            storage.start((0, 0), [], -1)
        with self.assertRaises(ValueError):
            list(storage.probe((0, 0), [], 5, (0, 1), 2))


if __name__ == "__main__":
    unittest.main()
