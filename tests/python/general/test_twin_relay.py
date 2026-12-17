import itertools
import random
import unittest

from research.general.ring_scan.ring_scan import NEXT, bits, pack, scan
from research.general.twin_relay import twin_relay as t


def states(word, q):
    a, b, c = q
    z = []
    for x in word:
        a = NEXT[a][x]
        b = NEXT[b][int(a == 2)]
        c = NEXT[c][int(b == 2)]
        z.append(int(c == 2))
    return tuple(z), (a, b, c)


class Relay(unittest.TestCase):
    def test_key(self):
        self.assertEqual((len(t.KEY), len(t.HAND)), (25, 4))
        for u in (0, 1):
            q = (2, 0, 2*u)
            label, out = states(t.KEY, q)
            self.assertEqual(out, q)
            for init in itertools.product(range(3), repeat=3):
                self.assertEqual(states(label, init)[1], (0, 0, 2))
            mark, last = states(t.HAND, q)
            self.assertEqual(last, (0, 2, 0))
            self.assertEqual(mark, (1-u, 1, 0, 0))
            self.assertEqual(states(mark, (0, 0, 2))[1], q)

    def test_preparation(self):
        for k in range(1024):
            x = bits(k, 10)
            self.assertEqual(states(t.prepare(x), (0, 2, 0))[0], x)

    def test_gate_tables(self):
        for u, v in itertools.product(range(2), repeat=2):
            for i in range(16):
                z = list(t.execute([t.Item(i, v)], u, 1))[0]
                self.assertEqual(z.output, (i >> (u+2*v)) & 1)
                self.assertEqual(z.next_command, 1-z.output)

    def test_pairs(self):
        for f, g in itertools.product(range(16), repeat=2):
            for b, c in itertools.product(range(2), repeat=2):
                u = (f+g) & 1
                items = [t.Item(f, b), t.Item(g, c)]
                a, z = t.execute(items, u, 2)
                self.assertEqual(z.raw_command, 1-a.output)
                self.assertEqual(z.output, (g >> (a.output+2*c)) & 1)

    def test_long_stream(self):
        rng = random.Random(20261214)
        items = [t.Item(rng.randrange(16), rng.randrange(2)) for _ in range(80)]
        out = list(t.execute(items, 0, len(items)+6))
        v = 0
        for item, sample in zip(items + [t.FLIP]*6, out):
            self.assertEqual(sample.operand_ray[-1], v ^ item.bit)
            v = item.apply(v)
            self.assertEqual(v, sample.output)

    def test_unchanged_tail(self):
        for n in (0, 1, 5, 11, 25):
            items = [t.Item(i % 16, (i+1) & 1) for i in range(n)]
            width = 9 + n*77 + 300
            x = t.seed(items, 1, width)
            y = t.seed([], 0, width)
            p = t.stock_patch(items, 1)
            self.assertEqual(x, p + y[len(p):])

    def test_exact_expansion(self):
        items = t.compiler("F7E36", "01110")
        for width in (1, 70, 71, 72, 142, 700, 1200):
            x = t.stream(items, 71+width)
            self.assertEqual(x[:71], items[0].word() + t.KEY + t.HAND)
            self.assertEqual(x[71:], t.prepare(t.stream(items[1:], width)))

    def test_memory_bound(self):
        s = t.stream([], 5000)
        for i in range(6, len(s)-71):
            z = s[i-6:i+1]
            for _ in range(3):
                z = tuple(z[k] ^ (z[k-1] | z[k-2]) for k in range(2, len(z)))
            self.assertEqual(s[i+71], z[0])

    def test_nand_operand_patch(self):
        for k in (0, 1, 4, 19):
            width = 2000
            a = t.seed([], 1, width, t.NAND_FLIP)
            b = t.seed(t.literal("1"*k+"0"), 1, width, t.NAND_FLIP)
            j = t.address(k)+4
            self.assertEqual(a[:j], b[:j])
            self.assertEqual(a[j+6*k+1:], b[j+6*k+1:])
            for _ in range(3*k):
                a, b = scan(a)[0], scan(b)[0]
            self.assertEqual(pack(a) ^ pack(b), 1 << j)

    def test_persistent_ordinary(self):
        for k in range(8):
            v = 1-(k & 1)
            a = list(t.execute([], v, 32, t.NAND_FLIP))
            b = list(t.execute(t.literal("1"*k+"0"), v, 32, t.NAND_FLIP))
            for j in range(32):
                self.assertEqual(a[j].output != b[j].output, j >= k)
                if j > k:
                    self.assertNotEqual(a[j].operand_ray[-1], b[j].operand_ray[-1])

    def test_finite_diagnostic(self):
        a = list(t.execute([], 0, 55))
        b = list(t.execute([], 0, 55, flip=11))
        self.assertEqual(a[:11], b[:11])
        for x, y in zip(a[11:], b[11:]):
            self.assertNotEqual(x.output, y.output)
            self.assertNotEqual(x.raw_command, y.raw_command)

    def test_compact_prefix(self):
        items = t.compiler("A", "1")
        x = t.seed(items, 0, 78)
        self.assertEqual(x[5], 1)
        for _ in range(3):
            x = scan(x)[0]
        self.assertEqual((x[50], x[76]), (0, 1))

    def test_invalid(self):
        self.assertRaises(ValueError, t.Item, 16, 0)
        self.assertRaises(ValueError, t.Item, 6, 0, True)
        self.assertRaises(ValueError, t.compiler, "0", "111")
        self.assertRaises(ValueError, t.seed, [], 2, 1)
