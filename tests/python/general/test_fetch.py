import itertools
import random
import unittest

from research.general.fetch.fetch import TICKS, WIDTH, advance, encode, replay


def pairs(n):
    for bits in itertools.product(range(2), repeat=2*n):
        yield list(zip(bits[::2], bits[1::2]))


class FetchTests(unittest.TestCase):
    def test_scan(self):
        for p in pairs(3):
            for s in (0, 1):
                trace = replay(p, s)
                for (a, b), step in zip(p, trace):
                    self.assertEqual(step.state, s)
                    self.assertEqual(step.command, b ^ s)
                    self.assertEqual(step.selector, s)
                    self.assertEqual((step.new_low, step.copy), (a, b))
                    s = a if s else 1-b
                    self.assertEqual(step.result, s)

    def test_literal(self):
        p = [(0, 0)]*6
        row, j = encode(p)
        self.assertEqual(encode(p, 1)[0] ^ row, 1 << (j+25))
        for i in range(len(p)):
            for d, ray in [((1, 0), -267), ((0, 1), -199)]:
                a, _ = encode(p[:i]+[d]+p[i+1:])
                self.assertEqual(a ^ row, 1 << (j+ray-WIDTH*i))

    def test_early_changes(self):
        p = [(0, 0), (0, 1), (1, 1), (1, 0)]*2
        for i in range(len(p)):
            for s, a, b in itertools.product(range(2), repeat=3):
                changed = p[:i]+[(a, b)]+p[i+1:]
                self.assertEqual(replay(p, s, stored=(i, a, b)), replay(changed, s))
                row, _ = encode(p, s)
                other, _ = encode(changed, s)
                t = 144+TICKS*i
                self.assertEqual(advance(row, t) ^ advance(other, t), row ^ other)

    def test_arbitrary_new_values(self):
        for s, a, b, x, y in itertools.product(range(2), repeat=5):
            e = replay([(a, b)], s, written=(0, x, y))[0]
            self.assertEqual(e.result, x if s else 1-y)

    def test_every_change_restarts(self):
        for s, a, b, q, e, x, y in itertools.product(range(2), repeat=7):
            for rest in pairs(1):
                trace = replay([(a, b)] + rest, s, command=(0, q),
                               selector=(0, e), written=(0, x, y))
                self.assertEqual(trace[1].state, trace[0].result)
                self.assertEqual((trace[1].old_low, trace[1].old_high), rest[0])

    def test_overwritten_command(self):
        for s, a, q, x, y in itertools.product(range(2), repeat=5):
            e = replay([(a, 0)], s, command=(0, q), written=(0, x, y))[0]
            self.assertEqual(e.selector, q)
            self.assertEqual(e.result, x if q else 1-y)

    def test_archived(self):
        for x, y in itertools.product(range(2), repeat=2):
            e = replay([(0, 1)], selector=(0, 1), written=(0, x, y))[0]
            self.assertEqual(e.result, x & y)

    def test_lifetime(self):
        r = random.Random(458)
        p = [(v, v) for v in r.choices([0, 1], k=36)] + [(1, 0)] + [(0, 0)]*7
        a = replay(p, 0)
        b = replay(p, 1)
        for i, (x, y) in enumerate(zip(a, b)):
            self.assertEqual(x.copy, y.copy)
            self.assertEqual(x.command ^ y.command, int(i <= 36))
            self.assertEqual(x.result ^ y.result, int(i < 36))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay([(0, 2)])
        with self.assertRaises(ValueError):
            replay([(0, 0)], command=(1, 1))
        with self.assertRaises(ValueError):
            replay([(0, 0)], written=(0, 2, 0))

    def test_second_gate(self):
        for s, a, b, x, y, z in itertools.product(range(2), repeat=6):
            u, v = replay([(a, b), (0, 1)], s, written=(0, x, y), temporary=(0, z))
            self.assertEqual(u.restored, z ^ (s | (b & y)))
            self.assertEqual(v.state, x if s else ((1-y) & z) if x else 1-z)
            self.assertEqual(v.command, 1-v.state)
        with self.assertRaises(ValueError):
            replay([(0, 0)], command=(0, 1), temporary=(0, 0))

    def test_repeated_transfer(self):
        p = list(itertools.product(range(2), repeat=2))*4
        events = replay([d for pair in p for d in [pair, (0, 1)]])
        for (a, b), u, v in zip(p, events[::2], events[1::2]):
            self.assertEqual(u.state, 0)
            self.assertEqual((u.temporary, u.restored), (a ^ b, a))
            self.assertEqual((v.command, v.temporary, v.restored), (b, b, 1-b))

    def test_temporary_lifetime(self):
        p = [(0, 1), (1, 1), (0, 0), (0, 0), (1, 0), (0, 0)]
        a = replay(p)
        b = replay(p, temporary=(0, 0))
        self.assertEqual(a[0].temporary, 1)
        for i, (x, y) in enumerate(zip(a, b)):
            self.assertEqual(x.copy, y.copy)
            self.assertEqual(x.command ^ y.command, int(0 < i <= 4))
            self.assertEqual(x.result ^ y.result, int(i < 4))
