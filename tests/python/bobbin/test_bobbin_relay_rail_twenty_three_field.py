from itertools import product
from random import Random
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twenty_three_field import (
    HEAD, LEFT, RIGHT, RESTORE, TICKS, WIDTH, field, install, read, record,
)
from research.general.orbits.orbits import sample


class TestField(TestCase):
    def test_layout(self):
        self.assertEqual(HEAD[0] ^ HEAD[1], 1 << 9)
        self.assertEqual(len(field(RESTORE)), 152)
        for a, b in product((0, 1), repeat=2):
            w = record(a, b)
            self.assertEqual(len(w), WIDTH)
            self.assertEqual(w[:240], field(LEFT[a]))
            self.assertEqual(w[240:508], field(RIGHT[b]))
            self.assertEqual(w[508:], field(RESTORE))
            self.assertEqual((int(w[160]), int(w[261])), (a, b))

    def test_eight(self):
        for a, b, c in product((0, 1), repeat=3):
            x = install(str(a), str(b), c)
            _, r = read(x, 1)
            self.assertEqual(x[-9], c)
            self.assertEqual(int(r.result, 2), a+b+c)
            self.assertEqual(int(r.transfers), int(a+b+c < 2))
            self.assertEqual(read(x, 1, backend="python")[1], r)

    def test_prefixes(self):
        rng = Random(660)
        for n in (2, 4, 9, 19):
            a, b, c = rng.getrandbits(n), rng.getrandbits(n), rng.getrandbits(1)
            x = install(f"{a:0{n}b}", f"{b:0{n}b}", c)
            _, r = read(x, n)
            for j in range(n+1):
                q = 1 << j
                y = int(r.carries[j]+r.sums[:j][::-1], 2)
                self.assertEqual(y, a % q + b % q + c)
                if j < n:
                    self.assertEqual(x[-176-WIDTH*j], a >> j & 1)
                    self.assertEqual(x[-277-WIDTH*j], b >> j & 1)

    def test_literal_stream(self):
        x = install("10", "01", 1, period=("001", "101"))
        self.assertEqual((len(x.data), len(x.left), x.right), (16+2*WIDTH, 3*WIDTH, "0"))
        _, r = read(x, 11)
        self.assertEqual(int(r.result, 2), int("001"*3+"10", 2)+int("101"*3+"01", 2)+1)
        windows = [(TICKS*j, TICKS*j-15-WIDTH*(j+1), WIDTH) for j in range(11)]
        _, data = sample(x, windows)
        self.assertEqual([w[::-1] for w in data], [
            record(x[-176-WIDTH*j], x[-277-WIDTH*j]) for j in range(11)
        ])

    def test_causal_comparison(self):
        for a, b, c in product((0, 1), repeat=3):
            x = install(str(a), str(b), c, period=("1", "0"))
            _, r = read(x, 6)
            _, s = read(x, 6, flip=(426, -211))
            self.assertEqual(s.sums[0], r.sums[0])
            self.assertEqual(s.transfers[0], r.transfers[0])
            self.assertEqual(s.carries[1:], s.transfers[0]*6)
            self.assertNotEqual(s.carries[1:], r.carries[1:])
            self.assertEqual(s.sums[1:], r.carries[1]*5)

    def test_invalid(self):
        for a, b, c in [("0", "11", 0), ("X", "1", 0), ("1", "1", 2)]:
            with self.assertRaises(ValueError):
                install(a, b, c)
        with self.assertRaises(ValueError):
            install("0", "0", period=("", ""))
        with self.assertRaises(ValueError):
            read(install("0", "0"), -1)
