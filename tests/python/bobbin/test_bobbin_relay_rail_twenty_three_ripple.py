from itertools import product
from random import Random
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twenty_three_ripple import (
    HISTORY, NEUTRAL, WEST, code, install, read,
)
from research.general.orbits.orbits import sample


class TestPhysicalRipple(TestCase):
    def test_masks(self):
        self.assertEqual(0xD6 & 0xDA20, 0)
        self.assertEqual(code(1, 0), NEUTRAL)
        for a, b in product(range(2), repeat=2):
            w = code(a, b)
            self.assertEqual((w >> 1 & 1, w >> 5 & 1), (1-a, 1-b))

    def test_carry_bridge(self):
        patches = set()
        for a, b, c in product(range(2), repeat=3):
            row = install(str(a), str(b), c)
            patches.add(row.data[:-47])
            _, r = read(row, 1, 10)
            self.assertEqual(int(r.result, 2), a+b+c)
            self.assertEqual(r.first_carry, (a+b+c)//2)
            self.assertEqual(r.carries, str(r.first_carry)*11)
            self.assertEqual(r.echo, str(1-r.first_carry)*10)
            if c == 0 and a == b:
                _, other = read(row, 1, 10, trial=True)
                self.assertEqual(other.first_carry, r.first_carry)
                self.assertEqual(other.carries, str(1-r.first_carry)*11)
        self.assertEqual(len(patches), 1)

    def test_live_fields_and_history(self):
        a, b = "00111", "01011"
        row = install(a, b)
        windows = []
        for i in range(len(a)-1):
            t, n = 499+12*i, 776+20*i
            windows.append((t, t-n-20, 20))
            windows += [(t+j, t+j-n-20, 2) for j in range(12)]
        _, observed = sample(row, windows)
        for i, (u, v) in enumerate(zip(a[-2::-1], b[-2::-1], strict=True)):
            self.assertEqual(int(observed[13*i], 2), code(int(u), int(v)))
            trace = observed[13*i+1:13*(i+1)]
            self.assertEqual("".join(str(min(int(q, 2), 2)) for q in trace), HISTORY[::-1])

    def test_multidigit(self):
        rng = Random(3012)
        for n in (2, 3, 5, 16, 60, 127):
            for c in (0, 1):
                a, b = rng.getrandbits(n), rng.getrandbits(n)
                row = install(f"{a:0{n}b}", f"{b:0{n}b}", c)
                self.assertLessEqual(len(row.data), 10757+260*(n-1))
                self.assertEqual((row.left, row.right), (WEST, "0"))
                self.assertEqual((len(row.data)-777) % 20, 0)
                _, r = read(row, n, 6)
                self.assertEqual(int(r.result, 2), a+b+c)
                self.assertEqual(r.carries[n-1:], r.result[0]*7)
                self.assertEqual(r.echo, str(1-int(r.result[0]))*6)
                if n == 16:
                    self.assertEqual(read(row, n, 6, backend="python")[1], r)

    def test_invalid(self):
        for a, b, c in [("", "", 0), ("0", "11", 0), ("X", "1", 0), ("1", "1", 2)]:
            with self.assertRaises(ValueError):
                install(a, b, c)
        for n, extra in [(0, 1), (1, -1)]:
            with self.assertRaises(ValueError):
                read(install("1", "1"), n, extra)
