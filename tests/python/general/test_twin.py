import itertools
import random
import unittest

from research.general.ring_scan.ring_scan import Tail, bits, direct, pack
from research.general.twin import twin as t


class Twin(unittest.TestCase):
    def test_all_diagnostics(self):
        for row in itertools.product(range(2), repeat=8):
            t.verify_packet(*row)

    def test_comparison(self):
        for x in range(16):
            for y in range(16):
                a, b = format(x, "04b"), format(y, "04b")
                out = t.run(t.compare(a, b))
                self.assertEqual(out.column(7, 4)[:3], (b, format(x ^ y, "04b"),
                                                         format(x ^ y ^ 15, "04b")))
                for k in range(4):
                    j = t.index(k)
                    self.assertEqual(out.third[j+41], a[:k+1] == b[:k+1])
                    self.assertEqual(out.third[j], (a[k] == "0") ^ (a[:k] == b[:k]))

    def test_single_repair(self):
        for k in range(10):
            x = t.compare("0"*10, "0"*k + "1" + "0"*(9-k))
            left = t.run(x)
            right = t.run(x, second={t.index(k)+26: 1})
            self.assertEqual(left.second, right.second)
            self.assertEqual(left.column(41, 10)[3], "1"*k + "0"*(10-k))
            self.assertEqual(right.column(41, 10)[3], "1"*10)

    def test_first_pair(self):
        for a, b, v in itertools.product(range(2), repeat=3):
            x = t.seed([t.packet(a, b, 1)], v)
            for h, e in itertools.product(range(2), repeat=2):
                y = t.run(x, first={14: h, 27: e})
                self.assertEqual(y.third[48], (v ^ h) & (a == b) & (1-e))

    def test_literal_program(self):
        rng = random.Random(2026)
        for _ in range(100):
            n = rng.randint(1, 60)
            h, e, s = [format(rng.randrange(1 << n), f"0{n}b") for _ in range(3)]
            v = rng.randrange(2)
            o = t.run(t.program(h, e, s, v))
            for k in range(n):
                i = t.index(k)
                self.assertEqual(o.start[i+7], 1-int(h[k]))
                self.assertEqual(o.first[i+7], int(h[k]))
                self.assertEqual(o.second[i+7], 1-int(h[k]))
                self.assertEqual(o.second[i+26], 1-int(e[k]))
                self.assertEqual(o.third[i+7], v ^ int(h[k]))
                v = ((v ^ int(h[k])) & (1-int(e[k]))) ^ int(s[k])
                self.assertEqual(o.third[i+41], v)

    def test_alternate(self):
        n = 4
        x = t.program("1100", "1010", "0110")
        for ms in itertools.product(range(2), repeat=2*n):
            patch = {t.index(i // 2) + [7, 26][i % 2]: b for i, b in enumerate(ms)}
            y = t.run(x, second=patch)
            v = 1
            for k in range(n):
                j = t.index(k)
                self.assertEqual(y.third[j+7], v ^ (1-ms[2*k]))
                v = (y.third[j+7] & ms[2*k+1]) ^ int("0110"[k])
                self.assertEqual(y.third[j+41], v)

    def test_tail(self):
        for x in (t.compare("01", "00", True), t.compare("01", "01", True),
                  t.program("001", "001", "101", 0, True), t.program("101", "010", "001", 1, True)):
            n = (len(x)-15) // 42
            seed = Tail(x, (0,))
            for _ in range(2):
                seed = seed.next()
                self.assertEqual(seed.period, (0,))
            seed = seed.next()
            f = t.run(x).third[t.index(n-1)+41]
            self.assertEqual(seed.period, (f,))
            if not f:
                self.assertEqual(seed.next().period, (1,))

    def test_direct_prefix(self):
        # Smaller equivalent dates for the first 15 rays only.
        for a, b in itertools.product("01", repeat=2):
            x = t.compare(a, b)
            w = t.run(x)
            for r, sample in enumerate((w.first, w.second, w.third), 1):
                z = direct(pack(x), 15, 2**(14+r)-r)
                self.assertEqual(bits(z, 15), sample[:15])

    def test_input_sites(self):
        n = 10
        base = pack(t.compare("0"*n, "0"*n))
        for k in range(n):
            val = "0"*k + "1" + "0"*(n-k-1)
            self.assertEqual(pack(t.compare(val, "0"*n)) ^ base, 1 << t.index(k))
            self.assertEqual(pack(t.compare("0"*n, val)) ^ base, 1 << (t.index(k)+7))

    def test_shape(self):
        for a, b, c in itertools.product(range(2), repeat=3):
            self.assertEqual(len(t.packet(a, b, c)), 42)
            self.assertEqual(len(t.gate(a, b, c)), 42)
        self.assertRaises(ValueError, t.compare, "0", "01")
        self.assertRaises(ValueError, t.compare, "a", "b")
