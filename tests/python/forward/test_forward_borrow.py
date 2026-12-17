from itertools import product
from random import Random
import unittest

from research.forward.borrow import forward_borrow as machine
from research.general.ring_scan.ring_scan import bits, direct, pack, passes, scan


PAIRS = tuple(product(range(2), repeat=2))


def increment(d, s):
    return bits((pack(d) + 1 - s) % 4, 2)


def toggle(d, s):
    return bits(pack(d) ^ (1 << s), 2)


class ForwardBorrow(unittest.TestCase):
    def test_preamble(self):
        starts = ((0, 0, 2), (2, 1, 2), (0, 2, 2))
        for c, r in enumerate(starts):
            for q in product(range(3), repeat=4):
                y = machine.packet((0, 0))[:22]
                found = []
                for v in r + q:
                    y, w = scan(y, v)
                    found.append(w)
                expected = (0, 0, 2, 0, 2, 2, 1) if c == 2 else (0, 2, 0, 0, 2, 0, 2)
                self.assertEqual(tuple(found), expected)

    def test_generated_prefix(self):
        rng = Random(30)
        for _ in range(8):
            h = rng.choice(PAIRS)
            p = tuple(rng.choice(PAIRS) for _ in range(7))
            x = machine.seed(h, p, 4 + 76*10)
            for size in (0, 1, 4, 27, 80, 154, 305, 643):
                self.assertEqual(x[:size], machine.seed(h, p, size))
            for i in range(10):
                start = 4 + 76*i
                d = p[i] if i < len(p) else machine.BLANK
                self.assertEqual(x[start:start+76], machine.packet(d))
                x = passes(x, 4)

    def test_two_ordinary_packets(self):
        for h, d, e in product(PAIRS, repeat=3):
            old, new = machine.sweep(h, (d, e), 1)
            self.assertEqual(old.selector, h[0] & h[1])
            self.assertEqual(new.selector, old.sent)
            for v, p in ((old, d), (new, e)):
                self.assertEqual(v.raw, tuple(1-x for x in p))
                self.assertEqual(v.first, toggle(v.raw, v.selector))
                self.assertEqual(v.loaded, toggle(v.first, 1-v.selector))
                self.assertEqual(v.loaded, p)
                self.assertEqual(v.middle, (p[0], (v.selector | p[0]) ^ p[1]))
                self.assertEqual(v.result, toggle(v.middle, v.selector))
                self.assertEqual(v.result, increment(p, v.selector))
                self.assertEqual(v.sent, v.first[v.selector])
                if not p[1]:
                    self.assertEqual(v.sent, v.result[1])

    def test_two_intermediate_changes(self):
        for s, d, r in product(range(2), PAIRS, PAIRS):
            h, p = (s, s), (d,)
            first, *rest = machine.diagnostic(h, p, 0, 3, r, 4)
            self.assertEqual(first, increment(r, s))
            self.assertEqual(rest, [increment(machine.BLANK, r[s])]*4)
            first, *rest = machine.diagnostic(h, p, 0, 4, r, 4)
            self.assertEqual(first, toggle(r, s))
            sent = int(d[0] and not r[1]) if not s and d[1] else first[1]
            self.assertEqual(rest, [increment(machine.BLANK, sent)]*4)

    def test_sweeps_and_dates(self):
        h = (1, 1)
        p = ((1, 0), (0, 0), (1, 1), (0, 1))
        last = machine.sweep(h, p, 6)
        for n in range(6):
            self.assertEqual(machine.sweep(h, p, n), last[:n+1])
            for i in range(n + 1):
                d = machine.dates(n, i)
                self.assertTrue(all(a < b for a, b in zip(d, d[1:])))
                self.assertEqual(d[3:], machine.dates(n, i+1)[:2])

    def test_zero_and_nonzero(self):
        rng = Random(32768)
        for k, m in ((1, 1), (4, 3), (9, 2), (4, 10), (16, 13)):
            for a, b in ((0, 0), (0, rng.randrange(1 << m)), (1 << (k-1), 0),
                         (rng.randrange(1 << k), rng.randrange(1 << m))):
                left, right = bits(a, k), bits(b, m)
                x, flag, y, trace = machine.execute(left, right)
                self.assertEqual(pack(x), (a-1) % (1 << k))
                self.assertEqual(flag, int(a == 0))
                self.assertEqual(pack(y), (b-int(a != 0)) % (1 << m))
                self.assertEqual(trace[k].middle, (1, 1))
                self.assertEqual(trace[k].result, (1-flag, flag))
                if flag:
                    self.assertTrue(all(t.loaded == t.result for t in trace[k+1:]))
                p = machine.program(left, right)
                for j in (0, 1):
                    alt = machine.diagnostic(machine.ENABLE, p, k, 4, (j, 0), k + m)
                    self.assertEqual(pack(t[0] for t in alt[1:]), (b-int(a == 0)) % (1 << m))

    def test_short_forward_return(self):
        # Only 27 rays are needed to include the first data bit.
        for h, d in product(PAIRS, repeat=2):
            x = machine.seed(h, (d,), 27)
            z = pack(x)
            for k in range(6, 18):
                if direct(z, 27, 1 << k) == z:
                    self.assertEqual(direct(z, 27, (1 << k) - 6), pack(passes(x, 6)))
                    break
            else:
                self.fail("Short prefix did not return")

    def test_errors(self):
        for bad in ("", "012", "yes"):
            with self.assertRaises(ValueError):
                machine.binary(bad)
        with self.assertRaises(ValueError):
            machine.stamp(0, 1)
        with self.assertRaises(ValueError):
            machine.diagnostic(machine.ENABLE, (), 0, 1, (0, 0), 1)
        with self.assertRaises(ValueError):
            machine.execute((1,), ())


if __name__ == "__main__":
    unittest.main()
