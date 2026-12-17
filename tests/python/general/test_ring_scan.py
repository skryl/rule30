import itertools
import unittest

from research.general.ring_scan import ring_scan as r


class Rings(unittest.TestCase):
    def test_inverse(self):
        for x in range(1024):
            seq = r.bits(x, 10)
            y = r.pack(r.scan(seq)[0])
            self.assertEqual(r.push(y) % 1024, x)
            self.assertEqual(r.scan(r.bits(r.push(x), 10))[0], seq)

    def test_dates(self):
        for d in range(1, 10):
            for n in range(d + 1):
                for x in (1, 0xBC, 0x29, 0xB4):
                    f = r.direct(x, d, 2**d - n)
                    self.assertEqual(f, r.pack(r.passes(r.bits(x, d), n)))

    def test_periods(self):
        seen = []
        for k, x in enumerate(r.trajectory(r.SINGLE, 70)):
            if not seen or len(x.period) != seen[-1][1]:
                seen.append((k, len(x.period)))
            self.assertEqual(x.next().read(500), r.scan(x.read(500))[0])
        self.assertEqual(seen, [(0, 1), (2, 3), (4, 6), (10, 12), (18, 24), (66, 48)])

    def test_spatial_phase(self):
        for x in r.trajectory(r.SINGLE, 70):
            y, p = x.next(), len(x.period)
            if len(y.period) != 2 * p:
                continue
            b = max(len(x.prefix), len(y.prefix))
            old, new = x.read(b + 6*p), y.read(b + 7*p)
            i = next(a for a in range(b, b + 2*p) if old[a] == new[a] == 0)
            changed = old[:i] + (1,) + old[i+1:]
            self.assertEqual(r.scan(changed)[0][i:], new[i+p:])

    def test_all_programs(self):
        for seq in itertools.product("PSX", repeat=5):
            c = r.compile_ops("".join(seq))
            state = 0
            for op, idx in zip(seq, c.sites):
                if op == "X":
                    state ^= 1
                if op == "S":
                    state = 1
                self.assertEqual(c.new[idx+1], state)

    def test_independent_blocks(self):
        for rank in range(4):
            c = r.compile_ops("SXSXP", rank)
            self.assertGreaterEqual(c.stride, 2*c.depth+2)
            base = r.compile_ops("PPPPP", rank)
            self.assertEqual(base.seed, 1)
            for k, i in enumerate(c.sites):
                program = list("SXSXP")
                program[k] = "P"
                alt = r.compile_ops("".join(program), rank)
                delta = alt.seed ^ c.seed
                region = ((1 << (2*c.depth + 2)) - 1) << i
                self.assertEqual(delta & ~region, 0)

    def test_direct_program(self):
        for op in "PSX":
            c = r.compile_ops(op)
            d = len(c.old)
            for layer, raw in enumerate((c.old, c.new)):
                out = r.direct(c.seed, d, 2**(d + layer) - c.depth - layer)
                self.assertEqual(out, r.pack(raw))

    def test_adder(self):
        for n in range(6):
            for a, b in itertools.product(range(1 << n), repeat=2):
                for c in range(2):
                    w = r.adder(a, b, n, c)
                    y, _ = r.scan(w)
                    self.assertEqual(r.decode(y, n), a + b + c)
                    self.assertEqual(r.passes(r.bits(r.push(r.pack(w)), len(w)), 2), y)
                    t = r.Tail(w, (0,)).next()
                    overflow = (a + b + c) >> n
                    self.assertEqual(t.period, (overflow,))
                    if not overflow:
                        self.assertEqual(t.next().period, (1,))

    def test_direct_adder(self):
        for a, b, c in itertools.product(range(2), repeat=3):
            w = r.adder(a, b, 1, c)
            self.assertEqual(len(w), 16)
            y = r.direct(r.pack(w), 16, 65535)
            self.assertEqual(r.decode(r.bits(y, 16), 1), a + b + c)

    def test_logic(self):
        for xs in itertools.product(range(2), repeat=6):
            w = (0,) + sum(((0, 0, x, 0, 0, 0) for x in xs), ()) + r.END
            self.assertEqual(r.scan(w)[0][39], int(not any(xs)))

    def test_dense(self):
        a, b = r.adder(3, 2, 3), r.adder(7, 2, 3)
        x, y = a + (0,)*300, b + (0,)*300
        for k in range(50):
            x, y = r.scan(x)[0], r.scan(y)[0]
            for j in range(len(a), len(x)-2*k):
                self.assertNotEqual(x[j:j+2*k+1], y[j:j+2*k+1])
