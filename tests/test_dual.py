from research import REPO_ROOT
import random
import re
import unittest
from pathlib import Path

from research.general.dual import dual as d
from research.general.ring_scan.ring_scan import bits, pack, passes, push


class Dual(unittest.TestCase):
    def test_full_certificate(self):
        d.certificate()

    def test_lean_columns(self):
        source = REPO_ROOT / "Rule30" / "DualWords.lean"
        text = source.read_text().split("def word", 1)[0]
        cols = [int(s, 16) for s in re.findall(r"0x[0-9a-f]+", text)]
        self.assertEqual(len(cols), 30)
        for f in range(256):
            self.assertEqual(pack((c >> f) & 1 for c in cols), d.WORDS[f])

    def test_tables(self):
        for f in range(256):
            def op(a, b):
                return bits(d.action(f, d.pair(a, b)), 2)
            self.assertEqual(d.table(op), f)
        self.assertEqual(d.table(lambda a, b: (b, not (a and b))), d.FEEDBACK)

    def test_all_outputs(self):
        for f in range(256):
            for u in range(4):
                step = next(d.execute([f], u, 1))
                self.assertEqual(step.result, d.action(f, u))

    def test_long_program(self):
        rng = random.Random(65127)
        ops = [rng.randrange(256) for _ in range(50)]
        for v in range(4):
            steps = list(d.execute(ops, v, len(ops)+9))
            for i in range(len(ops)+1, len(steps)-3):
                self.assertEqual(steps[i].incoming, steps[i+3].incoming)

    def test_register_positions(self):
        x = pack(d.seed([23, 0, 254], 0, 500))
        for v in range(4):
            z = pack(d.seed([23, 0, 254], v, 500))
            self.assertEqual(x ^ z, ((v & 1) << 12) | ((v >> 1) << 32))

    def test_finite_patch(self):
        for n in (0, 1, 2, 13):
            ops = [(65*k+137) & 255 for k in range(n)]
            x = d.seed(ops, 3, 2200)
            y = d.seed([], 0, 2200)
            self.assertEqual(x[:40+82*n], d.patch(ops, 3))
            self.assertEqual(x[40+82*n:], y[40+82*n:])

    def test_default_cycle(self):
        z = [s.result for s in d.execute([], 3, 30)]
        self.assertEqual(z, [1, 2, 3]*10)

    def test_every_port(self):
        for k in (0, 6, 13):
            for u in range(4):
                for v in range(4):
                    ops = [0xE4]*k + [0x1B, 0x78, 0xDE]
                    z = list(d.execute(ops, u, k+3, change=(k, v)))
                    self.assertEqual(z[k].result, v ^ 3)

    def test_three_alternatives(self):
        for k in (0, 3, 9):
            runs = [list(d.execute([], 3, k+18, (k, t))) for t in (1, 2, 3)]
            for j in range(k, k+18):
                self.assertEqual({r[j].result for r in runs}, {1, 2, 3})

    def test_one_operand(self):
        for slot, f, g in d.MODES.values():
            for k in (0, 1, 12):
                x = d.seed([123]*k+[f, 29, 71], 2, 1700)
                y = d.seed([123]*k+[g, 29, 71], 2, 1700)
                i = d.address(k)+40+slot
                self.assertEqual(x[:i], y[:i])
                self.assertEqual(x[i+12*k+1:], y[i+12*k+1:])
                x, y = passes(x, 6*k), passes(y, 6*k)
                self.assertEqual(pack(x) ^ pack(y), 1 << i)
                self.assertEqual((x[i], y[i]), (0, 1))

    def test_three_raw_inputs(self):
        for slot, f, g in d.MODES.values():
            k = 5
            i = d.address(k)
            x = passes(d.seed([127]*k+[f], 3, 600), 6*k)
            for v in range(4):
                for a in range(2):
                    z = d.set_pair(pack(x), i, v) | (a << (i+40+slot))
                    w = passes(bits(z, len(x)), 6)
                    self.assertEqual(d.ports(w, i+70), d.action(g if a else f, v))

    def test_site_causality(self):
        k = 5
        n = 1500
        i = d.address(k)
        x = d.seed([], 0, n)
        y = passes(x, 6*k)
        mask = (1 << n)-1
        for v in range(4):
            z = d.set_pair(pack(y), i, v)
            for _ in range(6*k):
                z = push(z) & mask
            seed = bits(z, n)
            self.assertEqual(x[:i+12], seed[:i+12])
            self.assertEqual(x[i+33+12*k:], seed[i+33+12*k:])
            self.assertEqual(d.ports(passes(seed, 6*k), i), v)
            for j in range(6):
                self.assertEqual(d.ports(passes(seed, 6*(k+j)), d.address(k+j)), v)
                v = d.action(d.FEEDBACK, v)

    def test_panel(self):
        for a in range(2):
            for b in range(2):
                f = ((112, 53), (141, 156))[a][b]
                self.assertEqual(d.WORDS[f], d.WORDS[112] ^ (a << 2) ^ (b << 13))
                for u in range(4):
                    x, y = u & 1, u >> 1
                    v = (d.pair(y ^ (x | (1-b)), x) if a else
                         d.pair(not (x and b) if y else b, y and not x))
                    self.assertEqual(d.action(f, u), v)

    def test_literal_operands(self):
        for x in range(2):
            expected = {
                "first": lambda a, b: (x, b),
                "second": lambda a, b: (a, x),
                "right": lambda a, b: (b, x),
                "left": lambda a, b: (x, a),
                "guard": lambda a, b: (a if x else not (a and b), b),
                "add": lambda a, b: (1 ^ a ^ b ^ x, (a+b+x) >> 1),
                "cell": lambda a, b: (b ^ (a | (1-x)), a),
            }
            for mode, truth in expected.items():
                self.assertEqual(d.literal(mode, x), d.table(truth))

    def test_add(self):
        for n in (0, 1, 2, 6, 10):
            for carry in (0, 1):
                m = (1 << n) - 1
                for a, b in ((0, m), (m, m), (m//2, m//3)):
                    low, high = d.add(a, b, n, carry)
                    self.assertEqual(low + (high << n), a+b+carry)

    def test_native_prefixes(self):
        rows = list(d.cases())
        self.assertEqual(len(rows), 1024)
        for i, row in enumerate(rows):
            hi, lo = (int(z, 16) for z in row.split())
            self.assertEqual((hi << 64) | lo, pack(d.seed([i//4], i%4, 110)))

    def test_bad_values(self):
        with self.assertRaises(ValueError):
            d.digits("22")
        with self.assertRaises(ValueError):
            list(d.execute([], 1, 3, change=(4, 0)))
        with self.assertRaises(ValueError):
            d.stream([256], 21)
        with self.assertRaises(ValueError):
            d.add(0, 4, 2)
        with self.assertRaises(ValueError):
            d.literal("add", 2)


if __name__ == "__main__":
    unittest.main()
