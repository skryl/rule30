import random
import unittest
from itertools import product

from research.forward.chain import forward_chain as chain
from research.general.ring_scan.ring_scan import bits, direct, pack, passes


class ForwardChain(unittest.TestCase):
    def test_all_links(self):
        for selector, a, b in product(range(2), range(16), range(16)):
            p = [chain.Command(bits(a, 4)), chain.Command(bits(b, 4))]
            first, second = chain.sweep(selector, p, 1)
            self.assertEqual(first.delivered, first.written)
            self.assertEqual(second.selector, first.written)
            self.assertEqual(second.written, p[1].apply(p[0].apply(selector)))

    def test_lengths(self):
        p = [chain.parse(w) for w in ("1011/257", "1100", "0101/8", "1110/7")]
        for j, c in enumerate(p):
            self.assertEqual(c.width, len(c.packet()))
            self.assertEqual(chain.base(p, j + 1) - chain.base(p, j), c.width)
        for n in range(9):
            for r in range(n + 5):
                self.assertLess(chain.stamp(p, n, r), chain.stamp(p, n, r + 1))
            self.assertLess(chain.stamp(p, n, n + 5), chain.stamp(p, n + 1, 0))
        x = chain.seed(0, p, 2000)
        for n in (0, 5, 14, 79, 200, 861, 1510, 1999):
            self.assertEqual(chain.seed(0, p, n), x[:n])
        earlier = list(chain.sweep(0, p, 3))
        later = list(chain.sweep(0, p, 9))
        self.assertEqual(earlier, later[:4])

    def test_gap_wire_and_probe(self):
        rng = random.Random(61029)
        p = [chain.Command(bits(rng.randrange(16), 4), gap)
             for gap in (0, 1, 3, 9, 51, 251)]
        n = 8
        for s, i, v in product(range(2), range(len(p)), range(2)):
            j = chain.base(p, i) + 71
            x = list(passes(chain.seed(s, p, chain.base(p, n + 2)), i + 4))
            x[j] = v
            self.assertEqual(passes(x, 1)[j:j + 3*p[i].gap + 1:3], (v,)*(p[i].gap + 1))
            t = v
            for k, pair in enumerate(chain.probe(s, p, n, i, v), i + 1):
                c = p[k] if k < len(p) else chain.INVERT
                self.assertEqual(pair, (t, c.apply(t)))
                t = c.apply(t)

    def test_one_cell(self):
        prior = [chain.parse("1110/10"), chain.parse("1000/4"), chain.parse("1110")]
        i = len(prior)
        j = chain.base(prior, i)
        for s, q in product(range(2), range(4)):
            a = [1, 1, 0, 0]
            b = list(a)
            b[q] ^= 1
            scripts = [prior + [chain.Command(tuple(x))] for x in (a, b)]
            x, y = (chain.seed(s, p, 1180) for p in scripts)
            self.assertEqual(x[:j], y[:j])
            self.assertEqual(x[j + 34 + 2*i:], y[j + 34 + 2*i:])
            self.assertEqual(pack(passes(x, i)) ^ pack(passes(y, i)),
                             1 << (j + chain.INPUTS[q]))
            u, v = (list(chain.sweep(s, p, 10)) for p in scripts)
            self.assertEqual(u[:i], v[:i])
            active = u[i].selector == int(q < 2)
            for k in range(i, 11):
                self.assertEqual(u[k].written != v[k].written, active)

    def test_period_recurrence(self):
        x = chain.seed(1, [], 2406)[6:]
        self.assertEqual(x[89:], bits(direct(pack(x), len(x), 1), len(x) - 89))
        p = [chain.parse("1011/29"), chain.parse("1110/1"), chain.parse("1011")]
        for s in (0, 1):
            j = chain.base(p, len(p))
            start = 2 * len(p)
            y = chain.seed(s, p, j + 1600)
            self.assertEqual(y[j + start:], x[89*len(p) + start:89*len(p) + 1600])

    def test_direct_gate(self):
        for s, a, b in product(range(2), range(2), range(2)):
            x = chain.seed(s, [chain.Command((a, b, 0, 1))], 15)
            y = direct(pack(x), len(x), (1 << len(x)) - 1)
            self.assertEqual(y >> 14, 1 - a*b)
            self.assertEqual(direct(y, len(x), 1), pack(x))

    def test_invalid(self):
        for w in ("01011", "0102", "0101/-3", "1000/"):
            with self.assertRaises(ValueError):
                chain.parse(w)
        with self.assertRaises(ValueError):
            chain.seed(2, [], 5)
        with self.assertRaises(ValueError):
            list(chain.probe(0, [], 0, 1, 0))


if __name__ == "__main__":
    unittest.main()
