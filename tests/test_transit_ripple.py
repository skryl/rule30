import unittest
from itertools import combinations, product

from research.transit.instruction.transit_instruction import ROOT
from research.transit.ripple.transit_ripple import (ROOTS, Low, decode, encode, intervention, rail, replay,
                            verify_header)
from research.transit.sense.transit_sense import advance
from research.transit.west.transit_west import bits, check


class RippleTest(unittest.TestCase):
    def test_headers(self):
        for values in product(range(2), repeat=5):
            q = Low(*values)
            root, phase = q.origin()
            self.assertIn(root, ROOTS)
            self.assertEqual(Low.observe(advance(root.pack(), 128*phase)), q)
            self.assertEqual(q.step().low, (q.low+q.d) % 4)
            verify_header(q, "python")

    def test_complete_rows(self):
        for a, b, d, low in product(range(2), range(2), range(2), range(4)):
            n = low+4*(a+2*b+d)
            x, mark = encode(a, b, d, n)
            self.assertEqual((x & 1, x.bit_length()), (1, mark+23))
            q, value = decode(x, mark, 3)
            self.assertEqual((q.a, q.b, q.d, value), (a, b, d, n))
            p = q.step()
            y, new_mark = encode(p.a, p.b, p.d, n+d)
            self.assertEqual(new_mark, mark+256)
            self.assertEqual(advance(x << 256, 128), y)

    def test_sparse(self):
        self.assertEqual(rail(ROOTS[0], 6).depth, (7, 9, 11, 12, 15, 16))
        for q in ROOTS:
            replay(q, 4, 6, "python")

    def test_programs(self):
        for q in ROOTS:
            mark = 32
            sites = (mark+4, mark+2, mark, *(mark-d for d in rail(q, 5).depth))
            x = q.pack() << (mark-2)
            seq = []
            for _ in range(257):
                seq.append(sum((x >> pos & 1) << i for i, pos in enumerate(sites)))
                x = advance(x, 128)
            self.assertEqual(len(set(seq[:-1])), 256)
            self.assertEqual(seq[0], seq[-1])
            for n in range(2, 8):
                mask = (1 << n)-1
                table = {}
                for before, after in zip(seq, seq[1:]):
                    op = (before ^ after) >> n & 1
                    self.assertEqual(table.setdefault(before & mask, op), op)
                self.assertEqual(sum(table.values()) % 2, 1)
                for i, j in combinations(range(n), 2):
                    pair = (1 << i) | (1 << j)
                    self.assertTrue(any(
                        sum(table[w | (u << i) | (v << j)]
                            for u, v in product(range(2), repeat=2)) % 2
                        for w in table if not (w & pair)))
            if (ROOT / "orbit_fast").is_file():
                seed = bits(q.pack() << (mark-2), 2*128*256+mark+23)
                check(seed, [(k*128, pos, 1, w >> i & 1)
                             for k, w in enumerate(seq) for i, pos in enumerate(sites)], "auto")

    @unittest.skipUnless((ROOT / "orbit_fast").is_file(), "build orbit_fast for this replay")
    def test_native(self):
        for values in product(range(2), repeat=5):
            verify_header(Low(*values))
        for q in ROOTS:
            replay(q, 6, 8)
            for i in (0, 3, 5):
                self.assertEqual(intervention(q, i), (0, 1))


if __name__ == "__main__":
    unittest.main()
