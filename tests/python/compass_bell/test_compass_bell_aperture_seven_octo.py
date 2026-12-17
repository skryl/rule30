from itertools import combinations, product
import unittest

from research.compass_bell.seven_octo.compass_bell_aperture_seven_octo import MASKS, PROGRAMS, encode, replay, source


class EightReadStates(unittest.TestCase):
    def test_literal_patches(self):
        for p, q in combinations(MASKS, 2):
            self.assertFalse(p & q)
        n, g = 9, 182
        row = encode(n, 0, 0, 0, g)
        clock, data = source(n, 0, 0, 0, g)
        for bits in product(range(2), repeat=3):
            other = encode(n, *bits, g)
            size, new = source(n, *bits, g)
            self.assertEqual(size, clock)
            delta = sum(bit*mask for bit, mask in zip(bits, MASKS))
            changed = {15*n+1+j for j in range(23) if (delta >> j) & 1}
            self.assertEqual({row.start+j for j, (x, y) in
                              enumerate(zip(row.data, other.data)) if x != y}, changed)
            self.assertEqual({j+row.start-1 for j, (x, y) in
                              enumerate(zip(data, new)) if x != y}, changed)

    def test_distinct_transmissions(self):
        for n in (6, 35):
            rows = [replay(n, *bits) for bits in product(range(2), repeat=3)]
            self.assertEqual(len({r.first for r in rows}), 8)
            self.assertEqual(len({r.instructions for r in rows}), 8)
            for r in rows:
                self.assertEqual(r.rounds, n-5)
        for g in (0, 23, 255):
            for bits in product(range(2), repeat=3):
                self.assertEqual(replay(14, *bits, g).rounds, 9)

    def test_all_maps(self):
        self.assertEqual(len(set(PROGRAMS)), 256)
        for g in range(256):
            for a, b, c in product(range(2), repeat=3):
                i = a+2*b+4*c
                result = replay(6, a, b, c, g)
                self.assertEqual(result.first, 589 if (g >> i) & 1 else None)
                self.assertEqual(result.instructions[0], 216 if a+b+c < 2 else 201)


if __name__ == "__main__":
    unittest.main()
