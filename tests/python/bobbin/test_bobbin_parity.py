"""A full Boolean table sampled during an actual generated high's wait."""

import unittest

from research.bobbin.parity.bobbin_parity import (
    HALF, P, READ, SIGNATURE, SIZE, WRITE, record,
)


class Parity(unittest.TestCase):
    def test_phases(self):
        r = record()
        self.assertEqual(r.signature, SIGNATURE)
        self.assertEqual(r.signature.bit_count(), 151)
        self.assertEqual(r.counts[0], 24623)
        self.assertEqual(sum(r.counts) % 2, 1)
        self.assertEqual(r.taps[4], 21)
        self.assertEqual(r.taps[11], 8)
        self.assertEqual(r.taps[15], 0)

    def test_all_assignments(self):
        r = record()
        self.assertEqual(len(r.visits), SIZE)
        self.assertEqual(sum(v.toggle for v in r.visits), r.counts[0])
        for label, v in enumerate(r.visits):
            self.assertEqual(v.label, label)
            self.assertTrue(WRITE <= v.tick < v.tick + 1 <= READ)
            self.assertEqual((v.tick - WRITE) % P, 0)
        self.assertEqual(WRITE + HALF, max(v.tick for v in r.visits) + P)

    def test_masks(self):
        r = record()
        for mask in [1 << i for i in range(15)] + [3, 0x4751, SIZE - 1]:
            for old in (None, 0, 1):
                x, y = r.witness(mask, old)
                self.assertEqual(x.label ^ y.label, mask)
                self.assertEqual((x.toggle, y.toggle), (0, 1))
                if old is not None:
                    self.assertEqual((x.old, y.old, x.new, y.new), (old, old, old, 1 - old))

    def test_range(self):
        r = record()
        for bad in (0, -1, SIZE):
            with self.assertRaises(ValueError):
                r.witness(bad)


if __name__ == "__main__":
    unittest.main()
