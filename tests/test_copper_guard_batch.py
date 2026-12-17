from unittest import TestCase

from research.copper_guard.batch.copper_guard_batch import FLAG, HEADER, P, calibrated, check, native_input, tune


class TestGuardBatch(TestCase):
    def test_pairs(self):
        for s in range(6):
            for n in (0, 1, 3):
                batch = check(s, n)
                k = batch.rank
                self.assertEqual(k, 108*s+52+12*n)
                self.assertEqual(len(batch.pairs), s+1)
                self.assertEqual(batch.pairs[-1].offset, 0)
                for j, row in enumerate(batch.pairs):
                    self.assertEqual(row.mark, 18*s+6-6*j)
                    self.assertEqual(row.copies, 9*s+5+3*n-3*j)
                    self.assertLess(row.quiet_clock, row.clock)
                    self.assertLessEqual(row.clock, batch.common)
                    self.assertLess(batch.common, row.clock+(1 << k))
                for pattern in (0, 1, 7, 75):
                    def bit(t):
                        return ((t >> (k+1)) ^ ((t*pattern) >> (k-2))) & 1

                    _, p = tune(k, [r.offset for r in batch.pairs], bit)
                    self.assertEqual(p % 4, 1)

    def test_all_short_phases(self):
        # All anti-periodic two-colorings of half-period eight.
        for mask in range(256):
            def bit(t):
                return ((mask >> (t % 8)) ^ (t//8)) & 1

            for offsets in ((1, 2, 0), (3, 6, 0), (49, 14, 0)):
                base, p = tune(2, offsets, bit)
                self.assertIn(base, (0, 8))
                self.assertEqual(p % 4, 1)
                self.assertTrue(all(bit(base+4+p*d) for d in offsets))

    def test_header(self):
        self.assertEqual(HEADER, FLAG*3+"100010000000"+FLAG*4)
        self.assertEqual(P, 1 << 25)
        self.assertEqual(native_input().split()[:2], [str(P), "512"])

    def test_invalid(self):
        for s, n in ((-1, 1), (2, -1)):
            with self.assertRaises(ValueError):
                check(s, n)
        for offsets in ((), (1,), (4, 2, 0), (1, 3, 0)):
            with self.assertRaises(ValueError):
                tune(2, offsets, lambda t: t & 1)
        with self.assertRaises(ValueError):
            calibrated("1 2 3")
