import itertools
import unittest

from research.quick.clock import quick_clock as clock


class QuickClock(unittest.TestCase):
    def test_chained_nand(self):
        for a, b, c, suffix in itertools.product(range(2), range(2), range(2),
                                                  [0, 0x123456789ABCDEF]):
            words, hits, _ = clock.chain(a, b, c, suffix, 10)
            first = 1 - (a & b)
            self.assertEqual(words[3] & 31, first*3 + c*16)
            self.assertEqual(words[4] & 3, (1 - (first & c))*3)
            self.assertEqual([t for t in hits if t < 32],
                             [23] if not first else [31] if c else [])

    def test_all_programs(self):
        for g, a, b, c in itertools.product(range(16), range(2), range(2), range(2)):
            words, hits, _ = clock.gate(g, a, b, c, 0xFEDCBA98765, 10)
            first = (g >> (a + 2*b)) & 1
            self.assertEqual(words[8] & 3, 3*first)
            self.assertEqual(words[9] & 3, 3*(1 - (first & c)))
            self.assertEqual(63 in hits, not first)
            self.assertEqual(71 in hits, bool(first & c))

    def test_continuous_detector(self):
        words, hits, sums = clock.run(0x2061B, 120)
        self.assertEqual([t for t in hits if t < 160], [31, 71, 111, 159])
        self.assertEqual([w.bit_length() for w in words], [18 + 8*k for k in range(121)])
        self.assertTrue(all(t % 8 == 7 for t in hits))
        self.assertTrue(all(t % 8 == 6 for t in sums))
        self.assertTrue(all(y - x >= 16 for x, y in zip(hits, hits[1:])))
