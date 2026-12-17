import unittest

from research.compass_growth.counter_race_feedback.compass_growth_counter_race_feedback import visit
from research.compass_growth.counter_race_shorten.compass_growth_counter_race_shorten import compare, family, probe, replay, shorten
from research.compass_growth.counter_race_sum.compass_growth_counter_race_sum import encode


class TestShorten(unittest.TestCase):
    def test_any_cold_amount(self):
        for p, y, k in ((1, 14, 13), (2, 108, 15), (0, 24, 17),
                        (0, 45, 18), (1, 113, 22), (0, 210, 23), (0, 136, 123)):
            sites, path = compare(p, y, k)
            self.assertEqual(max(sites), 5-visit(p, 2+k))
            self.assertIn(len(sites), (1, 2))
            self.assertEqual(path.debits, k//13)
            self.assertEqual(path.zero, visit(p, 2)+286*(1+k//13))

    def test_localized(self):
        p, y, k = 1, 409, 123
        a, b = encode(p, p, y), encode(p, p, k)
        altered = shorten(p, k, a, b)
        self.assertEqual((a.start, a.left, a.right), (altered.start, altered.left, altered.right))
        edits = [i+a.start for i, (v, w) in enumerate(zip(a.data, altered.data)) if v != w]
        self.assertEqual(edits, [4-visit(p, 2+k), 5-visit(p, 2+k)])

    def test_opposite(self):
        result = replay(0, 0, 0)
        self.assertEqual((result.k, result.y), (123, 409))
        self.assertEqual(result.probe, (1688, -106))
        self.assertEqual(result.changed_sites, (-1794,))
        old, new = result.original, result.flipped
        self.assertEqual((old.debits, old.next_tick, old.next_pc), (31, 9609, ("tune", False, 6)))
        self.assertEqual((new.debits, new.next_tick, new.next_pc), (9, 3317, ("tune", True, 7)))
        self.assertEqual(old.at_probe, new.at_probe)
        self.assertEqual(old.credit_reads[:110], new.credit_reads[:110])
        self.assertEqual(old.credit_reads[110][2]^new.credit_reads[110][2], 1)
        self.assertIsNone(old.first)
        self.assertEqual(new.first, 1798)
        self.assertEqual(result.shortened.first, 1804)

    def test_large_singleton(self):
        # p < j is a sufficient condition in the proof. Verify one
        # such seed without replaying every later tick in this test.
        p, j, r = 0, 1, 0
        k, y = family(j, r)
        a, b = encode(p, p, y), encode(p, p, k)
        hi = 5-visit(p, 2+k)
        self.assertNotEqual(a[hi], b[hi])
        self.assertEqual(a[hi-1], b[hi-1])
        self.assertEqual(probe(p, k)[0]+k-12, visit(p, 2+k))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            compare(0, 20, 14)
        with self.assertRaises(ValueError):
            compare(0, 20, 15, flip=True)
        with self.assertRaises(ValueError):
            probe(0, 12)
        with self.assertRaises(ValueError):
            family(-1, 0)
