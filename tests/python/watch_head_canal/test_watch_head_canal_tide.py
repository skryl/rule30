from itertools import product
import unittest

from research.watch_head_canal.tide.watch_head_canal_tide import batch, check


class TideTests(unittest.TestCase):
    def test_passes_and_payload(self):
        samples = list(batch("010", 5))
        self.assertEqual(len({s[0] for s in samples}), 1)
        self.assertEqual(len({s[4] for s in samples}), 6)
        self.assertEqual(len({s[5] for s in samples}), 1)
        for expected, (size, depth, index, tape, _, _) in enumerate(samples):
            self.assertEqual(depth, expected)
            self.assertEqual(index, size+56*(1 << depth)+14*depth+3)
            self.assertEqual(tape, "10000100000")

    def test_distinct_appointments(self):
        samples = [s for xs in product("01", repeat=4) for s in batch("".join(xs), 2)]
        self.assertEqual(len({s[4] for s in samples}), 48)
        self.assertEqual(len({s[0] for s in samples}), 1)

    def test_general_ratio(self):
        for n in range(24):
            size, d, _, _, _, _ = check("10", n)
            self.assertEqual(size, 14*(4*(n+1)+4))
            self.assertEqual(((n+1) >> d) % 2, 1)
