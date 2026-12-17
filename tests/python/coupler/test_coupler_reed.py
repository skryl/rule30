import unittest
from itertools import combinations, product

from research.copper.flag.copper_flag import plate
from research.coupler.echo.coupler_echo import mounted
from research.coupler.reed.coupler_reed import INDICES, SAMPLES, WORD, observe, replay
from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS


class TestReed(unittest.TestCase):
    def test_lookback(self):
        self.assertEqual(len(WORD), 638)
        self.assertEqual(observe(WORD), 637)
        self.assertEqual(observe(WORD, full=True), 637)
        self.assertEqual(len(SAMPLES), 10)
        for i in range(638):
            x = WORD[:i] + str(1-int(WORD[i])) + WORD[i+1:]
            self.assertEqual(observe(x), None if 637-i in SAMPLES else 637)
            self.assertIsNone(observe(x, full=True))

    def test_anchors(self):
        # All 40 nonstation columns in all 13 rotations.
        words = set()
        for v in COLUMNS[1:41]:
            for _ in range(13):
                words.add(v)
                v = (v >> 1) | ((v & 1) << 12)

        def rejects(indices):
            mask = sum(1 << i for i in indices)
            return all((v ^ CLOCK) & mask for v in words)

        self.assertTrue(rejects(INDICES))
        self.assertFalse(any(rejects(c) for c in combinations(range(13), 6)))

    def test_flag(self):
        for b, backend in product(range(2), ("auto", "python")):
            row = plate(b, backend)
            want = None if b else 976
            self.assertEqual(replay(row, backend=backend)[1:], (want, want))
            want = 976 if b else None
            self.assertEqual(replay(row, backend=backend, flip=(0, 31))[1:], (want, want))

    def test_nand(self):
        for a, b in product(range(2), repeat=2):
            row = mounted(9, a, b)
            want = None if a and b else 978
            self.assertEqual(replay(row)[1:], (want, want))
            if want is not None:
                self.assertEqual(replay(row, flip=(43, 8))[1:], (None, None))

    def test_assignments(self):
        # The contact row has two input cells. The eastern tail is free.
        for a, b in product(range(2), repeat=2):
            row = mounted(9, a, b)
            for u, v in product(range(2), repeat=2):
                flips = [(0, site) for site, flip in ((31, a ^ u), (29, b ^ v)) if flip]
                want = None if u and v else 978
                self.assertEqual(replay(row, flips=flips)[1:], (want, want))
        row = mounted(9, 1, 1)
        self.assertEqual(replay(row, flip=(2, 29))[1:], (978, 978))
