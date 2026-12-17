"""Finite checks of the period argument. No infinite Wicket assumed."""

import unittest
from pathlib import Path

from research.compass_queue.flare.compass_queue_flare import bit


def periods(rows):
    """Least temporal period up to each successive spatial cut."""
    mask = 0
    for i in range(max(rows).bit_length()):
        mask = 2*mask+1
        yield next(k for k in range(1, len(rows)+1)
                   if all((x ^ rows[(j+k) % len(rows)]) & mask == 0
                          for j, x in enumerate(rows)))


def move(x, n):
    mask = (1 << n)-1
    left = (x << 1 | x >> (n-1)) & mask
    right = x >> 1 | (x & 1) << (n-1)
    return left ^ (x | right)


class TowerTests(unittest.TestCase):
    def test_remove_transients(self):
        for n in range(2, 10):
            for start in range(1 << n):
                history = []
                x = start
                while x not in history:
                    history.append(x)
                    x = move(x, n)
                onset = history.index(x)
                cycle = history[onset:]
                p = len(cycle)
                aligned = cycle[-onset % p]
                for t in range(2*p):
                    self.assertEqual(aligned, cycle[(t-onset) % p])
                    aligned = move(aligned, n)
                prev = 1
                for i, nxt in enumerate(periods(cycle)):
                    self.assertEqual(nxt % prev, 0)
                    if nxt != prev:
                        self.assertGreaterEqual(nxt, 2*prev)
                        self.assertTrue(any((z ^ cycle[(t+prev) % p]) & (1 << i)
                                            for t, z in enumerate(cycle)))
                    prev = nxt

    def test_returning_strip(self):
        source = Path(__file__).resolve().parents[3]/"Rule30"/"CouplerCompactWitness.lean"
        rows = [int(line.split("=>")[1], 16) for line in source.read_text().splitlines()
                if line.startswith("  | ") and "=> 0x" in line]
        cycle = [(x % (1 << 198))*2 + int(bit(1+39*t)) for t, x in enumerate(rows[:-1])]
        self.assertEqual(list(periods(cycle)), [11]*3+[22]*196)
