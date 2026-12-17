from collections import Counter
from unittest import TestCase

from research.copper_guard.drop.copper_guard_drop import direct, margins, terminal


class TestGuardDrop(TestCase):
    def test_every_twelve_cell_western_context(self):
        hist = Counter(direct(w, 6) for w in range(1 << 12))
        self.assertEqual(set(hist), set(range(7)))
        self.assertEqual(hist[0], 2048)

    def test_two_paths(self):
        for n in (0, 1, 2):
            for tail in ("0", "111111", "01010000111"):
                hit = terminal(n, tail)
                self.assertEqual(hit.first_lost, 9)
                self.assertEqual(hit.direct_arrival, 31+41*n)
                self.assertEqual(hit.slower_arrival, 72+129*n)
                self.assertEqual(hit.crossed, 21+41*n)

    def test_barrier(self):
        for n in range(16):
            t, direct_bound, protected, due = margins(n)
            self.assertEqual(protected-direct_bound, 79*t)
            self.assertEqual(due-protected, 7*t+201)

    def test_arguments(self):
        with self.assertRaises(ValueError):
            direct(1 << 12, 6)
        with self.assertRaises(ValueError):
            terminal(-1)
