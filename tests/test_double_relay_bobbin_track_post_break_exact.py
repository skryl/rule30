"""Check every approach phase and the first firing under fresh eastern data."""
from unittest import TestCase

from research.double_relay_bobbin_track.post_break.double_relay_bobbin_track_post_break import MARK, replay, stock


class Exact(TestCase):
    def test_all_last_three_hops(self):
        for hops in (1, 2, 3):
            for t in range(11):
                free = max(0, t-3*hops)
                for suffix in range(1 << free):
                    start = -3*hops-11-t
                    cells = [stock(j) if j < -1 else
                             0 if j == -1 else (suffix >> j) & 1
                             for j in range(start, start+11+2*t)]
                    for _ in range(t):
                        cells = [a ^ (b | c)
                                 for a, b, c in zip(cells, cells[1:], cells[2:])]
                    self.assertEqual(len(cells), 11)
                    code = sum(b << i for i, b in enumerate(cells))
                    n = 11-max(0, t-3)
                    self.assertNotEqual(code % (1 << n), MARK % (1 << n))

    def test_exact_early_and_late(self):
        for launch in (0, 440, 1320):
            for hops in (4, 5, 6, 20, 40, 120, 240):
                due = launch + 11*hops
                z = replay(due+30, at=-3*hops,
                           requests=(*range(220, launch, 440), launch),
                           interfere=True)
                self.assertEqual(z.marks[0], due)
