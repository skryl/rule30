import unittest

from research.double_relay_bobbin_track.quiet_anchor_wave.double_relay_bobbin_track_quiet_anchor_wave import (
    TWO, board, common, depth, history, replay, seed
)
from research.watch.ray.watch_ray import hop


class WaveTest(unittest.TestCase):
    def test_all_choices(self):
        for k in (*range(32), 200, 1000):
            n = depth(k)
            for a, b in TWO:
                u = seed(k, a, b, z=0xC3DEADBEEF)
                self.assertEqual(history(u, n), ((0, 1), (1, 1))*(n//2))
                for _ in range(n-1):
                    u = hop(u)
                self.assertEqual(u & 7, 1+2*(1-b)+4*a)
                self.assertEqual(hop(u) & 1, (1-a) & b)

    def test_two_pins(self):
        origin = board(5, 12, 0, 0, 0xBABE)
        for a, b in TWO:
            q = board(5, 12, a, b, 0xBABE)
            self.assertEqual(origin.start, q.start)
            self.assertTrue(q.data.startswith(common(5, 12).data))
            self.assertEqual(len(origin.data), len(q.data))
            changed = {q.start+i for i, v in enumerate(q.data) if v != origin.data[i]}
            self.assertEqual(changed, {p for p, v in zip((5165, 5172), (a, b)) if v})

    def test_physical(self):
        for a, b in TWO:
            report = replay(5, 12, a, b, 0xBABE)
            self.assertEqual(report.inputs, (5165, 5172))
            self.assertEqual(report.operands, (35, 5137, f"1{1-b}{a}"))
            self.assertEqual(report.launch, (36, 5138))
            self.assertEqual(report.due, 12879)
            for (r, s), first in zip(TWO, report.first):
                self.assertEqual(first, 12879 if a == r and b != s else None)

    def test_varying_lengths(self):
        for k, d, z in ((0, 0, 0), (1, 2, 3), (33, 20, 1 << 83)):
            report = replay(k, d, 0, 1, z)
            self.assertEqual(report.first, (report.due, None, None, None))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            seed(-1, 0, 0)
        with self.assertRaises(ValueError):
            seed(2, 0, 2)
        with self.assertRaises(ValueError):
            seed(2, 0, 1, -5)
        with self.assertRaises(ValueError):
            board(1, 3, 1, 0)


if __name__ == "__main__":
    unittest.main()
