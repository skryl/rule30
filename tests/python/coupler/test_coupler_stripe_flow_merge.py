import unittest
from dataclasses import replace

from research.coupler.stripe_select.coupler_stripe_flow_merge import (
    Plan, SEED, after, compile_pair, ray, replay,
)


class FlowMergeTest(unittest.TestCase):
    def test_columns(self):
        for a in range(16):
            for b in range(16):
                h = ray(a, b, 31)
                self.assertEqual(h & 1, 0)
                for t in range(4):
                    self.assertEqual(((h >> t) ^ (h >> (t+1))) & 1, ((a | b) >> t) & 1)
                for t in range(5):
                    self.assertEqual(after(h, t), next(j+1 for j in range(t, 6) if not h >> j & 1))

    def test_layout(self):
        plan = compile_pair(-7, 12, 15, ticks=64, layers=24)
        self.assertEqual(plan, Plan(-7, 12, 15, "11001111", 10, 27))
        row = plan.initial()
        self.assertEqual([row[j] for j in range(32)], [SEED >> j & 1 for j in range(32)])
        self.assertFalse(any(row[j] for j in range(-7, 0)))
        self.assertEqual([row[-8-j] for j in range(8)], list(map(int, plan.data)))
        self.assertEqual(row[-16], 0)
        found = replay(plan, [12, 13, 14, 15], 32, "python")
        self.assertEqual((found.site, found.replies, found.after), (10, (1, 0, 1, 1), 19))

    def test_all_starts(self):
        for tick, gap in ((0, 0), (1, 1), (20, 7), (76, 21), (129, 48)):
            with self.subTest(tick=tick, gap=gap):
                plan = compile_pair(-7, tick, tick + gap, ticks=600, layers=384)
                report = replay(plan, range(tick, tick + gap + 1), 32, "python")
                self.assertGreater(report.after, 0)
                self.assertEqual(report.site, report.tick - report.transfers - 7)
                self.assertGreaterEqual(report.tick, tick + gap)

    def test_wrong_meeting(self):
        plan = compile_pair(-7, 12, 15, ticks=64, layers=24)
        with self.assertRaises(AssertionError):
            replay(replace(plan, tick=26), [12, 15], backend="python")
        with self.assertRaises(ValueError):
            compile_pair(-7, 12, 15, ticks=64, layers=3)
        with self.assertRaises(ValueError):
            compile_pair(-7, 12, 15, ticks=16, layers=64)
        with self.assertRaises(ValueError):
            replay(plan, [12, 13], backend="python")
