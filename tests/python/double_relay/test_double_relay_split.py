from itertools import product
from unittest import TestCase

from research.double_relay.split.double_relay_split import ALARM, SITE, inspect, location, replay, seed
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row


class SplitTest(TestCase):
    def test_disjoint_inputs(self):
        for x, y in product(range(3), repeat=2):
            row = seed(x, y)
            self.assertEqual(len(row.data), 56+512*x+2048*y)
            self.assertEqual(row.start, -35-2048*y)
            self.assertEqual((row.left, row.right), ("10", "0"))
            self.assertEqual(row.data[20-row.start:], "0"*(512*x)+"1")
            self.assertEqual(row.data[:20-row.start], seed(0, y).data[:-1])
            self.assertEqual(row[19-512*y], 1)
            self.assertEqual(inspect(row, 1+512*max(x, y)), ("first", x, y))

    def check_trace(self, result, x, y, first_pass):
        self.assertEqual(result.first, 512*x+7 if x < y else None)
        self.assertEqual(len(result.live), 2*(min(x, y)-first_pass+1))
        for n, i in enumerate(range(first_pass, min(x, y)+1)):
            before, after = result.live[2*n:2*n+2]
            self.assertEqual(before, (512*i, "first", x-i, y-i))
            self.assertEqual(after, (512*i+1, "last" if x == i else "second",
                                     max(x-i-1, 0), y-i))
            a, b = int(x == i), int(y == i)
            self.assertEqual(result.gates[n], (512*i, a, b, a & (1-b), a ^ b, a | b))

    def test_all_joint_outcomes(self):
        for x, y in ((0, 0), (0, 2), (3, 0), (1, 3), (3, 3), (4, 2), (4, 5)):
            result = replay(x, y, tail="110100101"*80, quiet=256, backend="python")
            self.check_trace(result, x, y, 0)

    def test_every_local_east_tail(self):
        # At tick 13, even the rightmost locked cell has no input past site 25.
        for q in range(1 << 6):
            row = Row(seed(0, 0).data[:-1]+f"{q:06b}", -35, "10", "11100")
            _, hit = first(row, ALARM, 26, site=SITE, backend="python")
            _, (lock,) = sample(row, [(13, -100, 113)], backend="python")
            self.assertEqual(lock, "10"*56+"1")
            self.assertIsNone(hit)

    def test_shorter_head_inside_passage(self):
        for s, t in ((0, 0), (1, 0), (1, 512), (2, 34), (2, 511),
                     (3, 513), (4, 1001), (5, 2048)):
            result = replay(6, 4, edit=(s, t), backend="python")
            self.check_trace(result, s, 4, (t+511)//512)

    def test_force_and_defer_actual_gate(self):
        for x, y, i, wait, raw in ((2, 2, 0, 7, 0), (3, 2, 1, 7, 0),
                                  (0, 2, 0, 8, 1), (2, 3, 2, 8, 1)):
            row = seed(x, y)
            t = 512*i+1
            _, (gate,) = sample(row, [(t, 19, 1)], backend="python")
            self.assertEqual(int(gate), raw)
            _, hit = first(row, ALARM, t+9, site=SITE, flip=(t, 19), backend="python")
            self.assertEqual(hit, 512*i+wait)

    def test_any_insertion_tick(self):
        row = seed(2, 2)
        for t in (0, 1, 17, 99, 377, 510, 511, 512, 513, 518):
            _, hit = first(row, ALARM, 520, site=SITE, flip=location(1, t), backend="python")
            self.assertEqual(hit, 519)

    def test_invalid(self):
        for x, y in ((-1, 1), (1, -1), (1.2, 0)):
            with self.assertRaises(ValueError):
                seed(x, y)
        for edit in ((3, 0), (-1, 0), (0, 1), (1, 513)):
            with self.assertRaises(ValueError):
                replay(3, 2, edit=edit)
        with self.assertRaises(ValueError):
            seed(0, 0, tail="2")
        with self.assertRaises(ValueError):
            inspect(seed(1, 1), 1)
        with self.assertRaises(ValueError):
            location(0, 8)
