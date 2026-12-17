import unittest

from research.watch.far.watch_far import PATTERN, commands, countdown, load, move, pack, replay
from research.watch.program.watch_program import plan


class TestFar(unittest.TestCase):
    def test_wall(self):
        for x in (1, 3, 11, 157, (1 << 180) + 5):
            states = countdown(12, x)
            self.assertEqual(states[0], (0, 12, x))
            for k, (t, n, y) in enumerate(states):
                self.assertEqual((t, n), (30*k, 12-k))
                self.assertEqual(y.bit_length(), x.bit_length() + 42*k)
                if k >= 2:
                    self.assertIn(y % 8192, PATTERN)
        self.assertEqual(countdown(0, 1), [(0, 0, 1)])

    def test_gate(self):
        for g in range(16):
            for i in range(4):
                a, b = i % 2, i // 2
                q = (g >> i) & 1
                x = load(g, a, b, extra=0xB15)
                self.assertEqual((x >> 8) & 3, i)
                for d in (0, 3):
                    t = 30*d + 90
                    result = replay(g, a, b, d, d, extra=0xB15)
                    self.assertEqual(result.visits[0], (0, d+2, x))
                    self.assertEqual(result.visits[2][2] & 8191, PATTERN[q])
                    self.assertEqual(result.accumulator, ((t, q ^ (d & 1)),))
                    if q ^ (d & 1):
                        self.assertEqual((result.first, result.stable), (t + 1, None))
                    else:
                        self.assertEqual((result.first, result.stable), (None, t + 60))

    def test_compare(self):
        for d, r, t in ((1, 0, 61), (0, 1, 60), (17, 4, 181), (9, 16, 330)):
            result = replay(8, 1, 1, d, r, "1100?-")
            self.assertEqual((result.first, result.stable, result.accumulator), (t, None, ()))
            self.assertEqual(len(plan(commands(r, "1100?-"))), 30*r + 750)

    def test_continue(self):
        result = replay(6, 1, 0, 100, 100, "1?0-1?")
        self.assertEqual(result.first, 3591)
        self.assertEqual(result.accumulator,
                         ((3090, 1), (3190, 0), (3290, 0), (3390, 1), (3490, 0), (3590, 1)))

    def test_change(self):
        for a in (0, 1):
            original = replay(8, a, 1, 7, 7)
            for j in range(7):
                altered = replay(8, a, 1, 7, 7, change=j)
                self.assertEqual(original.visits[:2+j], altered.visits[:2+j])
                self.assertEqual(original.visits[2+j][2] ^ altered.visits[2+j][2], 8)
                self.assertEqual({original.first, altered.first}, {None, 301})
                self.assertEqual({original.stable, altered.stable}, {None, 360})

    def test_invalid(self):
        for args in ((-1, 0), (0, -1)):
            with self.assertRaises(ValueError):
                pack(*args)
        with self.assertRaises(ValueError):
            move(2)
        with self.assertRaises(ValueError):
            load(16, 0, 0)
        with self.assertRaises(ValueError):
            replay(5, 0, 0, 1, 2, change=0)
        with self.assertRaises(ValueError):
            replay(5, 0, 0, 2, 2, change=2)
        with self.assertRaises(ValueError):
            replay(5, 0, 0, 1, 1, "x")
