import unittest

from research.watch.program.watch_program import WALL
from research.watch.relay.watch_relay import Layout, aligned_prime, patch, rail, replay


class Relay(unittest.TestCase):
    def test_empty(self):
        self.assertEqual(replay([], value=1).first, 91)
        self.assertEqual(replay([], value=0).stable, 150)

    def test_commands(self):
        for m in (0, 1):
            for q in (0, 1):
                t = replay([(5, m)], value=q, extra=0x57A3)
                self.assertEqual(t.visits[0].new, 1 - (q & m))
                self.assertEqual(t.first, None if q & m else 4501)
                self.assertEqual(t.visits[0].remaining == 0, not (q & m))

    def test_reentry(self):
        stages = [(5, 1), (6, 1), (9, 1)]
        normal = replay(stages, "1?", value=(10, 1, 1))
        self.assertEqual([s.old for s in normal.visits], [1, 0, 1])
        self.assertEqual([s.remaining for s in normal.visits], [2, 0, 4])
        self.assertEqual(normal.first, 25391)
        self.assertEqual(normal.accumulator, ((25290, 0), (25390, 1)))
        changed = replay(stages, "1?", value=(10, 1, 1), change=2)
        self.assertEqual(changed.visits[-1].site, 9767)
        self.assertEqual(changed.visits[-1].remaining, 0)
        self.assertEqual(changed.stable, 25550)
        self.assertIsNone(changed.first)

    def test_moving_change(self):
        stages = [(6, 0), (8, 1), (5, 1), (7, 1)]
        for q in (0, 1):
            a = replay(stages, value=q, extra=(1 << 50) + 459)
            b = replay(stages, value=q, extra=(1 << 50) + 459, change=1)
            self.assertEqual(a.visits[0], b.visits[0])
            self.assertIsNone(a.first)
            self.assertTrue(b.first)
            for x, y in zip(a.visits[1:], b.visits[1:]):
                self.assertEqual(x.new, 1-y.new)
                self.assertEqual(x.remaining == 0, y.remaining >= 2)

    def test_absolute_phase(self):
        for d in range(5, 10):
            stages = [(d, 1), (5, 0)]
            prime = aligned_prime(stages)
            layout = Layout.for_program(stages, "?", prime)
            self.assertIn(prime, range(7, 12))
            self.assertEqual(layout.elapsed % 10, 0)
            self.assertEqual((layout.extent-layout.origin) % 155, 0)
        stages = [(5, 1)]
        i, bits = patch(stages, value=0)
        j, changed = patch(stages, value=1)
        layout = Layout.for_program(stages, "", None)
        self.assertEqual(i, j)
        self.assertEqual(bits[:layout.extent], changed[:layout.extent])
        left = rail(stages, size=layout.extent+155)
        self.assertEqual(left[:layout.extent], bits[:layout.extent][::-1])
        self.assertEqual(left[layout.extent:], WALL)

    def test_limits(self):
        for stages in ([(4, 1)], [(5, 2)]):
            with self.assertRaises(ValueError):
                replay(stages)
        with self.assertRaises(ValueError):
            replay([], value=(6, 0, 0))
        with self.assertRaises(ValueError):
            replay([(5, 0)], change=0)
        with self.assertRaises(ValueError):
            replay([(5, 1)], value=0, change=0)
