"""Local recognition of a deeper scan, including equal durations."""

from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_depth_crossing import (
    Detection, replay, table,
)


class DepthCrossingTests(TestCase):
    def test_same_lag(self):
        # The first two depths differ even though both scans take four ticks.
        self.assertEqual(replay(0)[1], Detection(8192, 16388, 7, 8, (1, 1, 1, 0), 1, 0))
        # A later depth-seven scan is shallower than depth eight. It must
        # be rejected, even though it reaches its marker at the same lag.
        self.assertEqual(replay(1)[1], Detection(16384, 32772, 8, 10, (0, 1, 0, 1), 0, 1))

    def test_simultaneous(self):
        a = replay(1)[1]
        b = replay(0, visit=1)[1]
        self.assertEqual((a.contact, a.next_depth), (b.contact, b.next_depth))
        self.assertNotEqual(a.depth, b.depth)
        self.assertEqual(replay(0, visit=16)[1].inputs, replay(0)[1].inputs)

    def test_table(self):
        for rank in (0, 1):
            _, rows = table(rank)
            for r in rows:
                u, x, y, z = r.inputs
                self.assertEqual(r.changed, u & (x == y))
                self.assertEqual(r.changed, u & (1 ^ r.next_answer))
                self.assertEqual(bool(u), r.next_depth == r.depth+1)

    def test_bounds(self):
        with self.assertRaisesRegex(ValueError, "horizon"):
            replay(0, horizon=3)
        with self.assertRaises(ValueError):
            replay(1, bits=(0, 2, 1, 0))
        with self.assertRaises(ValueError):
            replay(1, visit=-1)
