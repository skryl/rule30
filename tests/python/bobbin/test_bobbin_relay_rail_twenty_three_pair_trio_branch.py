import unittest

from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_trio_branch import (
    IDLE, install, observe, origin, probe, reference, widths,
)


class TestTrioBranch(unittest.TestCase):
    def replay(self, i, n, ops):
        row = install(i, n, ops)
        self.assertEqual(len(row.left), 632)
        self.assertEqual(row.left, IDLE)
        self.assertEqual(row.right, "0")
        self.assertGreaterEqual(row.start, 1)
        self.assertEqual(row.start+len(row.data)-1, origin(i, n, len(ops)))
        self.assertEqual([row[-j] for j in range(632)], list(map(int, IDLE)))
        _, readings = observe(row, i, n, ops, idle=3)
        expected = reference(i, ops)
        self.assertEqual(readings, expected+[expected[-1]]*2)
        return readings

    def test_raw_branches(self):
        # The first zero assignment changes a later generated pin.
        ops = [(2, 0), 1, -1, (0, 1)]
        zero = self.replay(0, 2, ops)
        positive = self.replay(3, 2, ops)
        self.assertEqual([int(r.pin) for r in zero[:5]], [0, 0, 0, 1, 0])
        self.assertEqual([int(r.pin) for r in positive[:5]], [1, 1, 0, 0, 1])

    def test_unbounded_shift_range(self):
        self.replay(23, 2, [-1, 1, 1, 0, -1])

    def test_zero_budget(self):
        self.replay(1, 0, [-1, (0, 0)])
        self.replay(0, 0, [])

    def test_clock_and_ray(self):
        self.assertEqual(widths(2), (4800, 7132))
        grid = [probe(0, 2, 1, j) for j in range(3)]
        self.assertEqual(grid[0][0], 456)
        self.assertEqual(tuple(b-a for a, b in zip(grid[0], grid[1])),
                         (4800, -2332, 0))
        self.assertEqual(tuple(b-a for a, b in zip(grid[1], grid[2])),
                         (408, -224, 0))

    def test_outside_domain(self):
        for op in [-2, 2, (3, 0), (1, 2), (-1, 1)]:
            with self.assertRaises(ValueError):
                install(0, 2, [op])
        # Installation does not precompute the legality of a decrement.
        install(0, 0, [-1])
        with self.assertRaises(ValueError):
            reference(0, [-1])


if __name__ == "__main__":
    unittest.main()
