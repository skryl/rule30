"""Checks for both NOR routing phases and independent inputs."""

import unittest

from research.general.nor_router.nor_router import address, advance, gate, reset_checks, site, visits


class TestNorRouter(unittest.TestCase):
    def test_actual(self):
        left, right = visits(2)
        self.assertEqual((left.tick, left.low), (2144, -2700))
        self.assertEqual((right.tick, right.low), (2178, -3356))
        self.assertEqual(left.selector_inputs, (1, 0))
        self.assertEqual(right.selector_inputs, (0, 0))
        self.assertEqual(left.updated, (0, 1))
        self.assertEqual(right.updated, (1, 0))
        self.assertEqual(left.answers, (1, 0))
        self.assertEqual(right.answers, (0, 1))

    def test_all_inputs_both_phases(self):
        changes = {i: f"{i//2:03b}" for i in range(16)}
        for v in visits(18, changes):
            if v.index in changes:
                self.assertEqual(v.used, tuple(map(int, changes[v.index])))
            self.assertEqual(v.raw, (1, 1, v.index % 2))
            x, y, selector = v.used
            self.assertEqual(v.updated, (x ^ (1 - selector), y ^ selector))
            self.assertEqual(v.answers, (x ^ selector, y ^ (1 - selector)))

    def test_selector_alone(self):
        base = list(visits(4))
        alt = list(visits(4, {0: "111"}))
        self.assertEqual(base[0].updated, alt[0].updated[::-1])
        self.assertEqual(base[1:], alt[1:])

    def test_spacing(self):
        for i in range(100):
            t, low, _ = address(i)
            u, _, high = address(i + 1)
            self.assertLess(high + 3, low - 1)
            self.assertGreater(u - t, 8)

    def test_complete_resets(self):
        self.assertTrue(reset_checks())

    def test_short_stream(self):
        # NorStream and NorSync use separate observations of the same orbit.
        x = 1
        for t in range(600):
            if t >= 49:
                i, k = divmod(t - 49, 16)
                j = -84 - 32*i
                if k == 6:
                    self.assertEqual(gate(x, t, j + 1), (1, 0, 0))
                if k == 7:
                    self.assertEqual(site(x, t, j), 0)
                if k == 9:
                    self.assertEqual(gate(x, t, j + 1), (0, 0, 1))
                if k in (0, 4, 8, 10):
                    self.assertEqual(gate(x, t, j), (int(k != 4), 0, int(k == 4)))
            x = advance(x)


if __name__ == "__main__":
    unittest.main()
