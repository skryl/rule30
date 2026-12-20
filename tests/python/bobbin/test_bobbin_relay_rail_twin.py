import unittest

from research.bobbin.relay import bobbin_relay_rail_twin as twin
from research.bobbin.relay.bobbin_relay_rail_count import scans


class TestTwin(unittest.TestCase):
    def test_mixed(self):
        program = ["A+", "B+", "B+", "A-", ".", "B-", "B-"]
        row = twin.image(program)
        _, out = twin.read(row, len(program))
        self.assertEqual([(s.a, s.b) for s in out],
                         [(0, 0), (1, 0), (1, 1), (1, 2), (0, 2), (0, 2), (0, 1), (0, 0)])
        self.assertEqual(out, twin.read(row, len(program), "python")[1])
        for s in out:
            t, x = s.front
            u, y = s.rear
            n = 26+2619*s.step
            self.assertEqual((t-x, u-y), (n-1, n-1))
            self.assertEqual(u, (1 << n) - 16 - 315*s.step)
        # Check a nonzero rear value by independent row-by-row inverse scans.
        n = 26+2*2619
        y = scans(int(row.data[-n:], 2), n, 15*(1+21*2)+1)
        self.assertEqual(y >> (n-1), 0)
        self.assertEqual(scans(y, n, 15) >> (n-1), 1)

    def test_repeating_hold(self):
        a = twin.image(["B+", "A+"])
        b = twin.image(["B+", "A+", ".", ".", "."])
        for i in range(-len(b.data)-30, 2):
            self.assertEqual(a[i], b[i])
        self.assertEqual(twin.read(b, 5)[1][-1], twin.State(5, 1, 1))

    def test_operand(self):
        for b in (False, True):
            self.assertEqual(twin.choice(b)[1], b)
            self.assertEqual(twin.choice(b, "python")[1], b)

    def test_redirect(self):
        for b in (False, True):
            _, seen = twin.retained(b, 4)
            _, edited = twin.retained(not b, 4, edit=True)
            self.assertEqual(seen, edited)
            self.assertEqual([(v.count, v.bit) for v in seen],
                             [(2+(11+b)*j, b) for j in range(5)])

    def test_lengths(self):
        with self.assertRaises(ValueError):
            twin.read(twin.image(["A+"]), 2)
        with self.assertRaises(ValueError):
            twin.image(["?"])
        with self.assertRaises(ValueError):
            twin.retained(True, -1)


if __name__ == "__main__":
    unittest.main()
