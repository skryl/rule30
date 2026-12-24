"""Autonomous western control tested without any live interventions."""

import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_west_eight_command as cmd


class WestCommandTests(unittest.TestCase):
    def test_input(self):
        for op in (-1, 10):
            with self.assertRaises(ValueError):
                cmd.launch([op], 0)
        with self.assertRaises(ValueError):
            cmd.launch([], -1)
        with self.assertRaises(ValueError):
            cmd.replay([], 0, -1)
        with self.assertRaises(ValueError):
            cmd.decode(0, -1)

    def test_headers(self):
        self.assertEqual(len(set(cmd.headers())), 60)
        self.assertEqual([sum(cmd.transfer(m, w) & 1 for w in range(256))
                          for m in range(10)],
                         [0, 256, 12, 244, 52, 204, 197, 59, 28, 228])

    def test_patch(self):
        for ops in ([], [0], [5, 6, 3, 4], list(range(10))):
            a = cmd.launch(ops, 0)
            b = cmd.launch(ops, 753)
            bound = 5+545*len(ops)
            self.assertLessEqual(-a.start, bound)
            for i in range(bound+130):
                self.assertEqual(a[-1-i], b[-1-i])
                if i >= bound:
                    self.assertEqual(a[-1-i], int(cmd.west.PERIOD[(i-5) % 65]))

    def test_orbits(self):
        for ops in ([], [0, 1], [6, 2, 5, 9]):
            for w in (0, 873):
                _, trace = cmd.replay(ops, w, 5, "python")
                self.assertEqual(cmd.decode(trace[len(ops)], len(ops)), (tuple(ops), w))

    def test_polarity(self):
        for m in range(0, 10, 2):
            for x in (0, 1, 23, 982, 2**512+5):
                self.assertEqual(cmd.transfer(m, x) ^ cmd.transfer(m+1, x), 1)

    def test_separation(self):
        _, a = cmd.replay([4, 7, 2, 8, 3], 917, 7, "python")
        _, b = cmd.replay([4, 7, 3, 0, 1], 917, 7, "python")
        self.assertEqual(a[:3], b[:3])
        for j in range(3, 13):
            self.assertEqual((a[j] ^ b[j]).bit_length(), 1+9*(j-3))


if __name__ == "__main__":
    unittest.main()
