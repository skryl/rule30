"""Literal western transport and independent operations on the running register."""

import unittest
from itertools import product

from research.bobbin.relay import bobbin_relay_rail_twin_gated_west_eight_link as link
from research.bobbin.relay.bobbin_relay_rail_twin_gated_west_eight_loop import compile_cycle


class LinkTests(unittest.TestCase):
    def test_stock(self):
        phase, = compile_cycle((8,))
        self.assertEqual((phase.lead, phase.period), ("", link.STOCK))

    def test_contacts(self):
        self.assertEqual(tuple(map(len, link.masks())), (53, 11, 8, 8, 11, 6, 6))

    def test_launch(self):
        x = link.launch(0, 1, 0, 1, 129)
        n = link.duration(0)
        self.assertEqual(8*(n+3), 1097744)
        for k in list(range(90))+list(range(9*n-1, 9*n+150)):
            value = x[-1-k]
            if 9*n <= k < 9*n+27:
                self.assertEqual(value, link.body(1, 0, 1) >> (k-9*n) & 1)
            else:
                self.assertEqual(value, int(link.STOCK[k % 67]))
        self.assertEqual([x[i] for i in range(8)], [1, 0, 0, 0, 0, 0, 0, 1])

    def test_literal_cells(self):
        for u, v, z in product(range(2), repeat=3):
            x = link.body(u, v, z)
            actual = tuple(x >> i & 1 for i in (8, 17, 21, 26))
            self.assertEqual(actual, (u, v, 1-v, z))
            self.assertEqual(x ^ link.body(1-u, v, z), 1 << 8)
            self.assertEqual(x ^ link.body(u, 1-v, z), 0x220000)
            self.assertEqual(x ^ link.body(u, v, 1-z), 1 << 26)

    def test_third_operand(self):
        for u, v, e in product(range(2), repeat=3):
            x = link.triple_body(u, v, e)
            self.assertEqual(tuple(x >> i & 1 for i in (8, 12, 14, 17, 27, 28)),
                             (1-u, 1-u, 1-u, v, e, e))
            self.assertEqual(x ^ link.triple_body(u, v, 1-e), 3 << 27)
        self.assertEqual(8*(link.duration(0)+2)+1, 1097737)

    def test_backward_column(self):
        for t in range(1, 7):
            for a, b, y in product(range(2**t), range(2**t), range(2)):
                c = link.previous(a, b, y, t)
                self.assertEqual(c ^ (a | b), (c >> 1) | (y << (t-1)))

    def test_trajectory(self):
        self.assertEqual(len(link.cycle()), 32)

    def test_small_alignment(self):
        for u, v, w in product(range(2), range(2), [0, 129, 2**91-1]):
            name, cells = link.check(link.long_seed(u, v, w), 7, u, v, 0, "python")
            self.assertEqual(name, "python")
            self.assertEqual(cells[-1] & 1, u & v)

    def test_series(self):
        name, steps, width = link.series(8, 313, "python")
        self.assertEqual(name, "python")
        self.assertEqual(width, (313).bit_length()+9*(steps+12))


if __name__ == "__main__":
    unittest.main()
