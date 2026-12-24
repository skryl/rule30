"""Small calculations for the deep-contact return."""

import unittest
from itertools import product

from research.bobbin.relay import bobbin_relay_rail_twin_gated_west_eight_command_return as ret


def cells(x, i, n):
    return tuple((x >> (k+i)) & 1 for k in range(n))


class WestReturnTests(unittest.TestCase):
    def test_commands(self):
        for u, z in product(range(2), repeat=2):
            p = ret.program(u, z)
            self.assertEqual(len(p), 715)
            self.assertEqual((p[0], p[-2], p[-1]), (4+u, 5, 8+z))
            self.assertEqual(set(p[1:-2]), {4})

    def test_first(self):
        for v in range(2):
            a, b = (ret.cmd.transfer(4+u, v << 1024) for u in range(2))
            self.assertEqual(a & 1, 0)
            self.assertEqual(a ^ b, 1)

    def test_relay(self):
        ret.relay()

    def test_return(self):
        for u, v, z in product(range(2), repeat=3):
            number, cone = ret.local(u, v, z)
            self.assertEqual(number, ((950, 55142), (38081, 22930))[u][v])
            pins, adder, out, second = ret.expected(u, v, z)
            self.assertEqual(cells(cone[2], 8, 7), pins)
            self.assertEqual(cone[3] & 255, 21-z)
            self.assertEqual(cells(cone[3], 8, 5), adder)
            self.assertEqual(cells(cone[8], 0, 6), out)
            self.assertEqual(ret.cmd.west.gate(cone[8]), second)

    def test_resident(self):
        for v, z in product(range(2), repeat=2):
            pins = ret.expected(0, v, z)[2]
            self.assertEqual(pins, (z, 1, 0, 1-v, 1, 0))


if __name__ == "__main__":
    unittest.main()
