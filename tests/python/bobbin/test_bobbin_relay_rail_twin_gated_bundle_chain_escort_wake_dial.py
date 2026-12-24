"""Direct modular pin tests, trajectory nesting and chart calibration."""

from itertools import product
from random import Random
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_wake_dial import (
    dimensions, east, first, packet, read, rightmost,
)


def strip(head, width, ticks):
    mask = (1 << width)-1
    for _ in range(ticks):
        yield f"{head & mask:0{width}b}"
        head = ((head << 1 | head << 2) ^ head) & mask


class TestEscortWakeDial(TestCase):
    def test_antiperiod(self):
        rng = Random(91)
        for _ in range(30):
            rows = list(strip(rng.randrange(1 << 60), 60, 2049))
            for delay in (1, 15, 30, 60, 77, 120, 240):
                if rows[delay] == rows[0]:
                    self.assertEqual(rows[:100], rows[delay:delay+100])
                    continue
                pos = rightmost(rows[0], rows[delay])
                for t in range(100):
                    self.assertEqual(rightmost(rows[t], rows[t+delay]), pos)
                if rows[2*delay] != rows[0]:
                    self.assertGreater(rightmost(rows[0], rows[2*delay]), pos)

    def test_complete(self):
        bits = list(strip(0x1123740c821, 46, 1025))
        for r in range(7):
            size = 1 << r
            offsets = [rightmost(bits[0], bits[1 << j]) for j in range(r)]
            for start in (0, 13, 31, 169):
                for stride in (1, 3, 5):
                    chart = [packet(bits[start+stride*k], offsets) for k in range(size)]
                    self.assertEqual(len(set(chart)), size)
                    for i, j in product(range(size), repeat=2):
                        self.assertEqual(read(chart, chart[i], chart[j]), (j-i) % size)

    def test_direct(self):
        g, d = 1191078146, 4314
        self.assertEqual(3*dimensions(g, d)[1] % 4, 2)
        bits = list(strip(0x1123740c821, 5, 36))
        for t in range(8):
            for k in range(10):
                a, b = bits[t], bits[t+2*k]
                self.assertEqual(packet(a, [3]) == packet(b, [3]), k%2 == 0)
                self.assertEqual(packet(a, [3, 4]) == packet(b, [3, 4]), k%4 == 0)
        self.assertEqual(east(500), 12186)
        self.assertEqual(east(501), 15118)
        self.assertEqual(first(5, 1, 1), 1234335)

    def test_invalid(self):
        for a, b in [("", ""), ("1", "1"), ("01", "2"), ("11", "1")]:
            with self.assertRaises(ValueError):
                rightmost(a, b)


if __name__ == "__main__":
    main()
