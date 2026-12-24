"""Independent literal runs and unknown-time decoding on the original Bobbin source."""

import unittest
from itertools import product

from research.bobbin.logic_return.bobbin_logic_return_cycler_twin_pulse_scan import (
    decode,
    decode_queue,
    literal,
    queue,
    replay,
)


class PulseScanTest(unittest.TestCase):
    def test_delay_and_decode(self):
        for size in range(4):
            for digits in product(range(6), repeat=size):
                counts = list(digits)
                self.assertEqual(decode_queue(queue(counts)), counts)
        self.assertEqual(queue([0]), "11111")
        self.assertEqual(queue([3]), "11111333")

    def test_quiet(self):
        rows = list(replay(literal(1, [0, 5, 10]), 12))
        for i, rest in enumerate(([0, 5, 10], [5, 10], [10], [])):
            self.assertEqual(rows[2*i].labels, "22" + queue(rest))
        self.assertTrue(all(r.rear == 1 and r.first_double is None for r in rows))

    def test_independent_readout(self):
        for y, quiet, n, suffix in product(
            (0, 3), ([], [5], [0, 10]), (3, 4, 8, 14), ([], [0], [3, 1])
        ):
            counts = quiet + [n] + suffix
            grow = n % 5 == 3
            step = 3 if grow else 2
            t = 2 * len(quiet) + 2
            rows = list(replay(literal(y, counts), t + 4 * step))
            self.assertTrue(all(r.first_double is None for r in rows[:t+1]))
            for i in range(len(quiet) + 1):
                self.assertEqual(rows[2*i].labels, "2" * (y + 1) + queue(counts[i:]))
            for j in range(5):
                row = rows[t + step * j]
                self.assertEqual(row.rear, 4 if grow else 0)
                self.assertEqual(decode(row.rear, row.labels), (y, j if grow else None, suffix))
            self.assertEqual(rows[-1].first_double is not None, grow)

    def test_malformed(self):
        with self.assertRaises(ValueError):
            decode_queue("11133")
        with self.assertRaises(ValueError):
            decode(4, "00034")
        with self.assertRaises(ValueError):
            literal(1, [-1])


if __name__ == "__main__":
    unittest.main()
