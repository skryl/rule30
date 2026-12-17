"""Short independent checks of the finite spatial repetition argument."""

import unittest
from itertools import product

from research.compass_queue.flare.compass_queue_flare import bit
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def inverse(word, last):
    """Supply two right neighbors and solve for every preceding bit."""
    row = list(last)
    for y in reversed(word):
        row.append(y ^ (row[-1] | row[-2]))
    return row[::-1]


class WakeTests(unittest.TestCase):
    def test_controller(self):
        gaps = []
        for phase in range(143):
            prefix = "".join(bit(phase-i) for i in range(32, 0, -1))
            self.assertIn("010", prefix)
            gaps.append(32-prefix.rindex("010"))
        self.assertEqual(max(gaps), 32)

    def test_inverse(self):
        for source in product(range(2), repeat=5):
            a, b, c, d, e = source
            if (a ^ (b | c), b ^ (c | d), c ^ (d | e)) == (0, 1, 0):
                self.assertEqual(a, 1)

    def test_periods(self):
        ratios = set()
        for p in range(1, 9):
            for pattern in product(range(2), repeat=p):
                word = pattern*12
                sync = "010" in "".join(map(str, word))
                for last in product(range(2), repeat=2):
                    row = inverse(word, last)
                    q = next(k for k in range(1, 5)
                             if row[:8*p] == row[k*p:(8+k)*p])
                    ratios.add(q)
                    if sync:
                        self.assertEqual(q, 1)
        self.assertEqual(ratios, {1, 2, 3})

    def test_known_east(self):
        for word in ("1"*144, "110"*58, "00100010"*26,
                     "".join(bit(j) for j in range(572))):
            for last in product(range(2), repeat=2):
                data = "".join(map(str, inverse(tuple(map(int, word)), last)))
                _, rows = sample(Row(data), [(1, 1, len(word))])
                self.assertEqual(rows[0], word)
