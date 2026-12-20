from itertools import product
from random import Random
import unittest

from research.bobbin.relay.bobbin_relay_rail_count import (
    assembled, previous_mask, read, seed, stream,
)
from research.bobbin.relay.bobbin_relay_shadow import previous


class Counter(unittest.TestCase):
    def test_parallel_prefix(self):
        rng = Random(30)
        for width in range(1, 11):
            for x in range(1 << width):
                self.assertEqual(previous_mask(x, width), previous(x, width)[0])
        for width in (17, 32, 63, 64, 127, 163, 250, 1025, 4097):
            x = rng.getrandbits(width)
            self.assertEqual(previous_mask(x, width), previous(x, width)[0])

    def test_read_generated_contacts(self):
        self.assertEqual(stream("11101110"), [0, 1, 2, 3, 0, 1, 2, 3, 0])
        self.assertEqual(stream("11101110", flip=3), [0, 1, 2, 3, 4, 5, 6, 7, 0])
        self.assertEqual(stream("11101110", flip=5), [0, 1, 2, 3, 0, 1, 0, 1, 0])

    def test_operand_and_query_disjoint(self):
        for n in (0, 1, 3, 6):
            for i, q in product(range(n+1), repeat=2):
                self.assertEqual(assembled(n, i, q), seed(n, i, q))

    def test_fixed_output(self):
        for n in (0, 1, 2, 3):
            for i in range(n+1):
                for q in range(i+1):
                    self.assertEqual(read(n, i, q), int(i == q))
