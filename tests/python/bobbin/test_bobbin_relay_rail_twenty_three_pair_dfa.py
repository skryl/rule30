from itertools import product
from random import Random
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_dfa import (
    prepare, probes, window,
)


class TestDfa(TestCase):
    def test_all_tables(self):
        for table in product(range(4), repeat=4):
            for i in range(4):
                # Load i, exercise the table and test equality with the
                # expected output by a final physical permutation.
                j = table[i]
                finish = tuple((x-j) % 4 for x in range(4))
                row = prepare([(i,)*4, table, finish])
                flags = f"1{int(i==0)}{int(j==0)}1"
                self.assertEqual(probes(row, 3)[1], flags, (table, i))

    def test_programs(self):
        rng = Random(1503)
        for length in (0, 2, 13, 32):
            maps = [tuple(rng.choices(range(4), k=4)) for _ in range(length)]
            row = prepare(maps)
            self.assertEqual(len(row.data), 30+1503*length)
            self.assertEqual((row.left, row.right), ("0", "0"))
            state = 0
            expected = "1"
            for table in maps:
                state = table[state]
                expected += str(int(state == 0))
            self.assertEqual(probes(row, length)[1], expected)
            self.assertEqual(probes(row, length//2)[1], expected[:length//2+1])
            if length <= 2:
                self.assertEqual(probes(row, length, backend="python")[1], expected)

    def test_indices(self):
        self.assertEqual(window(0), (15, -11, 1))
        self.assertEqual(window(2), (2019, -1013, 1))
        for table in ((1, 2, 3), (4, 2, 2, 0), (-1, 0, 1, 2)):
            with self.assertRaises(ValueError):
                prepare([table])
        with self.assertRaises(ValueError):
            probes(prepare([]), -1)
        with self.assertRaises(ValueError):
            window(-1)
