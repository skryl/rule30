import unittest
from itertools import product

from research.quick_library.rank import quick_library_rank as rank


class Rank(unittest.TestCase):
    def test_literal_bits(self):
        for c, d in product((0, 1), repeat=2):
            x = rank.entrance(rank.show((c, d)))
            self.assertEqual((x[3], x[2], x[1]), (c, d, d))
            self.assertTrue(all(x[j] == rank.field(j) for j in range(-50, 1)))
            self.assertTrue(all(x[j] == rank.field(j) for j in range(15, 65)))
            self.assertEqual(sum(x[5+j] << j for j in range(10)), 0x30f)

    def test_unaltered_probes(self):
        _, observed = rank.replay(diagnostic=True)
        self.assertEqual([x.stop for x in observed], [3, -1, 3, -2, 3, -1, 3, -5])
        self.assertEqual([x.carry for x in observed], [0, 1]*4)
        self.assertEqual([x.total for x in observed], [0]*8)

    def test_equal_and_unequal_entrance(self):
        for c, d in product((0, 1), repeat=2):
            _, seen = rank.replay(rank.show((c, d)), rounds=4)
            for i, row in enumerate(seen):
                x, y = c ^ (i%2), d ^ (i%2)
                self.assertEqual((row.start, row.inputs), (1152*i, (x, y)))
                self.assertEqual(row.writes, (1-x, 1-y))
                self.assertEqual((row.carry, row.total), (x & y, x ^ y))
                if c != d:
                    self.assertEqual(row.stop, 2 if x else 3)

    def test_causal_comparisons(self):
        _, stops = rank.comparisons()
        self.assertEqual(stops[142][0], 3)
        self.assertEqual(stops[718], (2, 3)*3)
        self.assertEqual(stops[759], (1, 3)*3)

    def test_four_bit_coverage(self):
        _, n = rank.check()
        self.assertEqual(n, 832)

    def test_arriving_comparison(self):
        _, result = rank.receiver(diagnostic=True)
        self.assertEqual((result.ray, result.start), (-1466, 904))
        self.assertEqual((result.load, result.write), ((1, 0, 1, 1), (0, 0, 0, 1)))
        self.assertEqual(result.prior, (0, 1, 0, 1))

    def test_independent_replay(self):
        for f, args in [(rank.receiver, ('011', 113, 9, '0110', True)),
                        (rank.replay, ('10', 3)), (rank.comparisons, (3,))]:
            self.assertEqual(f(*args, backend='python')[1], f(*args)[1])

    def test_invalid(self):
        for f, args in [(rank.replay, ('0',)), (rank.replay, ('11', 0)),
                        (rank.receiver, ('101', 107)), (rank.receiver, ('101', 108, 13)),
                        (rank.receiver, ('101', 108, 2, '100')), (rank.comparisons, (0,))]:
            with self.assertRaises(ValueError):
                f(*args)


if __name__ == '__main__':
    unittest.main()
