import unittest
from itertools import product

from research.general.orbits import orbits
from research.general.rule30.rule30 import Row
from research.watch_head.walk import watch_head_walk as walk


class Walk(unittest.TestCase):
    def test_same_records_distinct_next_bank(self):
        rows = walk.replay(0, 12)[1]
        self.assertEqual([r[0].amounts for r in rows[:5]],
                         [(0, 0), (0, 1), (0, 0), (1, 0), (2, 0)])
        self.assertEqual([rows[i][2:] for i in (0, 2)], [(1, True), (0, True)])
        for h in range(32):
            a, b = walk.state(8*h), walk.state(8*h+2)
            self.assertEqual((a.x, a.y), (b.x, b.y))

    def test_calibration(self):
        self.assertEqual([walk.distance(i) for i in range(10)],
                         [1, 3, 4, 7, 8, 10, 15, 19, 20, 23])
        self.assertEqual([walk.mode(i) for i in range(5)], [1, 1, 1, 1, 0])
        self.assertEqual((walk.reference(0, 3), walk.reference(1, 3)), (0, 1))

    def test_encoding_and_markers(self):
        for x in range(3):
            for y in range(3-x):
                for h in range(2):
                    n = walk.start(x, y, h)
                    self.assertGreater(n, h)
                    self.assertEqual(walk.state(n).amounts, (x, y))
        for n in (0, 2, 3, 12, 57):
            row = walk.seed(n)
            self.assertEqual((row.left, row.right), ('0', '0000010111'))
            self.assertEqual(row.start, -48*(n+1))
            self.assertEqual(row.start+len(row.data), 11)
            self.assertEqual(walk.decode(row), (0, walk.state(n)))

    def test_larger_installed_amounts(self):
        for x, y, h in product(range(16), range(16), range(4)):
            self.assertEqual(walk.state(walk.start(x, y, h)).amounts, (x, y))

    def test_patterns(self):
        for bits in product([0, 1], repeat=4):
            n = 2
            for v in reversed(bits):
                n = walk.put(n, bool(v))
            s = walk.state(n)
            self.assertEqual(s.x, bits[0]+4*bits[2])
            self.assertEqual(s.y, 2*bits[1]+8*bits[3])

    def test_gate(self):
        for a, c, d, x, y in product([0, 1], repeat=5):
            row = Row(f'{y}{x}{d}{c}{a}{a}'+walk.BASE.data, -6,
                      '0', walk.BASE.right)
            _, (actual,) = orbits.sample(row, [(24, 18, 6)])
            after = [y ^ (d if a else c), x ^ (a & (1-d)), d ^ (1-a*c),
                     c ^ (1-a), 1-a, 1-a]
            self.assertEqual(actual, ''.join(map(str, after)))

    def test_parent_release(self):
        for h in (0, 1, 2):
            _, rows = walk.replay(32*h+3, 8)
            self.assertEqual(rows[0][2:], (0, True))
            self.assertEqual(rows[4][2:], (0, False))
            self.assertEqual([rows[i][2] for i in (1, 3, 5, 7)], [0, 1, 1, 0])
            for i in range(1, 5):
                self.assertEqual(rows[i][0].x & 2, 2)
            for i in range(5, 9):
                self.assertEqual(rows[i][0].x & 2, 0)
            self.assertEqual(len({(s.x >> 2, s.y >> 2) for s, *_ in rows}), 1)

    def test_changed_choice(self):
        for k in range(4):
            _, where, dates = walk.diagnose(k)
            d = walk.distance(2*k+2)
            self.assertEqual(where, ((d+1)//2, -(d//2)))
            self.assertEqual(dates, [t << (2*k) for t in [96, 120, 168]])

    def test_fresh_record_nor(self):
        for x, y, edit in product([0, 1], repeat=3):
            self.assertEqual(walk.nor(x, y, bool(edit)),
                             (int(not (x or y)), (x == y) ^ edit))

    def test_all_four_operations(self):
        seq = walk.replay(0, 127)[1]
        for k in range(3):
            self.assertEqual({(b, v) for _, i, b, v in seq if i//2 == k},
                             set(product([0, 1], [False, True])))

    def test_reference(self):
        self.assertEqual(walk.replay(0, 5, 'python')[1], walk.replay(0, 5)[1])
        self.assertEqual(walk.diagnose(0, backend='python')[1:],
                         walk.diagnose(0)[1:])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            walk.start(3, -1, 1)
        with self.assertRaises(ValueError):
            walk.replay(-1)
        with self.assertRaises(ValueError):
            walk.replay(0, -1)
        with self.assertRaises(ValueError):
            walk.diagnose(-1)
        with self.assertRaises(ValueError):
            walk.nor(2, 1)
        with self.assertRaises(ValueError):
            walk.decode(Row('0'))


if __name__ == '__main__':
    unittest.main()
