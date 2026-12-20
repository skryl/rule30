"""Independent replay of the two-arm terminal conditions."""

from itertools import product
import unittest

from research.bobbin.logic_return.bobbin_logic_return_tail_clock import (
    UNIT, candidates, fronts, permits, row, send, spell,
)


class Clock(unittest.TestCase):
    def test_normalization(self):
        for w in product(range(5), repeat=4):
            for d in range(5):
                t = tuple(map(int, spell(d, w)))
                for p in range(5):
                    self.assertEqual(send(p, t),
                                     ((p+d) % 5, tuple((p+i) % 5 for i in w)))

    def test_frontiers(self):
        paths = list(fronts())
        self.assertEqual([s for s, _ in paths], [
            '3213002004', '3213034241', '3213034243', '3213034440', '3213034444',
            '4034444132', '4034444133', '4034444444',
        ])
        for s, x in paths:
            a = UNIT*5
            for p in map(int, '3'+s):
                a = row(p, a)
            self.assertEqual(x, a)
            self.assertEqual(a.count('3') % 5, 0)
            self.assertGreater(len(a), len(UNIT))

    def test_two_live_branches(self):
        for m in range(4):
            self.assertEqual(list(candidates(m)), [])
        seeds = list(candidates(4))
        self.assertEqual(seeds, [(4, w) for w in
                                ('0121', '0122', '0211', '2121', '2211', '2244')])
        for d, w in seeds:
            t = spell(d, w)
            self.assertEqual([s for s, x in fronts() if s[0] == '4' and permits(t, s, x)],
                             ['4034444444'])


if __name__ == '__main__':
    unittest.main()
