from itertools import product
from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return_solver import Tables, solve
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send


def literal(text, path):
    w = tuple(map(int, text))
    out = 0
    for i in path:
        j, w = send(i, w)
        out = 5*out+j
    return out


def replay(pool, w, path):
    out = 0
    for i in path:
        out = 5*out+(i+pool.threes[w]) % 5
        w = pool.sweep(i, w)
    return out


class SolverTests(TestCase):
    def test_permutations(self):
        for vector in (False, True):
            tables = Tables(4, vector)
            for text in ('', '0', '3', '4', '31430', '230022'):
                expected = [literal(text, p) for p in product(range(5), repeat=4)]
                perm = tables.word(text)
                self.assertEqual(list(perm), expected)
                self.assertTrue(tables.same(tables.join(perm, tables.inverse(perm)),
                                            tables.identity))

    def test_replay_all_histories(self):
        ans = solve('40X2X', 'X310', 4)
        self.assertEqual(ans.updates, 15)
        self.assertLessEqual(ans.updates, (5**4-1)//4)
        pool = ans.pool
        x = ans.word
        left = pool.join(pool.leaf('40'), x, pool.leaf('2'), x)
        right = pool.join(x, pool.leaf('310'))
        for i, path in enumerate(product(range(5), repeat=4)):
            self.assertEqual(replay(pool, x, path), ans.action[i])
            self.assertEqual(replay(pool, left, path), replay(pool, right, path))

    def test_prescribe_target_and_compare_depths(self):
        for count in (1, 2, 3, 4, 6):
            left = '1' + 'X40'*count
            a = solve(left, '313', 2, False)
            b = solve(left, '313', 3)
            self.assertEqual(a.action, tuple(x//5 for x in b.action[::5]))
            tables = Tables(3, False)
            got = tables.fill([tables.word(s) for s in left.split('X')], b.action)
            self.assertEqual(got, tables.word('313'))

    def test_inverse_and_cutoffs(self):
        self.assertEqual(solve('4XX', 'X', 0).action, (0,))
        a = solve('4XX', 'X', 5)
        self.assertEqual(a.pool.length[a.word], 5**5-1)
        self.assertEqual(a.updates, 1)
        for args in [('XXX', 'XXX', 3), ('X', 'XXXXXX', 2), ('5', 'X', 2), ('0', 'X', -1)]:
            with self.assertRaises(ValueError):
                solve(*args)
