"""Verify all matrix programs on both basis vectors, plus binary source replays."""
from itertools import product
import unittest

from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_linear import (
    State, compile_matrix, replay, substitute, weighted,
)


class LinearTests(unittest.TestCase):
    def test_all_matrices(self):
        seen = set()
        for a, b, c, d in product(range(5), repeat=4):
            if (a*d-b*c) % 5 == 0:
                with self.assertRaises(ValueError):
                    compile_matrix(a, b, c, d)
                continue
            p = compile_matrix(a, b, c, d)
            seen.add(p)
            for x, u, v in [('0', a, c), ('1', b, d)]:
                t = substitute(x, p)
                self.assertEqual((u, v), (t.count('0') % 5, t.count('1') % 5))
        self.assertEqual(len(seen), 480)

    def test_binary_branch(self):
        endings = State(1, (1, 4)), State(3, (0, 3))
        for w, b in product(('', '00101', '10110010'*9), (0, 1)):
            p = ('as', 'm')
            r = replay(w, b, p, endings)
            s = tuple(2*int(i) for i in substitute(w, p[b]))
            self.assertEqual(r.state, State(endings[b].write, s+endings[b].ones))

    def test_matrix_binary(self):
        w = '00110010'
        p = compile_matrix(2, 1, 4, 3)
        result = replay(w, 1, ('', p))
        a, c = (result.state.ones.count(i) % 5 for i in (0, 2))
        x, y = w.count('0'), w.count('1')
        self.assertEqual((a, c), ((2*x+y) % 5, (4*x+3*y) % 5))

    def test_grouped(self):
        for w in ('', '0', '1', '101000', '00010101'*11):
            res = weighted(w, State(4, (3, 2)))
            self.assertEqual(res.state, State(4, (0,)*(2*w.count('0')+w.count('1'))+(3, 2)))

    def test_invalid(self):
        for bad in [('0', 1, ('',)), ('02', 1, ('s', 'a')), ('01', 0, ('b', 's'))]:
            with self.assertRaises(ValueError):
                replay(*bad)
