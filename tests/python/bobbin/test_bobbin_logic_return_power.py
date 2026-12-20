from itertools import product
from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return_power import (
    alive, ordinary, powers, root,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send


class PowerTests(TestCase):
    def test_literal_histories(self):
        for u in ((0,), (4,), (1, 2), (3, 4), (3,), (4, 0, 3)):
            for n in range(4):
                histories = list(product(range(5), repeat=n))
                self.assertEqual(ordinary(n, u), sum(alive(u, s) for s in histories))
                self.assertEqual(powers(n, u),
                                 sum(alive(u*5**n, s) for s in histories))

    def test_minimum_and_symmetry(self):
        for u in product(range(5), repeat=2):
            if u == (3, 3):
                continue
            a = powers(4, u)
            self.assertGreaterEqual(a, root(4))
            self.assertEqual(a, powers(4, u*2))
            self.assertEqual(a, powers(4, u[::-1]))

    def test_ratio(self):
        self.assertEqual((root(8), ordinary(8, (0,))), (198593, 151779))

    def test_four_fails(self):
        v = (4,)*5
        for p in map(int, '3422000122024441114444332430334'):
            q, v = send(p, v)
            self.assertEqual(q, p)
        self.assertEqual(v, (3,))
