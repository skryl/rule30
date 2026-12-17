from itertools import product
import unittest

from research.bobbin.logic_branch.bobbin_logic_branch import (
    action, basis, compatible, cycle, demo_feedback, evaluate, prescribed,
    realize, signature,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send


class BranchTests(unittest.TestCase):
    def test_constraints(self):
        for w in product(range(5), repeat=4):
            self.assertTrue(compatible(tuple(send(i, w).ones for i in range(5))))
        self.assertFalse(compatible(((), (), (0,), (), ())))

    def test_pair_projections_and_forbidden_triples(self):
        seen = [set() for _ in range(5)]
        for f in product(range(5), repeat=5):
            rows = tuple((d, (sum(f)+f[i-1]-d) % 5) for i, d in enumerate(f))
            for j in range(1, 5):
                seen[j].add((rows[0], rows[j]))
            for j in (2, 3):
                self.assertNotEqual((rows[0], rows[1], rows[j]), ((0, 0), (0, 0), (0, 1)))
        self.assertEqual([len(s) for s in seen[1:]], [625]*4)

    def test_feedback_ranks(self):
        self.assertEqual([len(basis(4, k).rows) for k in range(1, 5)], [1, 5, 20, 100])

    def test_raw_action(self):
        for depth in (1, 2, 3):
            target = prescribed(depth, 1, 4, demo_feedback)
            self.assertEqual(action(depth, realize(depth, target)), target)

    def test_all_625_continuations(self):
        target = prescribed(4, 1, 4, demo_feedback)
        w = realize(4, target)
        self.assertEqual(signature(w), (1, 4))
        self.assertEqual(evaluate(4, ''.join('x' if r == 0 else 't' for r in w)), target)

    def test_period(self):
        visited, returned = cycle()
        self.assertEqual(len(set(visited)), 25)
        self.assertEqual(len(returned), 100)
        self.assertEqual(signature(returned), (1, 4))

    def test_unavailable_table(self):
        # A transposition cannot be the translation of all five first cursors.
        with self.assertRaises(ValueError):
            realize(1, (1, 0, 2, 3, 4))
