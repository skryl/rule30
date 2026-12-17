from itertools import product
from unittest import TestCase

from research.two_reach.overview.two_reach import evaluate
from research.two_reach.finish.two_reach_finish import SELECT, State, clause, formula, handoff, program, targets, terminal, turns
from research.two_reach.high.two_reach_high import TABLE, bucket, code, tag
from research.two_reach.pair.two_reach_pair import GROW


class FinishTest(TestCase):
    def test_clauses(self):
        for t in (0, 1, 2, 3, 4, 7, 1000000):
            for n in set(range(8)) | set(range(max(0, t-3), t+4)):
                for j in range(5):
                    for a in (-2, 0, min(n, 3)):
                        value = evaluate(SELECT, n-a, 0, clause(t, j, "first", a))
                        self.assertEqual(value, bucket(t, n) == j)

    def test_local_formulas_and_last_pair(self):
        for t in (0, 1, 2, 9):
            for s in (State(0, 0, t), State(0, 1, t), State(0, t+1, t+1)):
                u = s.step(SELECT).step(SELECT)
                j = tag(t, u)
                self.assertTrue(evaluate(SELECT, s.x, s.y, formula(t, 3, s.pc, 1, j)))
                self.assertFalse(evaluate(SELECT, s.x, s.y, formula(t, 3, s.pc, 1, j ^ 1)))
        for p, t, n in product((SELECT, TABLE, GROW), (0, 1, 2, 7), range(3)):
            for q, x, y in product(range(len(p)), (0, 1, t, t+1), (0, 2, t+2)):
                s = State(q, x, y)
                u = s
                for _ in range(n):
                    u = u.step(p)
                goal = (0, 2, 4)
                v = tuple(targets(t, p, tag(t, s), n, goal))
                self.assertEqual(v[code(t, s)], int(u.pc not in goal))

    def test_canonical_timing(self):
        n = turns(1, 3, 0, 2)
        self.assertEqual(n, 104575)
        for x in (0, 1):
            self.assertEqual(sum(1 for _ in program(1, SELECT, State(0, x, 1), 2, (2,))), n)
        for k, w in product((0, 1, 7), (0, 2, 3, 8, 101)):
            a, b = (handoff(n, k, w, q) for q in (False, True))
            u, v = divmod(w+2, 3)
            gap = 129280 * 4**u * 2**v * (k+1)
            self.assertEqual(tuple(x-y for x, y in zip(b, a)), (gap, gap, 0))

    def test_physical_enabled_slot(self):
        for t, j, r, flip in product((1, 2, 10), range(3), (2, 3), (False, True)):
            b = (r == 2) ^ flip
            self.assertEqual(terminal(t, j, r, edit=flip), (0 if b else 2, (b, 1)))
