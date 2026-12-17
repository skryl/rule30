from itertools import product
import unittest

from research.two_feedback.branch.two_feedback_branch import Rule, certificates, compile_board, replay


class BranchTest(unittest.TestCase):
    def test_certificates(self):
        self.assertEqual(len(list(certificates())), 24)

    def test_shared_program(self):
        p = (Rule(0, (3, 0, 1, 2), 12),)
        for y in (0, 2):
            cases = (0, 1) if y == 0 else (y,)
            rows = [compile_board(p, 1, v, pc)[0] for v, pc in product(cases, range(2))]
            self.assertEqual(len({r.data[:-102] for r in rows}), 1)

    def test_script(self):
        rules = (Rule(1, (3, 0, 1, 2), 12), Rule(0, (1, 2, 3, 2), 9))
        for x, y, pc in ((0, 0, 1), (1, 3, 0), (2, 2, 1), (2, 1, 0)):
            row, times = compile_board(rules, x, y, pc)
            tick = 13*((len(row.data)-102)//72)+4
            for edits in ({}, {0: 0}, {x: 1}, {i: i % 2 for i in range(x+1)}):
                trace = replay(row, times, edits)
                v, b = y, pc
                self.assertEqual(len(trace.samples), x+1)
                for n, s in enumerate(trace.samples):
                    self.assertEqual(s.tick, 546*times[n])
                    self.assertEqual(s.pc, b)
                    self.assertEqual(s.x_zero, n == x)
                    self.assertEqual(s.y_small, v <= 1)
                    self.assertEqual(s.first_zero, v == 0)
                    self.assertEqual(s.second_zero, v == 0)
                    b = edits.get(n, b)
                    if n < x:
                        if v > 1:
                            v -= 1
                        else:
                            b, v = divmod(rules[n % 2].transfer[v+2*b], 2)
                accept = (rules[x % 2].accept >> ((v > 0)+2*b)) & 1
                self.assertEqual(trace.hits, (tick,) if accept else ())
