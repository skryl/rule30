from itertools import product
import unittest

from research.two_feedback.control.two_feedback_control import (
    MAPS, PROGRAMS, Rule, certificates, predicate, replay, schedule, seed, synthesize,
)


class ControlTest(unittest.TestCase):
    def test_compiler(self):
        self.assertEqual(len(PROGRAMS), 60)
        for f in product(range(4), repeat=4):
            parity = f[0] % 2 == f[2] % 2 and f[1] % 2 == f[3] % 2
            rotation = all(f[i] == (i+f[0]) % 4 for i in range(4))
            if not parity or (len(set(f)) == 4 and not rotation):
                with self.assertRaises(ValueError):
                    synthesize(f)
                continue
            w = synthesize(f)
            self.assertTrue(1 <= len(w) <= 7)
            for i in range(4):
                j = i
                for q in w:
                    j = MAPS[q][j]
                self.assertEqual(j, f[i])
        for low, mask in product(range(2), range(16)):
            w = predicate(mask, low)
            self.assertEqual(len(w), 6)
            self.assertEqual(w, synthesize(low+2*((mask >> i) & 1) for i in range(4)))

    def test_gate(self):
        self.assertEqual(len(list(certificates())), 24)

    def test_autonomous(self):
        rules = (Rule(1, MAPS[1], 8), Rule(0, MAPS[0], 4))
        p = schedule(rules, 2)
        self.assertEqual(p.boundaries, (0, 1, 2))
        xs = [seed(p.word, i) for i in range(4)]
        self.assertEqual(len({row.data[:-102] for row in xs}), 1)
        for i, row in enumerate(xs):
            for edit in (None, 0, 1, 2):
                trace = replay(row, len(p.word), edit)
                self.assertEqual(trace.commands, p.word)
                j = i
                for n, q in enumerate(p.word):
                    self.assertEqual(trace.register[n], j)
                    self.assertEqual(trace.flags[n], j == 0)
                    j = MAPS[q][j ^ (2*(n == edit))]
                self.assertEqual(trace.register[-1], j)
                tick = 13*((len(row.data)-102)//72)+4
                self.assertEqual(trace.hits, () if j else (tick,))
