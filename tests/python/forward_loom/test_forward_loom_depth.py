import unittest
from itertools import product

from research.compass_queue.overview.compass_queue import launch
from research.forward_loom.balance.forward_loom_balance import score
from research.forward_loom.depth.forward_loom_depth import plan, raw, script
from research.forward_loom.phase.forward_loom_phase import boundary
from research.general.sparse_tag.sparse_tag import PROGRAM, source


class DepthTest(unittest.TestCase):
    def test_independent(self):
        for m, n in product(range(7), repeat=2):
            word = raw(m, n, 0)
            p = plan(len(word))
            commands = script(word)
            self.assertEqual(script(raw(m, n, 1)), commands)
            self.assertEqual(len(commands), 5*(len(word)//14)+1)
            for bit in (0, 1):
                row = raw(m, n, bit)
                self.assertEqual(source(row).mark is not None, m != n or bool(bit))
                self.assertEqual(boundary(launch(0, row)+p.age), m == n and bool(bit))
                self.assertEqual(score(commands, bit) != 2*(len(word)//14), m != n or bool(bit))
            t, pin, edge = p.layout(len(word), 0)
            self.assertLess(t, pin)
            self.assertLess(pin, edge)
            self.assertEqual(p.layout(len(word), 1), (t, pin-288, edge-954))

    def test_rounds(self):
        for m in [0, 1, 2, 3, 5, 7, 11, 15, 23, 31, 63, 127]:
            pos = raw(m, m, 1)
            neg = raw(m, m, 0)
            p = plan(len(pos))
            self.assertEqual(p.gap, launch(0, pos)-launch(0, neg))
            self.assertEqual(len(pos), 28*(m+1))
            self.assertEqual((p.core+1) << p.rounds, m+1)
            self.assertEqual(p.core % 2, 0)
            trace = source(pos)
            self.assertEqual(trace.mark, p.index)
            self.assertEqual(len(trace.rounds), p.rounds + 2)
            self.assertEqual(source(neg).end, "cycle")
            for bit, word in enumerate((neg, pos)):
                # Stream the history rather than retaining the full tape at every step.
                end = []
                for i, state in enumerate(PROGRAM.states(word, p.index)):
                    if i >= p.index-2:
                        end.append(state)
                sample = launch(0, word)+p.age
                if bit:
                    self.assertEqual(end[2], (3, p.payload))
                    self.assertEqual(sample, launch(3*p.index, p.payload))
                else:
                    self.assertEqual(end[0][0], 1)
                    self.assertTrue(end[0][1].startswith("1"))
                    self.assertLess(launch(3*(p.index-2), end[0][1]), sample)
                    self.assertLess(sample, launch(3*(p.index-1), end[1][1]))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            plan(13)
        with self.assertRaises(ValueError):
            raw(0, 0, 2)
