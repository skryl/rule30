from itertools import product
from unittest import TestCase

from research.double.live_grid.double_live_grid import Instruction as I, State
from research.double.live_paths.double_live_paths import read
from research.two_feedback.five.two_feedback_five import evaluate
from research.two_reach.first import two_reach_first as first
from research.two_reach.pool import two_reach_pool as pool


class FirstTest(TestCase):
    def test_one_and_only_one_live_clause(self):
        horizon = 4
        batches = [tuple(first.batch(2, 0, h)) for h in range(horizon+1)]
        self.assertEqual([len(v) for v in batches], [1, 6, 2, 2, 2])
        self.assertLessEqual(sum(map(len, batches)), len(pool.pool(2, 0, horizon)))
        for p in product(pool.catalog(2), repeat=2):
            for x, y in product((0, 1, 4), repeat=2):
                hits = [i for i, b in enumerate(batches) for tests in b
                        if all(read(p, x, y, atom) for atom in tests)]
                s, expected = State(0, x, y), []
                for i in range(horizon+1):
                    if p[s.pc].kind == "halt":
                        expected.append(i)
                        break
                    s = s.step(p)
                self.assertEqual(hits, expected)

    def test_both_registers_and_cumulative_budget(self):
        p = (I("decX", 1, 0), I("decY", 0, 2), I("halt"))
        pins, stops = first.schedule(3, 0, 3)
        self.assertLessEqual(len(pins), first.unit(3)*pool.cap(3, 3)+8)
        for x, y in product((0, 2**80), (0, 1)):
            w = first.issue(pins, p, x, y)
            self.assertEqual([evaluate(w[:k], 4) for k in stops],
                             [4, 4]+[0 if x and not y else 4]*2)

    def test_dense_extension_and_every_later_polarity(self):
        p = (I("decX", 0, 1), I("halt"))
        pins, stops = first.schedule(2, 0, 2)
        self.assertEqual(stops, (12, 364, 796))
        w = first.issue(pins, p, 0, 99)
        self.assertEqual(first.dense(w).data[-57*stops[1]-8:],
                         first.dense(w[:stops[1]]).data)
        # The early edit is made before HALT. The late edit follows it.
        for flip, packets, bits in ((None, (4, 0, 0), (0, 1, 1)),
                                    (0, (0, 1, 1), (1, 0, 0)),
                                    (1, (4, 3, 3), (0, 0, 0))):
            trace = first.replay(w, stops, flip)
            self.assertEqual(trace.commands, w)
            self.assertEqual(tuple(trace.states[i] for i in stops), packets)
            self.assertEqual(trace.answers, bits)

    def test_global_dispatch(self):
        h = 1
        t = first.release(1, h)-1
        pins = tuple(first.global_pins(t))
        self.assertGreater(len(pins), 2)
        for pc, x in product(range(2), (0, 1)):
            p = (I("decX", 0, 1), I("halt"))
            w = first.global_issue(pins, p, pc, x, 0)
            self.assertEqual(evaluate(w, 4), 0 if pc == 0 and x == 0 else 4)
        other = first.global_issue(pins, (I("halt"),), 0, 0, 0)
        self.assertEqual(evaluate(other, 4), 4)
        self.assertEqual(tuple(first.global_pins(0)), (1, 1))
        self.assertEqual(tuple(first.global_pins(first.release(0, 0)-1))[-2:], (1, 1))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            first.schedule(2, 2, 0)
        with self.assertRaises(ValueError):
            first.dense((3,))
        with self.assertRaises(ValueError):
            first.replay((0,), (1,), 1)
        with self.assertRaises(ValueError):
            tuple(first.global_pins(-1))
