from itertools import product
from unittest import TestCase

from research.double.live_grid.double_live_grid import Instruction as I
from research.double_tape_pent.circuit.double_tape_pent_circuit import START, formula, global_stage, install, replay, schedule
from research.two_feedback.five.two_feedback_five import evaluate
from research.two_reach.first.two_reach_first import release


class StationaryCircuit(TestCase):
    def test_formula(self):
        for a, b, want in product(range(2), repeat=3):
            f = ("both", ("atom", "a"), ("neg", ("atom", "b")))
            bits = formula(f, {"a": a, "b": b}.__getitem__)
            self.assertEqual(evaluate(bits, 3 if want else 0) == 0, (a and not b) == want)

    def test_live_pin(self):
        words = [formula(("atom", 0), lambda _: b) for b in range(2)]
        for old, new in product(range(2), repeat=2):
            trace = replay(words[old], override=words[new])
            self.assertEqual(trace.original, words[old])
            self.assertEqual(trace.low, tuple(evaluate(words[new][:k], 3) == 0
                                              for k in range(1, len(words[new])+1)))
            self.assertEqual(trace.hit, bool(new))
        with self.assertRaises(ValueError):
            replay(words[0], override=())

    def test_request(self):
        a = install((), False)
        b = install((), True)
        self.assertEqual([a.row.start+i for i, (u, v) in
                          enumerate(zip(a.row.data, b.row.data)) if u != v], [-2])
        self.assertEqual(a.hits(), [6566])
        self.assertEqual(b.hits(), [])

    def test_stage_positions(self):
        p = (I("decX", 0, 1), I("halt"))
        t = release(1, 1)-1
        for x in (0, 1, 2**100):
            bits, stops = schedule(p, 0, x, 0, 2)
            self.assertEqual(tuple(evaluate(bits[:k], 3) == 0 for k in stops),
                             (False, x == 0, x <= 1))
            stage = global_stage(p, 0, x, 0, t)
            self.assertEqual(evaluate(START + stage, 3) == 0, x == 0)
