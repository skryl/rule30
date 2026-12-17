from itertools import product
import unittest

from research.general.five_pulse.five_pulse import (ACT, BACK, BLOCK, FORWARD, WORDS, compile_formula,
                        evaluate, exact_layout, generated, instantiate, replay_gate)


class FivePulseTest(unittest.TestCase):
    def test_independent_switch(self):
        self.assertEqual(BLOCK["B"] ^ BLOCK["C"], 1 << 8)
        self.assertEqual(instantiate(("A", 1, 0, 1, "B"), (0, 1)), "ACBCB")

    def test_physical(self):
        for op, action in ACT.items():
            for s, ans in enumerate(action):
                for extension in range(32):
                    self.assertEqual(replay_gate(op, s, extension), ans)

    def test_layout(self):
        self.assertEqual(exact_layout(""), ((), 5, 4))
        self.assertEqual(exact_layout("C"), ((0,), 2**21, 2**20 + 4))
        with self.assertRaises(OverflowError):
            exact_layout("AC")

    def test_all_permutations(self):
        graph = generated()
        self.assertEqual(len(graph), 120)
        for image, program in graph.items():
            self.assertEqual(image, tuple(evaluate(program, i) for i in range(5)))

    def test_compiler(self):
        f = ("not", ("and", ("and", 0, ("not", 1)), ("and", 2, 3)))
        for rev, perm in enumerate((FORWARD, BACK)):
            p = compile_formula(f, rev)
            self.assertLessEqual(len(p) + 3, 12 * 4**4)
            for v in product((False, True), repeat=4):
                ok = not (v[0] and not v[1] and v[2] and v[3])
                prog = instantiate(p, v)
                for s in range(5):
                    self.assertEqual(evaluate(prog, s), perm[s] if ok else s)
                if not rev:
                    self.assertEqual(WORDS[evaluate(prog)] >> 4, ok)

    def test_errors(self):
        with self.assertRaises(ValueError):
            compile_formula(("bad", 1))
        with self.assertRaises(ValueError):
            replay_gate("D", 0)
        with self.assertRaises(ValueError):
            replay_gate("A", 0, wait=16)
