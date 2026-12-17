import unittest
from itertools import product

from research.two.barrington import two_barrington as b
from research.two_feedback.five import two_feedback_five as five
from research.two_reach.overview import two_reach as reach
from research.double.live_grid.double_live_grid import Instruction, State
from research.double.live_paths.double_live_paths import read


def eval_formula(f, env):
    if f[0] == "zero":
        return False
    if f[0] == "atom":
        return env[f[1]]
    if f[0] == "neg":
        return not eval_formula(f[1], env)
    return eval_formula(f[1], env) and eval_formula(f[2], env)


class Compiler(unittest.TestCase):
    def test_cycle_tables(self):
        atom = ("atom", "a")
        for i, n, x, s in product(range(6), range(2), range(2), range(5)):
            w = tuple(x if isinstance(k, tuple) else k for k in b.script(atom, i, n))
            self.assertEqual(five.execute(w, s), b.CYCLES[i][s] if n != x else s)
            self.assertEqual(five.execute(map(int, b.FIXED[i]), s), b.CYCLES[i][s])

    def test_conjunctions(self):
        a, c = ("atom", "a"), ("atom", "c")
        forms = [("zero",), ("neg", ("zero",)), a, ("both", a, c)]
        forms += [("neg", ("both", f, ("neg", g))) for f, g in product(forms, repeat=2)]
        for f in forms:
            self.assertLessEqual(b.count(f)+2, 13*4**reach.rank(f))
            self.assertLessEqual(b.count(f), 10*4**reach.depth(f)+1)
            for x, y, want in product((False, True), repeat=3):
                env = {"a": x, "c": y}
                w = tuple(b.commands(f, env.__getitem__, want))
                self.assertEqual(len(w), b.count(f))
                self.assertEqual(five.execute(w) == 0, eval_formula(f, env) == want)

    def test_physical_alarm(self):
        f = ("both", ("atom", "X"), ("neg", ("atom", "Y")))
        self.assertEqual((b.count(f), b.deadline(f)), (29, 5140945))
        for x, y in product((False, True), repeat=2):
            w = tuple(b.commands(f, {"X": x, "Y": y}.__getitem__))
            for edit in (None, 0):
                r = five.replay(w, edit=edit)
                self.assertEqual(r.commands, w)
                self.assertEqual(r.hits, (r.date,) if (x and not y) == (edit is None) else ())

    def test_general_machine(self):
        p = (Instruction("decX", 0, 1), Instruction("halt"))
        f = reach.trim(reach.formula(len(p), 0, 1))
        for x in (0, 9):
            w = tuple(b.commands(f, lambda a: read(p, x, 3, a)))
            self.assertEqual(len(w), b.count(f))
            self.assertEqual(five.execute(w) == 0, State(0, x, 3).step(p).pc == 1)

    def test_unexpanded(self):
        f = reach.formula(2, 0, 2)
        self.assertEqual(b.count(f), 27801648795)
        self.assertLessEqual(b.count(f)+2, 13*4**reach.bounds(2, 2)[1])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            b.count(("invalid",))
        with self.assertRaises(ValueError):
            tuple(b.compile(("zero",), 2))


if __name__ == "__main__":
    unittest.main()
