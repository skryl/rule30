from itertools import product
from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.two_reach.overview.two_reach import evaluate
from research.two_reach.pair.two_reach_pair import GROW, LOOP, I, State, formula, low, observe, raw, tag, toy, update


FAST = INVERSE_EXE.is_file() and EXE.is_file()


class PairTest(TestCase):
    def test_both_instructions(self):
        ops = tuple(I(op, r, t) for op in ("incX", "incY", "decX", "decY", "halt")
                    for r, t in product(range(2), repeat=2))
        for p in product(ops, repeat=2):
            for x, y in product((0, 1, 2, 3, 4, 31, 600), repeat=2):
                s = State(0, x, y)
                u = toy(tag(s), low(s))
                v = s.step(p).step(p)
                w = u.step(p).step(p)
                self.assertEqual((s.step(p).pc, v.pc), (u.step(p).pc, w.pc))
                self.assertEqual((v.x-x, v.y-y), (w.x-u.x, w.y-u.y))
                self.assertEqual(update(p, tag(s), low(s)), low(v))

    def test_fields(self):
        programs = (LOOP, GROW, (I("decY", 0, 1), I("incX", 0)), (I("halt"),))
        for p in programs:
            for i in range(3 if len(p) <= 2 else 2):
                guards = [formula(len(p), 0, i, k) for k in range(4*len(p))]
                for x, y in product((0, 1, 2, 3, 100), repeat=2):
                    t = State(0, x, y)
                    for _ in range(2*i):
                        t = t.step(p)
                    self.assertEqual([k for k, f in enumerate(guards) if evaluate(p, x, y, f)],
                                     [tag(t)])

    def test_transfer_and_reload(self):
        s = State(0, 0, 1)
        for j in range(60):
            for k in range(j+1):
                sender, receiver = j-k, k+1
                expected = (State(3, receiver, sender) if j & 1
                            else State(0, sender, receiver))
                self.assertEqual(s, expected)
                v = update(GROW, tag(s), low(s))
                if k == j and j % 2 == 0:
                    self.assertEqual((low(s), v, update(GROW, tag(s), 3)), (2, 3, 0))
                self.assertEqual((v ^ low(s)) != 3, k == j)
                s = s.step(GROW).step(GROW)
                self.assertEqual(v, low(s))

    @skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_light_cone(self):
        s = State(0, 0, 1)
        values = raw(GROW, s)
        edited = raw(GROW, s, edit=0)
        self.assertEqual(observe(GROW, s, values), (s, State(2, 0, 1), State(3, 1, 1)))
        self.assertEqual((values[0], values[-1], edited[-1]), (2, 3, 0))
