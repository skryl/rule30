from itertools import product
from unittest import TestCase

from research.double.live_grid.double_live_grid import Instruction as I, State
from research.two_reach.overview.two_reach_latch import deadline, replay, script


class LatchProgram(TestCase):
    def test_raw_cut(self):
        p = (I("decX", 0, 1), I("halt"))
        for x, k, yes in ((1, None, True), (2, None, False), (1, 134, False)):
            s = State(0, x, 0)
            r = replay(p, s, 2, compact=False, flip=k)
            w = script(p, s, 2, compact=False)
            self.assertEqual((len(w), r.date, deadline(len(w))), (405, 25848, 24399496))
            self.assertEqual(r.commands, w)
            self.assertEqual(r.hits, (25848,) if yes else ())
            if yes:
                self.assertNotIn(0, r.states[:135])
                self.assertEqual(set(r.states[135:]), {0})

    def test_both_registers(self):
        p = (I("decX", 0, 1), I("decY", 1, 2), I("halt"))
        for pc, x, y, compact in product((0, 1, 2), (0, 2**90), (0, 1), (False, True)):
            s = State(pc, x, y)
            r = replay(p, s, 1, compact=compact)
            self.assertEqual(r.commands, script(p, s, 1, compact=compact))
            self.assertEqual(r.hits, (r.date,) if s.step(p).pc == 2 else ())

    def test_initial_halt(self):
        for op in (I("incX", 0), I("halt")):
            p, s = (op,), State(0, 17, 19)
            r = replay(p, s, 0, compact=False)
            self.assertEqual(len(r.commands), 1)
            self.assertEqual(r.hits, (r.date,) if op.kind == "halt" else ())
