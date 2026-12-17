from unittest import TestCase

from research.double.live_mirror import double_live_mirror as mirror
from research.double.live_grid.double_live_grid import Instruction as I, State, span


def blocks(program, horizon, state):
    """Fast clock-only check with direct bead arithmetic, no orbit claim."""
    n = len(program)
    b = mirror.table(program, horizon, state.pc)
    c = mirror.rails(n, horizon, *state)
    for j in range(0, len(b), span(n)):
        u = [v == "1" for v in b[j:j+span(n)]]
        v = [w == "1" for w in c[j:j+span(n)]]
        yield mirror.read(n, u[:7], v[:2], [a and d for a, d in zip(u, v)])


class MirrorTest(TestCase):
    def test_physical_branch(self):
        p = (I("decX", 0, 1), I("halt"))
        trace = mirror.replay(p, 1, State(0, 0, 2), word=73)
        self.assertEqual([e.pc for _, e in trace], [0, 1])
        self.assertEqual([e.halt for _, e in trace], [False, True])
        self.assertEqual(trace, mirror.route(2, blocks(p, 1, State(0, 0, 2))))

    def test_single_site_return(self):
        p = (I("decY"),)
        trace = mirror.replay(p, 1, State(0, 1, 1))
        self.assertEqual([e.edge() for _, e in trace], [(4, 0), (5, 0)])

    def test_all_directions_and_reversals(self):
        p = (I("decX", 1, 2), I("decY", 3, 4), I("incX", 1),
             I("incY", 0), I("halt"))
        for x, y in ((0, 0), (0, 2), (20, 20), (2, 0), (1, 1)):
            state = State(0, x, y)
            visits = mirror.route(5, blocks(p, 5, state))
            self.assertEqual(len(visits), 6)
            for _, e in visits:
                self.assertEqual(e[:4], (state.pc, state.x > 0, state.y > 0,
                                         p[state.pc].kind == "halt"))
                state = state.step(p)

    def test_complete_patch_and_short_input(self):
        p = (I("incX"), I("halt"))
        state = State(1, 0, 0)
        row = mirror.install(p, 0, state, word=7)
        cutoff = len(mirror.table(p, 0, 1))//span(2)
        self.assertEqual(mirror.observe(2, row, cutoff, "python"),
                         mirror.route(2, blocks(p, 0, state)))
        with self.assertRaisesRegex(ValueError, "incomplete"):
            mirror.observe(2, row, 1, "python")
