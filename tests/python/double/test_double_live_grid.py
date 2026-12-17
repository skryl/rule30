from unittest import TestCase

from research.double.live_grid import double_live_grid as grid
from research.double.live_grid.double_live_grid import Instruction as I, State
from research.general.orbits.orbits import sample


class GridTest(TestCase):
    def test_all_six_moves(self):
        for k, op, x, y in ((0, "incX", 0, 1), (1, "incY", 1, 0),
                            (2, "decX", 1, 0), (3, "decX", 0, 2),
                            (4, "decY", 3, 1), (5, "decY", 1, 0)):
            visits = grid.replay((I(op),), 1, State(0, x, y), word=47)
            self.assertEqual(visits[0][1].edge(), (k, 0))
            self.assertEqual(visits[1][0]-visits[0][0], visits[0][1].lag(1, 1))

    def test_two_successive_live_decisions(self):
        program = (I("decX", 0, 1), I("halt"))
        v = grid.replay(program, 2, State(0, 1, 0))
        self.assertEqual([(t, e.edge()) for t, e in v],
                         [(27648, (2, 0)), (73728, (3, 1)), (132480, None)])

    def test_independent_inputs_and_complete_patch(self):
        p = (I("decY", 0, 1), I("halt"))
        a = grid.rails(2, 1, 0, 0)
        b = grid.rails(2, 1, 1, 0)
        c = grid.rails(2, 1, 0, 1)
        self.assertTrue(all(a[i] == b[i] or a[i] == c[i] for i in range(len(a))))
        row = grid.install(p, 0, 2, 4, 73)
        self.assertEqual(grid.observe(2, 0, 0, row, "python"),
                         grid.replay(p, 0, State(0, 2, 4), word=73))

    def test_live_steering(self):
        p = (I("incX", 0), I("halt"), I("halt"))
        a, b = grid.table(p, 1), grid.rails(3, 1, 0, 0)
        row = grid._prefix_from_streams(a, b, 0, 64*len(a))
        baseline = grid.observe(3, 1, 0, row)
        tick = baseline[0][0]+7*64+58
        changed = grid.observe(3, 1, 0, row, flip=(tick, 1))
        self.assertEqual(baseline[0][1].edge(), (0, 0))
        self.assertEqual(changed[0][1].edge(), (0, 2))
        self.assertFalse(baseline[1][1].halt)
        self.assertTrue(changed[1][1].halt)
        self.assertTrue(baseline[1][1].x_positive and changed[1][1].x_positive)
        _, raw = sample(row, [(tick+3, 1, 1)], flip=(tick, 1))
        self.assertEqual(raw, ["1"])

    def test_invalid_arguments(self):
        with self.assertRaises(ValueError):
            grid.table((I("incX", 1),), 1)
        with self.assertRaises(ValueError):
            grid.rails(1, -1, 0, 0)

    def test_steering_changes_register_and_halt(self):
        p = (I("incX", 0), I("halt"), I("decX", 1, 1))
        a, b = grid.table(p, 2), grid.rails(3, 2, 0, 9)
        row = grid._prefix_from_streams(a, b, 0, 64*len(a))
        baseline = grid.observe(3, 2, 0, row)
        changed = grid.observe(3, 2, 0, row, flip=(41472+506, 1))
        self.assertEqual([(t, v.pc) for t, v in baseline],
                         [(41472, 0), (145152, 0), (248832, 0)])
        self.assertEqual([(t, v.pc) for t, v in changed],
                         [(41472, 0), (147456, 2), (215424, 1)])
        self.assertEqual(baseline[-1][1][1:4], (True, True, False))
        self.assertEqual(changed[-1][1][1:4], (False, True, True))
