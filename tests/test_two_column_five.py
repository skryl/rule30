from unittest import TestCase, skipUnless
from unittest.mock import patch

from research.double.live_grid.double_live_grid import Instruction as I, State
from research.general.orbits.orbits import EXE, first
from research.two.column.two_column import IDLE, PATTERN, prescribe, wire
from research.two.column_blind.two_column_five import TRANSFER, cap, schedule
from research.two.column_machine.two_column_machine import _blocks, _box, _open, layout
from research.two_reach.pool.two_reach_pool import prefixes

LONG = I("incX", 1), I("incY", 2), I("decX", 1, 3), I("decY", 2, 4), I("halt")


class FiveLabels(TestCase):
    def test_calendar(self):
        for b in (1, 2, 3, 10, 10**12):
            self.assertEqual(cap(b), 30*b*b+305*b+780)
        with self.assertRaises(ValueError):
            cap(0)
        with self.assertRaises(ValueError):
            schedule(TRANSFER[:-1], State(0, 0, 0))
        with self.assertRaises(ValueError):
            schedule(TRANSFER, State(0, 2, 0), 2)

    def test_pruning(self):
        for h, block in enumerate(_blocks(5, 0, 2, 3)):
            self.assertEqual(tuple(_box(v, 0) for v in block), layout(5, 0, 2, h))
        # A conditional branch with the other exit still unspecified stays
        # open. Seeing both exits can close the same label permanently.
        choices = {p.path: _open(p) for p in prefixes(3, 0, 2)}
        self.assertFalse(choices[(("decX", 0), ("zeroX", 0))])
        self.assertTrue(choices[(("decX", 0), ("decX", 0))])

    def test_last_active_stage(self):
        s = State(0, 0, 0)
        with patch.object(State, "step", side_effect=AssertionError("source executed")):
            u, ends = schedule(LONG, s, 1)
        self.assertEqual((len(ends), len(u), ends[-1]), (1115, 28780, 374140))
        self.assertEqual([13*i+1 for i, a in enumerate(u) if all(a)], [359152])
        self.assertEqual(ends[9], 359151)
        self.assertEqual(u[-1104:], (IDLE,)*1104)
        for _ in range(10):
            self.assertNotEqual(LONG[s.pc].kind, "halt")
            s = s.step(LONG)
        self.assertEqual(LONG[s.pc].kind, "halt")

    @skipUnless(EXE.is_file(), "make orbit_fast for the large raw replay")
    def test_stationary(self):
        u, stops = schedule(LONG, State(0, 0, 0), 1)
        row = prescribe(wire(u))
        self.assertEqual(len(row.data), 1496561)
        self.assertEqual(first(row, PATTERN, stops[-1], site=-10)[1], 359152)
