import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape.three_cycle.double_tape_three_cycle import Debit, replay
from research.double_tape.three_signal.double_tape_three_signal import detector, minimum, patch, wrap
from research.general.orbits.orbits import EXE


class Signal(unittest.TestCase):
    def test_guard(self):
        self.assertEqual(minimum([]), 0)
        self.assertEqual(minimum([0, 1, 2]), 1)
        self.assertEqual(minimum([Debit(47, 0, 1)]), 7)
        for n in range(4):
            self.assertEqual(len(detector(n)), 404*(3*n+1)+2)
        for s in range(3):
            p = patch([0, 0, 0], s, left="011", right="1001", backend="python")
            self.assertEqual(p.ticks, (0, 2424, 4848, 7272))
            self.assertEqual(p.hits("python"),
                             [t for i, t in enumerate(p.ticks) if (s+i) % 3 == 0])
        self.assertEqual(patch([], 0).hits(), [0])
        self.assertEqual(patch([], 1).hits(), [])

    @unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(),
                         "build orbit_fast and preload_fast")
    def test_physical_debits(self):
        program = (Debit(47, 0, 1), 0, Debit(4, 0, 0, 0, (1, 0, 1, 2, 2),
                                                    queries=(1, 1, 0)))
        for state in (0, 2):
            x = patch(program, state, left="0101", right="11100")
            self.assertEqual(x.m, 7)
            self.assertEqual(x.ticks, (0, 16445, 26141, 42649))
            self.assertEqual(len(x.row.data), x.ticks[-1]+8888+42)
            self.assertEqual(len(detector(x.m)), 8890)
            seq = replay(wrap(program, x.m), state, left="0101", right="11100")
            at = {r.tick: r.after for r in seq}
            at[0] = state
            self.assertEqual(x.hits(), [t for t in x.ticks if at[t] == 0])
            self.assertEqual(at[x.ticks[-1]], 0)

    def test_validation(self):
        with self.assertRaises(ValueError):
            patch([Debit(0, 0, 0)], 1, m=6)
        with self.assertRaises(ValueError):
            patch([4], 0)
        with self.assertRaises(ValueError):
            detector(-1)
