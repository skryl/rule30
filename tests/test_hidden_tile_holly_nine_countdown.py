import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import (ANCHOR, MARK, PERIOD, ROUND, SPATIAL,
                                               VERTICAL, replay, scan, starts)
from research.general.orbits.orbits import EXE


class NineCountdownTests(unittest.TestCase):
    def test_domain(self):
        for d, rounds in ((-1, 1), (9, 1), (0, 0)):
            with self.assertRaises(ValueError):
                replay(d, rounds)

    def test_pattern(self):
        self.assertEqual(len(SPATIAL), 4580)
        self.assertEqual(len(VERTICAL), 4096)
        self.assertEqual(tuple(starts("110"+VERTICAL+"00")), (3,))
        self.assertEqual((VERTICAL[486], VERTICAL[587]), ("0", "1"))

    def test_scalar(self):
        trace = scan((5,), 4, right="101", backend="python")
        self.assertEqual(trace.alarm, (ANCHOR,))
        self.assertEqual(trace.column[MARK], "0")

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_both_marked_opcodes(self):
        for op, phase in ((5, 4), (7, 1)):
            trace = scan((op,), phase, right="0110111")
            self.assertEqual(trace.alarm, (ANCHOR,))
            silent = scan((op,), 8)
            self.assertEqual(silent.alarm, ())
            self.assertEqual(len(trace.column), PERIOD)
            self.assertEqual([i for i, (a, b) in enumerate(zip(trace.column, silent.column))
                              if a != b], [MARK])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_entire_column(self):
        live = replay(8, 2)
        self.assertEqual(live.alarm, ())
        self.assertEqual(len(live.column), 2*ROUND)
        self.assertEqual(live.column[:ROUND], live.column[ROUND:])
        for d in (0, 1):
            trace = replay(d, 2, right="00110101")
            delta = [t for t, (a, b) in enumerate(zip(trace.column, live.column)) if a != b]
            self.assertEqual(delta, [ROUND*k+MARK for k in range(d, 2)])
            for t in delta:
                self.assertEqual((trace.column[t], live.column[t]), ("0", "1"))


if __name__ == "__main__":
    unittest.main()
