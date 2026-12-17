"""Raw all-tick replay of the prime-period carry receiver."""
import unittest

from research.double_tape.beacon.double_tape_beacon import (
    DELAY, EAST, PERIOD, RETURNS, WEST, install, pattern, replay, tape,
)
from research.double_tape.dispatch.double_tape_dispatch import Instruction, State, compile_row, counter
from research.general.orbits.orbits import EXE
from research.watch_head.fork.watch_head_fork import PRELOAD


class Beacon(unittest.TestCase):
    def test_clock(self):
        self.assertEqual(1314+DELAY+RETURNS*EAST.ticks, PERIOD)
        self.assertEqual(2353+2*DELAY+RETURNS*EAST.cells, PERIOD)
        self.assertTrue(all(PERIOD % i for i in range(2, 303)))
        self.assertGreater(303**2, PERIOD)
        self.assertEqual(WEST, 105638)

    @unittest.skipUnless(PRELOAD.is_file() and EXE.is_file(), "make preload_fast orbit_fast")
    def test_one_pattern_all_ticks(self):
        self.assertTrue(tape(1).endswith(pattern()[:-2]))
        self.assertEqual(len(pattern()), 105640)
        for q in (0, 1):
            board = install(compile_row((), 1-q), 1)
            self.assertEqual(board.row.start, -board.through-WEST)
            for change in (None, 0):
                out = replay(board, flip=change)
                self.assertEqual(out.carries, (1-q,))
                self.assertEqual(out.checkpoints, (q, q ^ (change == 0)))
                self.assertEqual(out.hits, tuple(board.arrival+PERIOD*n
                                                 for n, v in enumerate(out.checkpoints) if v))

    @unittest.skipUnless(PRELOAD.is_file() and EXE.is_file(), "make preload_fast orbit_fast")
    def test_live_two_counter(self):
        table = (Instruction("decX", 0, 1), Instruction("halt"))
        board = install(counter(table, State(0, 0, 0), 1), 1)
        self.assertEqual(replay(board).hits, (board.arrival, board.through))
        with self.assertRaises(ValueError):
            replay(board, flip=1)


if __name__ == "__main__":
    unittest.main()
