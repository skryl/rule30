"""Raw sensor histories and causal veto checks."""
import unittest

from research.double_tape.dispatch.double_tape_dispatch import compile_row
from research.double_tape.sensor.double_tape_sensor import (
    DELAY, EAST, MASK, PERIOD, RETURNS, certificates, install, replay,
)
from research.general.orbits.orbits import EXE
from research.watch_head.fork.watch_head_fork import PRELOAD


class Sensor(unittest.TestCase):
    def test_truth_table(self):
        self.assertEqual(1314+DELAY+RETURNS*EAST.ticks+56, PERIOD)
        self.assertEqual(2353+2*DELAY+RETURNS*EAST.cells+78, PERIOD)
        self.assertTrue(all(PERIOD % i for i in range(2, 303)))
        self.assertEqual(MASK.bit_count(), 115)
        certificates()

    @unittest.skipUnless(PRELOAD.is_file() and EXE.is_file(), "make preload_fast orbit_fast")
    def test_same_computation_three_live_histories(self):
        program = compile_row((), 0)
        expected = (("", (80, 240), (1, 1, 1)),
                    ("01", (64, 12), (1, 0, 0)),
                    ("001", (80, 64), (1, 1, 0)))
        original = None
        for ext, readings, values in expected:
            board = install(program, 2, exterior=ext)
            data = board.row.data[:board.arrival+2-board.row.start]
            if original is None:
                original = data
            self.assertEqual(data, original)
            out = replay(board)
            self.assertEqual(out.readings, readings)
            self.assertEqual(out.checkpoints, values)
            self.assertEqual(out.active, tuple(board.arrival+i*PERIOD
                                               for i, q in enumerate(values) if q))
            self.assertEqual(out.stopped, tuple(board.arrival+i*PERIOD
                                                for i, q in enumerate(values) if not q))
        edited = replay(board, change=(1, 64))
        self.assertEqual(edited.readings, (80, 64))
        self.assertEqual(edited.checkpoints, (1, 1, 1))
        self.assertFalse(edited.stopped)


if __name__ == "__main__":
    unittest.main()
