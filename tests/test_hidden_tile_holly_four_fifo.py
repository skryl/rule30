import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_four_fifo.hidden_tile_holly_four_fifo import KEYS, replay
from research.general.orbits.orbits import EXE


class FourFifoTests(unittest.TestCase):
    def test_all_slots(self):
        for i in range(16):
            bits = f"{i:04b}"
            for op in KEYS:
                new = {"N": str(1-i % 2), "C": bits[-1]}.get(op, op)
                r = replay(bits, op, "0101", backend="python", right="110010", turns=0)
                self.assertEqual(r.states, (bits, bits[1:]+new))

    def test_four_writes(self):
        for i in range(16):
            program = f"{i:04b}"
            r = replay("0110", program, program, turns=0)
            self.assertEqual(r.states[-1], program)

    def test_errors(self):
        for bits, program, target in (("000", "C", "1101"), ("0101", "F", "1110"),
                                      ("1010", "1", "001x")):
            with self.assertRaises(ValueError):
                replay(bits, program, target)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
class FourFifoReplayTests(unittest.TestCase):
    def test_all_operations(self):
        hit = replay("0000", "0110NCNN", "1101", turns=2)
        self.assertEqual(hit.states, ("0000", "0000", "0001", "0011", "0110",
                                      "1101", "1011", "0110", "1101"))
        self.assertEqual(hit.starts, (6438, 75975))

    def test_same_control(self):
        low = replay("0000", "NNNNNN", "1010")
        high = replay("0001", "NNNNNN", "1010")
        self.assertEqual(low.states[-1], "1010")
        self.assertEqual(high.states[-1], "0101")
        self.assertEqual(low.starts, (5138,))
        self.assertEqual(high.starts, ())


if __name__ == "__main__":
    unittest.main()
