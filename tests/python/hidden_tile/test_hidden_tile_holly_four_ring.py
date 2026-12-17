import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_four_ring.hidden_tile_holly_four_ring import replay
from research.general.orbits.orbits import EXE


class RingTests(unittest.TestCase):
    def test_both_tables_and_edits(self):
        for op, gate in (("N", 0xE8F8), ("C", 0xF8E8)):
            for i in range(16):
                bits = f"{i:04b}"
                for edit in (False, True):
                    j = 12 if edit and i == 4 else i
                    r = replay(bits, op, flip=0 if edit else None, right="101101")
                    expected = bits[1:]+str(gate >> j & 1)
                    self.assertEqual(r.records[-1][2], expected)

    def test_switch_direction(self):
        for bits in ("0100", "1100"):
            for op in "NC":
                new = replay(bits, op, backend="python").records[-1][2][-1]
                self.assertEqual(new, str(int(bits[0]) ^ (op == "N")))

    def test_errors(self):
        for bits, program, edit in (("001", "C", None), ("0101", "1", None), ("0101", "N", 1)):
            with self.assertRaises(ValueError):
                replay(bits, program, flip=edit)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
class RingReplayTests(unittest.TestCase):
    def test_recurrence(self):
        r = replay("0100", "N"*12)
        self.assertEqual([b for t, x, b in r.records], ["0100", "1001", "0010"]*4+["0100"])
        changed = replay("0100", "N"*12, flip=6)
        self.assertEqual(changed.records[6], (8424, -3888, "0100"))
        self.assertEqual([b for t, x, b in changed.records[7:]], ["1000"]+["0000"]*5)

    def test_ordinary_instruction(self):
        r = replay("0100", "NNNCNN")
        self.assertEqual([b for t, x, b in r.records],
                         ["0100", "1001", "0010", "0100", "1000", "0000", "0000"])


if __name__ == "__main__":
    unittest.main()
