import unittest

from research.general.lamp_stop import meter_overflow_wire as m
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN


@unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
class Wire(unittest.TestCase):
    def test_shared_program(self):
        jobs = tuple(map(m.wire.parse, ("XOR:1", "XOR:1")))
        board = m.prepare(jobs)
        x = board.install(0)
        for k in range(8):
            y = board.install(k)
            self.assertEqual((x.start, x.left, x.right), (y.start, "01", m.three.EAST))
            self.assertEqual([x.start+i for i, (a, b) in enumerate(zip(x.data, y.data, strict=True))
                              if a != b], [board.j+5-2*i for i in (2, 1, 0) if k >> i & 1])

    def test_two_consumed_commands(self):
        jobs = tuple(map(m.wire.parse, ("XOR:1", "XOR:1")))
        for high, index in ((False, None), (True, None), (False, 0)):
            r = m.replay(7, jobs, reuse=True, scan=index is None, flip_high=high, flip_command=index)
            self.assertEqual((r.operand, r.generated), (7, 0))
            self.assertEqual(r.following, (4, 5) if high else (0, 1))
            self.assertEqual(r.conversion, "0003" if high else "4231")
            self.assertEqual(r.inputs, "010" if high else ("110" if index == 0 else "101"))
            self.assertEqual(r.operands, "11")
            self.assertEqual(r.commands, "10" if high else ("00" if index == 0 else "01"))
            self.assertEqual(r.hits, (r.date,) if not high and index is None else ())

    def test_alternatives(self):
        for mode, invert, k in (("wrap", 1, 2), ("high", 0, 3), ("high", 1, 5)):
            r = m.replay(k, (m.wire.parse("NAND:1"),), mode, invert)
            b = ((k == 7) if mode == "wrap" else (3 <= k <= 6)) ^ invert
            self.assertEqual(r.conversion, "4231" if b else "0003")
            self.assertEqual(r.inputs, "10" if b else "01")
            self.assertEqual(r.operands, "1")
            self.assertEqual(r.commands, str(b ^ 1))
            self.assertEqual(r.hits, () if b else (r.date,))


if __name__ == "__main__":
    unittest.main()
