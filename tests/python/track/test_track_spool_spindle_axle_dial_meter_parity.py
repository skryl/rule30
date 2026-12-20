"""The actual parity pulse, conditional decrement and stored high bit."""

import unittest

from research.general.orbits.orbits import EXE
from research.track.spool import spindle_axle_dial_meter_fold as fold
from research.track.spool import spindle_axle_dial_meter_parity as parity


class Parity(unittest.TestCase):
    def test_four_visits(self):
        x = fold.MASK << 32 | parity.PRELOAD
        expected = [0x186ADDF, 0x186902D, 0x186ADDE, 0x186902C]
        observed = []
        for t in range(4*6144+103):
            if t % 12 == 0:
                x = x % (1 << 152) | fold.SEAM << 152
            if t % 6144 == 102:
                observed.append(x % (1 << 32))
            x ^= x >> 1 | x >> 2
        self.assertEqual(observed, expected+[expected[0]])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for causal replay")
    def test_zero(self):
        for b in [0, 1]:
            board = parity.layout(f"00{b}00", "1", [])
            _, bit, (z,) = parity.observe(board)
            self.assertEqual((bit, z.active, z.stored, z.result), (b, 1-b, 0, 3*(1-b)))
            other = parity.observe(board, edit="enable")[2][0]
            self.assertEqual((other.active, other.result), (b, 3*b))
            if not b:
                changed = parity.observe(board, edit="borrow")[2][0]
                self.assertEqual(changed.result, 1)
                data = parity.observe(board, edit="data")[2][0]
                self.assertEqual(data.gate, 1)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for generated parity")
    def test_activation(self):
        board = parity.layout("00100", "1", [(12, 0, 1)], close=True)
        _, bit, (first, last) = parity.observe(board)
        self.assertEqual(bit, 0)
        self.assertEqual(last.tick-first.tick, 6144)
        self.assertEqual((first.active, first.packet, first.gate), (0, 0x1210, 0))
        self.assertEqual((last.active, last.packet, last.gate), (1, 0x8710, 1))
        self.assertEqual((last.stored, last.result), (1, 0))
        edited = parity.observe(board, edit="strobe", visit=1)[2][-1]
        self.assertEqual(edited.gate, 0)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for repeated storage")
    def test_carry(self):
        board = parity.layout("00100", "1", [(12, 0, 1)]*2)
        _, b, visits = parity.observe(board)
        self.assertEqual(b, 1)
        self.assertEqual([v.stored for v in visits], [0, 1, 2])
        _, b, edited = parity.observe(board, edit="high")
        self.assertEqual(b, 1)
        for i, (v, u) in enumerate(zip(visits, edited, strict=True)):
            self.assertEqual((u.packet, u.normalized), (v.packet, v.normalized))
            self.assertEqual((u.stored, u.result), (i, i) if not i else (i ^ 2, i ^ 2))


if __name__ == "__main__":
    unittest.main()
