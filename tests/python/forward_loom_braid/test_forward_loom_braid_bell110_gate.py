import unittest

from research.general.branches.branch import INVERSE_EXE
from research.forward_loom_braid.bell110_gate.forward_loom_braid_bell110_gate import PINS, packet, replay
from research.general.orbits.orbits import EXE


class Input(unittest.TestCase):
    def test_bits(self):
        for i in range(16):
            data = packet(f"{i:04b}")
            self.assertEqual("".join(data[j] for j in PINS), f"{i:04b}")
        with self.assertRaises(ValueError):
            packet("111")


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs orbit_fast and preload_fast")
class Orbit(unittest.TestCase):
    def test_table(self):
        for i in range(16):
            out = replay(1, f"{i:04b}", east="10101", right="0011")
            self.assertEqual(out.returns, "1" if i == 3 else "0")
            self.assertEqual(out.marks, () if i == 3 else (1338,))

    def test_stop(self):
        for j in (1, 2):
            out = replay(3, stop=(1, j), right="100")
            self.assertEqual(out.returns, "100")
            self.assertEqual(out.marks, (71274, 141210))
            self.assertEqual(out.gates[2], "0000")


if __name__ == "__main__":
    unittest.main()
