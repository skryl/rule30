import unittest

from research.drum.pitch_logic.drum_pitch_logic import NAND
from research.drum.pitch_logic_intake_return.drum_pitch_logic_intake_return import Card, Logic, MUX, Receive, Visit, mixed, replay
from research.general.orbits.orbits import EXE


class ReturnTests(unittest.TestCase):
    def test_unmodified_orbit(self):
        for u in range(8):
            a, c, d = map(int, f"{u:03b}")
            bit = c if a else d
            _, trace, last = replay(MUX, u, 3, right="101101")
            self.assertEqual(trace, [Visit(bit, bit, bit)]*3)
            self.assertEqual(last, bit)

    def test_both_lamp_polarities(self):
        for u in range(8):
            bit = (MUX >> u) & 1
            other = 1-bit
            _, trace, last = replay(MUX, u, 4, writes={1: other})
            self.assertEqual(trace, [Visit(bit, bit, bit), Visit(bit, bit, other),
                                     Visit(other, other, other), Visit(other, other, other)])
            self.assertEqual(last, other)

    def test_repeated_writes(self):
        for u in (0, 1):
            _, trace, last = replay(MUX, u, 4, writes={0: 1, 1: 0, 2: 1})
            self.assertEqual(trace, [Visit(u, u, 1), Visit(1, 1, 0), Visit(0, 0, 1), Visit(1, 1, 1)])
            self.assertEqual(last, 1)

    def test_earlier_data_lamp_negative_control(self):
        # The other side sends at a different physical date and site.
        for u in (0, 1):
            _, trace, last = replay(MUX, u, 3, writes={0: 1-u}, side=0)
            self.assertEqual(trace, [Visit(u, u, u)]*3)
            self.assertEqual(last, u)

    def test_mixed_stages(self):
        stages = (Logic(2, NAND), Card("stop", True, 1), Receive((0, 1, 1, 0)),
                  Logic(3, NAND), Card("triple", False, 2))
        for u in range(8):
            _, states, lamps, ports = mixed(MUX, u, stages)
            received = 2*ports[0]+1
            self.assertEqual(states, [2*((MUX >> u) & 1), 2, 1, 1, received, NAND[received], 1])
            self.assertEqual([len(s) for s in lamps], [40, 54, 40, 12, 60, 54])
            self.assertEqual(lamps[1][3::6], "100000000")

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_scalar_and_python(self):
        for u in (0, 1):
            x = replay(MUX, u, 2, "scalar", "1", writes={0: 1-u})
            y = replay(MUX, u, 2, "python", "1011001", writes={0: 1-u})
            self.assertEqual(x[1:], y[1:])

    def test_bad_stages_and_diagnostics(self):
        for stage in (None, Receive((1, 0, 1)), Receive((2, 0, 0, 0))):
            with self.assertRaises(ValueError):
                mixed(MUX, 0, (stage,))
        for writes in ({-1: 1}, {1: 1}, {0: 2}):
            with self.assertRaises(ValueError):
                replay(MUX, 0, 1, writes=writes)
        with self.assertRaises(ValueError):
            replay(MUX, 0, 0)


if __name__ == "__main__":
    unittest.main()
