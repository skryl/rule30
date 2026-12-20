"""A live unary count broadcasts to a bank of parallel full adders."""

import unittest

from research.general.grid_revisit import grid_revisit_pulse23 as pulse
from research.general.orbits.orbits import EXE


class Pulse23(unittest.TestCase):
    def test_live_marker_and_half_adder(self):
        for pin in (0, 1):
            for stored in (0, 1):
                _, stages = pulse.door(pin, "++.-", stored, backend="python")
                self.assertEqual(len(stages), pin+2)
                for j, stage in enumerate(stages):
                    end = int(j == pin+1)
                    phase = stored ^ (j % 2)
                    self.assertEqual(stage.marker, end)
                    self.assertEqual(stage.operand, phase ^ 1)
                    self.assertEqual(2*stage.carry+stage.total, end+(phase ^ 1))
                    self.assertEqual(stage.either, end | phase)
                    self.assertEqual(stage.neither, 1-stage.either)
                    _, trial = pulse.door(pin, "++.-", stored, flip=j)
                    self.assertEqual(trial[j].either, stage.either ^ phase)

    def test_one_pin(self):
        a = pulse.initial(0, "++.-", "0011", "0101")
        b = pulse.initial(1, "++.-", "0011", "0101")
        self.assertEqual(a.start, b.start)
        self.assertEqual(int(a.data, 2) ^ int(b.data, 2), 1 << 79)
        self.assertEqual((a[-79], b[-79]), (0, 1))

    def test_all_tables(self):
        self.assertEqual(len(set(pulse.addresses())), 256)
        for pin in (0, 1):
            _, data = pulse.replay(pin, "++.-", "0011", "0101", backend="python")
            self.assertEqual(data.count, pin+1)
            self.assertEqual(data.marker, "121")
            for mask in range(256):
                expected = "".join(str((mask >> (4*(1-pin)+i)) & 1) for i in range(4))
                self.assertEqual(data.gate(mask), expected)
            self.assertEqual(data.read(1, 203), ("1110", "0001")[pin])
            self.assertEqual(data.read(2, 203), ("1001", "0110")[pin])
            self.assertEqual(data.read(14, 141), ("0111", "0001")[pin])
            self.assertEqual(data.read(14, 142), data.read(2, 203))

    def test_one_gate_override(self):
        for pin in (0, 1):
            _, data = pulse.replay(pin, "+.-", "0011", "0101")
            _, edited = pulse.replay(pin, "+.-", "0011", "0101", flip=(pin, 2))
            self.assertEqual(data.read(1, 203), edited.read(1, 203))
            self.assertEqual(int(data.read(2, 203), 2) ^ int(edited.read(2, 203), 2), 2)
            self.assertEqual(data.read(14, 141), edited.read(14, 141))
            self.assertEqual(data.read(14, 142), edited.read(14, 142))

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_larger_count(self):
        ops = "+"*39 + "-.-"*8
        for pin in (0, 1):
            _, data = pulse.replay(pin, ops, "0011"*4, "0101"*4)
            self.assertEqual(data.count, 23+pin)
            self.assertEqual(data.read(2, 203), ("1001", "0110")[pin]*4)
            self.assertEqual(data.read(14, 141), ("0111", "0001")[pin]*4)

    def test_errors(self):
        with self.assertRaises(ValueError):
            pulse.initial(2, "", "0", "1")
        with self.assertRaises(ValueError):
            pulse.initial(0, "?", "0", "1")
        with self.assertRaises(ValueError):
            pulse.initial(0, "+", "0", "11")
        with self.assertRaises(ValueError):
            pulse.replay(0, "", "0", "1", flip=(0, 1))


if __name__ == "__main__":
    unittest.main()
