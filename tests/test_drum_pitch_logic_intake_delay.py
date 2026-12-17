import unittest

from research.drum.pitch_logic_intake_delay.drum_pitch_logic_intake_delay import DELIVER, LAUNCH, MUX, WAIT, dates, replay
from research.drum.pitch_logic_nine.drum_pitch_logic_nine import Card
from research.general.orbits.orbits import EXE


class DelayTests(unittest.TestCase):
    def test_slot_layout_and_dates(self):
        self.assertEqual(tuple(map(len, (LAUNCH, WAIT, DELIVER))), (162, 162, 162))
        self.assertEqual(LAUNCH[:153], Card("stop", True, 2).commands()[:153])
        self.assertEqual(dates(1, 4), (0, 9, 90, 819))
        for p in (0, 1, 7, 100):
            path = dates(p, 20)
            self.assertTrue(all(b == p+9*a+8 for a, b in zip(path, path[1:])))

    def test_ordinary_receipts_and_phase(self):
        for u in range(8):
            bit = (MUX >> u) & 1
            _, slots = replay(MUX, u)
            self.assertEqual([s.front for s in slots], [bit]+[0]*8+[bit])
            self.assertEqual([s.rear for s in slots], [0]+[bit]*9)
            self.assertEqual([s.data for s in slots], ["0"*8+str(s.front) for s in slots])
            self.assertEqual([s.reports for s in slots], [str(bit)+"0"*8]+["0"*9]*9)

    def test_lamp_controls_both_lanes_across_gap(self):
        for u in (0, 1):
            for phase in (0, 1):
                v = 1-u
                _, slots = replay(MUX, u, phase, writes={0: v}, right="1011")
                self.assertEqual(slots[0].data[8], str(u))
                self.assertEqual([s.front for s in slots], [u]+[0]*8+[v])
                self.assertEqual([s.rear for s in slots], [phase]+[phase ^ v]*9)
                self.assertEqual(slots[9].data[8], str(v))

    def test_changed_offset(self):
        for offset in (0, 3):
            _, slots = replay(MUX, 1, phase=1, offset=offset)
            self.assertEqual([i for i, s in enumerate(slots) if s.front], [0, offset+8])
            self.assertEqual([i for i, s in enumerate(slots) if s.reports[0] == "1"], [offset+8])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_independent_scalar(self):
        auto = replay(MUX, 1, phase=1, right="0")
        scalar = replay(MUX, 1, phase=1, backend="scalar", right="110001")
        self.assertEqual(auto[1], scalar[1])

    def test_invalid_inputs(self):
        for offset, count in ((-1, 2), (1, 0)):
            with self.assertRaises(ValueError):
                dates(offset, count)
        for u, q in ((0, 2), (-1, 0), (8, 1)):
            with self.assertRaises(ValueError):
                replay(MUX, u, phase=q)
        for write in ({1: 1}, {9: 1}, {0: 2}):
            with self.assertRaises(ValueError):
                replay(MUX, 0, writes=write)


if __name__ == "__main__":
    unittest.main()
