import unittest

from research.general.branches.branch import INVERSE_EXE
from research.forward_loom.b75_meter.forward_loom_b75_meter import PHASE, PIN, replay, tape
from research.hidden_tile.holly.hidden_tile_holly import SPIN
from research.hidden_tile.holly_home.hidden_tile_holly_home import load
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import packet
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row


class Meter(unittest.TestCase):
    def test_bad_inputs(self):
        for events in ("", "01x"):
            with self.assertRaises(ValueError):
                replay(events)
        with self.assertRaises(ValueError):
            replay("0", start=7)
        with self.assertRaises(ValueError):
            tape(0)

    def test_all_pin_contacts(self):
        future = "110011101001010110100111"
        y = load((120629,)+(SPIN,)*4, future, "python")
        after = (2, 6, 4, 8, 3, 5, 0)
        for m, phase in enumerate(PHASE):
            row = Row(y+packet(phase), -len(y), right="101")
            for edit in (False, True):
                nxt = packet(2 if edit else after[m])
                windows = [(0, PIN, 10), (1, -2, 2),
                           (65, -30-len(future), len(future)+len(nxt))]
                _, (raw, pair, arrived) = sample(
                    row, windows, flip=(0, PIN) if edit else None)
                self.assertEqual(raw[:3], "100")
                self.assertEqual(raw[-1] == "1", m in (0, 1, 2, 4))
                self.assertEqual(pair == "00", edit and m in (0, 1, 2, 4))
                self.assertEqual(arrived, future+nxt)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_full_period(self):
        for edit, slot, pair in (("0", 5, "10"), ("1", 1, "00")):
            _, samples, final = replay(edit, start=4, right="111001")
            self.assertEqual(samples, [(0, 1, int(edit), pair)])
            self.assertEqual(final, slot)


if __name__ == "__main__":
    unittest.main()
