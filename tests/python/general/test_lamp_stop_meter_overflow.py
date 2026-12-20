import unittest
from itertools import product

from research.general.lamp_stop import meter_overflow as m
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN


class Overflow(unittest.TestCase):
    def test_choices(self):
        for mode, accept in (("last", 1), ("wrap", -1), ("high", 2)):
            with self.assertRaises(ValueError):
                m.receiver(mode, accept)

    @unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin")
    def test_three_literal_inputs(self):
        for mode, polarity in m.CHOICES:
            blank = m.install(0, mode, polarity)
            for k in range(8):
                row = m.install(k, mode, polarity)
                self.assertEqual(row.start, blank.start)
                self.assertEqual(row.left, "01")
                self.assertEqual(row.right, m.three.EAST)
                diff = [i+row.start for i, (x, y) in enumerate(zip(row.data, blank.data,
                                                                  strict=True)) if x != y]
                self.assertEqual(diff, [m.J+5-2*r for r in (2, 1, 0) if k >> r & 1])

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_all_ordinary_and_changed(self):
        for (mode, polarity), k, flip in product(m.CHOICES, range(8), (False, True)):
            with self.subTest(k=k, mode=mode, accept=polarity, flip=flip):
                # Check the next cycle for representative wrap and high carries.
                reuse = k in (3, 7)
                _, r = m.replay(k, mode, polarity, flip=flip, reuse=reuse)
                bit = int(k == 7) if mode == "wrap" else int(3 <= k <= 6)
                fires = (bit ^ flip) == polarity
                self.assertEqual(r.operand, k)
                self.assertEqual(r.generated, (k+1) % 8)
                self.assertEqual(r.station, int(not fires))
                self.assertEqual(r.hits, ((13719 if mode == "wrap" else 13720),) if fires else ())
                if reuse:
                    self.assertEqual(r.next_input, (k+1) % 8 ^ (4 if flip else 0))
                    self.assertEqual(r.next_output, (r.next_input+1) % 8)


if __name__ == "__main__":
    unittest.main()
