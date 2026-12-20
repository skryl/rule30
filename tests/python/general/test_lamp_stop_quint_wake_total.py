"""Generated three-literal arithmetic, one-site causality and a live suffix."""

from itertools import product
import unittest

from research.general.lamp_stop import quint_wake_total as total
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN


@unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
class Total(unittest.TestCase):
    def test_sum_from_three_direct_sites(self):
        a, z = "1011", "0100"
        base = total.load(0, 0, 0, a, z)
        pos = 60*(19+39)-base.start
        for b, c, d in product(range(2), repeat=3):
            row = total.load(b, c, d, a, z)
            change = (b << 9) | (c << 20) | (d << 36)
            self.assertEqual(row.data[:pos], base.data[:pos])
            self.assertEqual(int(row.data[pos:][::-1], 2) ^ int(base.data[pos:][::-1], 2), change)
            low, high = (b+c+d) % 2, (b+c+d) // 2
            for edit in [False, True]:
                _, ports, value = total.run(b, c, d, a, z, edit=edit)
                self.assertEqual(ports, (low, high, low, low ^ edit))
                self.assertEqual(value, "10000" if low ^ edit else "01111")

    def test_one_cell_changes_the_receiver(self):
        # The entire installed input, including the far western detector,
        # stays the same in these two runs.
        a, z = "1", "0"
        _, arrival, _, _ = total.panel(0, 1, 0, a, z)
        for edited in (False, True):
            _, ports, value, end = total.sensor(0, 1, 0, a, z, edit=edited)
            self.assertEqual(ports, (1, 0, 1, 1-edited))
            self.assertEqual(value, "01" if edited else "10")
            self.assertEqual(end, None if edited else arrival+182)

    def test_overwrite_after_contact(self):
        a, z = "110100", "100010"
        for edit in (False, True):
            _, ports, value = total.run(1, 1, 0, a, z, 22, edit=edit)
            self.assertEqual(ports, (0, 1, 0, edit))
            self.assertEqual(value, f"{int(a, 2)+int(z, 2)+edit:07b}")


if __name__ == "__main__":
    unittest.main()
