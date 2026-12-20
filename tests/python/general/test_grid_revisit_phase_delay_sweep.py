"""An active lookup physically inverts each earlier request on its own ray."""

import unittest

from research.general.grid_revisit import grid_revisit_phase_delay_read as read
from research.general.grid_revisit import grid_revisit_phase_delay_sweep as sweep
from research.general.orbits.orbits import EXE, sample


class Positions(unittest.TestCase):
    def test_locations(self):
        self.assertEqual(sweep.position(1, 0), (24820, 41190))
        self.assertEqual(sweep.position(4, 3), (24820, 126600))
        with self.assertRaises(ValueError):
            sweep.position(1, 1)
        with self.assertRaises(ValueError):
            sweep.replay("01", "00")
        with self.assertRaises(ValueError):
            sweep.replay("11", "11")


@unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
class Active(unittest.TestCase):
    def test_independent(self):
        for n in range(16):
            f = f"{n:04b}1"
            _, writes = sweep.replay(f, "00001")
            self.assertEqual([w.slot for w in writes], [3, 2, 1, 0])
            for w in writes:
                b = int(f[w.slot])
                self.assertEqual(w.initial, b)
                self.assertEqual(w.at_write, f"10{1-b}01")
                self.assertEqual(w.next_tick, f"{b}{1-b}{b}")

    def test_mixed(self):
        _, writes = sweep.replay("011", "101", flip=0)
        self.assertEqual(writes[0].next_tick, "101")
        self.assertEqual(writes[1].at_write, "10101")
        self.assertEqual(writes[1].next_tick, "101")

    def test_post_write_equivalence(self):
        x = read.prepare(read.install("011", "001", "01", "NH"))
        y = read.prepare(read.install("001", "001", "01", "NH"))
        t, p = sweep.position(2, 1)
        windows = [(t+r, p+r-2400, 3000) for r in (1, 17, 340, 1700)]
        _, a = sample(x, windows, flip=(t, p))
        _, b = sample(y, windows)
        self.assertEqual(a, b)


if __name__ == "__main__":
    unittest.main()
