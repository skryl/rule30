"""Two raw pickups and one fixed detector on an unedited Grid row."""

import unittest
from hashlib import sha256

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.penta_toll_east.strike_grid.penta_toll_east_strike_grid import PLAIN, Slot, check_gate, lyric, replay, seed, western


class StrikeGrid(unittest.TestCase):
    def test_domain(self):
        for masks in ((), (-1,), (0, 16)):
            with self.assertRaises(ValueError):
                western(masks)
        with self.assertRaises(ValueError):
            seed("1x")
        with self.assertRaises(ValueError):
            check_gate(1, 4)
        self.assertEqual([k for k in range(30) if lyric(k)], [5, 19])

    def test_scalar_contact(self):
        self.assertEqual(check_gate(8, 3, "python")[1], 1)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_all_truth_tables(self):
        for m in range(16):
            with self.subTest(mask=m):
                self.assertEqual([check_gate(m, d)[1] for d in range(4)],
                                 [(m >> d) & 1 for d in range(4)])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_original_receiver(self):
        west = western((PLAIN,))
        self.assertEqual(sha256(west.encode()).hexdigest(),
                         "cabb8990b6bee200ea7e507cb76ab152be9afd6de0f0db45953400ef1b73a1e8")
        self.assertEqual(replay("0000011", scan=True)[1],
                         (Slot(PLAIN, 1, 1, 1, 1, True, True),))
        self.assertEqual(replay("0000001")[1],
                         (Slot(PLAIN, 0, 0, 2, 0, False, True),))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_discard_early_high(self):
        self.assertEqual(replay("0000011", (8,), scan=True)[1],
                         (Slot(8, 1, 1, 1, 0, False, True),))


if __name__ == "__main__":
    unittest.main()
