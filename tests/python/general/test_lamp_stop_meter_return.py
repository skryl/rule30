import unittest
from itertools import product

from research.general.lamp_stop import meter_return as m
from research.general.orbits.orbits import EXE, cone
from research.hidden_tile.restart.hidden_tile_restart import PIN


class Return(unittest.TestCase):
    def test_invalid(self):
        with self.assertRaises(ValueError):
            m.stock(-1)
        with self.assertRaises(ValueError):
            m.layout(-1)
        with self.assertRaises(ValueError):
            m.dock(0, 2)
        with self.assertRaises(ValueError):
            m.replay(0, 0)

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_site_and_reread(self):
        for k, flip in product(range(4), (False, True)):
            _, observed = m.replay(2358+8192*k, 0, flip=flip)
            computed = ((k+1)//2) & 1
            used = computed ^ flip
            self.assertEqual(observed, m.Readout(k, computed, 15553 if used else None,
                                                 (used, used), used ^ ((k+1) % 2)))

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_negative_polarity(self):
        for k in range(4):
            _, result = m.replay(2357+8192*k, 1, accept=0, reuse=False)
            self.assertEqual(result.detected, 16285 if k in (0, 3) else None)

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_exteriors(self):
        g = m.layout(2)
        for accept in (0, 1):
            row = m.install(2356, 2, accept)
            self.assertEqual(len(row.right), 20)
            self.assertEqual(cone(row, row.start-8, row.start+2), "10"*5)
            a = m.stock(2356)
            self.assertEqual(cone(row, g.offset-35, g.offset+533), cone(a, -35, 533))


if __name__ == "__main__":
    unittest.main()
