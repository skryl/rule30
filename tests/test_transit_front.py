import unittest

from research.transit.front.transit_front import ROOT, crossing, registers, replay


class FrontTest(unittest.TestCase):
    def test_crossings(self):
        for x in range(8192):
            for window in crossing(x).values():
                self.assertEqual(len(window), 8)
                self.assertEqual(set(window), {0, 1, 2, 3})

    def test_registers(self):
        rays, hits, rows = registers()
        self.assertEqual(rays, [-16, -24, -25, -27])
        self.assertEqual(len(set(hits.values())), 64)
        for d, r in enumerate(rays):
            period = 1 << (7+d)
            mask = (1 << (1-r))-1
            for x, y in zip(rows, rows[period:]):
                self.assertEqual((x ^ y) & mask, 1 << -r)

    @unittest.skipUnless((ROOT / "orbit_fast").is_file(), "build orbit_fast for this replay")
    def test_replay(self):
        self.assertIn(replay(), ("scalar", "avx2", "avx512"))
