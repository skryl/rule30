from unittest import TestCase, skipUnless

from research.general.orbits.orbits import EXE, sample
from research.watch_head_canal.overview.watch_head_canal import WALL
from research.watch_head_canal.lane.watch_head_canal_lane import layout, western
from research.watch_head_canal.lane_full.watch_head_canal_lane_full import INVERSE, change, install, preview, probe, target, west


class LaneInstallation(TestCase):
    def test_dimensions(self):
        for w in (12, 13, 544, 545, 546, 1094):
            self.assertEqual(len(target(w)), w)
            self.assertEqual(target(w)[:-12][::-1], (WALL*3)[:w-12])
        with self.assertRaises(ValueError):
            target(11)
        with self.assertRaises(ValueError):
            install(1, -1)
        with self.assertRaises(ValueError):
            install(2)

    @skipUnless(INVERSE.is_file() and EXE.is_file(), "run make preload_fast orbit_fast")
    def test_west(self):
        row = preview(0)
        self.assertEqual(west(12, "scalar")[1], western())
        self.assertEqual(west(2163)[1][-1200:], row.data[:1200])
        t = layout()[1]
        self.assertEqual(sample(row, [(t, t-1200, 1200)])[1], [target(1200)])
        with self.assertRaises(ValueError):
            change(row, "parent")

    @skipUnless(INVERSE.is_file() and EXE.is_file(), "run make preload_fast orbit_fast")
    def test_contacts(self):
        pos, neg = preview(1), preview(0)
        self.assertEqual(pos.data[:-1], neg.data[:-1])
        self.assertEqual(probe(pos)[1:], ("1011", 0xA23800, 63797, 63834, 0xADB))
        self.assertEqual(probe(neg)[1:], ("1010", 0xA3E800, 63797, 63823, 1884))
        self.assertEqual(probe(pos, "late")[2], 0xA8C800)
        self.assertEqual(probe(pos, "child")[2], 0xA22800)
        with self.assertRaises(ValueError):
            probe(pos, "head")
        wide = preview(1, 77070)
        self.assertEqual(probe(wide, "head")[3:], (-13242, 63816, 1116))
        self.assertEqual(probe(wide, "birth")[3:], (-4755, 63815, 1372))
        self.assertEqual(probe(wide, "parent")[3:], (-4304, 63813, 1372))
