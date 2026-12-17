import unittest

from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.rail.hidden_tile_rail import direct, install, replay
from research.general.orbits.orbits import EXE


class RailTest(unittest.TestCase):
    def test_seed(self):
        a = direct(0)
        b = direct(1)
        self.assertEqual((a.start, len(a.data), len(a.left), a.right), (0, 40, 26, "0"))
        self.assertEqual([i for i, (x, y) in enumerate(zip(a.data, b.data)) if x != y], [11])
        self.assertEqual(replay(1, 11, backend="python")[1].reads, "1" * 11)
        q = replay(0, 12, write=4, backend="python")[1]
        self.assertEqual(q.reads, "0" * 12)
        self.assertEqual(q.intervention, (272, -29))
        self.assertEqual(q.changed, "000001111111")

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for distant samples")
    def test_distance(self):
        q = replay(0, 2048, write=1023)[1]
        self.assertEqual(q.reads, "0" * 2048)
        self.assertEqual(q.changed, "0" * 1024 + "1" * 1024)

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "build both accelerators")
    def test_program(self):
        a = install("P", 0)
        b = install("P", 1)
        self.assertEqual([a.start + i for i, (x, y) in enumerate(zip(a.data, b.data)) if x != y],
                         [141 * 16 + 22])
        self.assertEqual(replay(0, 18, "P")[1].reads, "1" * 18)
        self.assertEqual(replay(1, 18, "P")[1].reads, "0" * 18)
        q = replay(0, 14, "GPKG", write=4)[1]
        self.assertEqual(q.first, (13396, 1))
        self.assertEqual(q.changed, "00000111111111")
        self.assertEqual(replay(0, 128, "GPK")[1].reads, "1" * 128)
        self.assertEqual(replay(0, 32, "GPKG", clear=3)[1].changed, "1" * 32)
        self.assertEqual(replay(0, 32, "GPKG", clear=0)[1].changed, "0" * 32)
