import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest

from research.track_chime.frost.track_chime_frost import compile_runner, receipt, replay


@unittest.skipUnless(shutil.which(os.getenv("CXX", "c++")), "C++ compiler required")
class FrostTest(unittest.TestCase):
    def test_free_running(self):
        with TemporaryDirectory() as d:
            path = Path(d)/"frost"
            compile_runner(path)
            _, rows = replay(path, 3)
            self.assertEqual(["".join(r.symbol for r in row) for row in rows],
                             ["10E", "111", "0EE", "0EE"])
            self.assertEqual([r.opening for r in rows[0]], [8388608, 100663296, 134217728])
            self.assertEqual([r.opening for r in rows[1]], [8388608, 67108864, 536870912])
            self.assertEqual([receipt(row[1]) for row in rows],
                             [None, None, 33554432, 33554432])

            self.assertEqual([receipt(row[2]) for row in rows],
                             [268435456, None, 100663296, 100663296])
            for row in rows[2:]:
                self.assertEqual(row[1].ray, row[2].ray)
                self.assertEqual(3*row[1].opening, row[2].opening)

            self.assertEqual([[e.raw for e in row] for row in rows],
                             [[1, 3, 1], [3, 1, 1], [1, 1, 1], [1, 2, 2]])
            self.assertEqual(replay(path, 1, 'scalar')[1], [row[:1] for row in rows])

            self.assertEqual(rows[0][2].tick, 134217753)
            self.assertNotEqual(rows[2][1].tick, rows[3][1].tick)
            self.assertEqual(receipt(rows[2][1]), receipt(rows[3][1]))
            _, pins = replay(path, 3, pins=True)
            for a, b in zip(rows, pins):
                self.assertEqual([(e.symbol, e.opening) for e in a],
                                 [(e.symbol, e.opening) for e in b])
            self.assertEqual([row[1].tick for row in pins],
                             [100663317, 67108889, 16777240, 16777233])
            self.assertEqual(pins[0][2].tick, 134217751)
            self.assertEqual(replay(path, 1, 'scalar', True)[1], [row[:1] for row in pins])

            self.assertEqual(replay(path, 3, flight=True)[1], rows)
            self.assertEqual(replay(path, 1, "scalar", True, True)[1],
                             [row[:1] for row in pins])
