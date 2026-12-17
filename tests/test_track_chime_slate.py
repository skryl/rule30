import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest

from research.track_chime.slate.track_chime_slate import compile_runner, receipt, replay


@unittest.skipUnless(shutil.which(os.getenv("CXX", "c++")), "C++ compiler required")
class SlateTest(unittest.TestCase):
    def test_free_running(self):
        with TemporaryDirectory() as d:
            path = Path(d)/"slate"
            compile_runner(path)
            _, rows = replay(path, 3)
            self.assertEqual(["".join(r.symbol for r in row) for row in rows],
                             ["10E", "111", "0EE", "0EE"])
            self.assertEqual([r.opening for r in rows[0]], [8388608, 100663296, 134217728])
            self.assertEqual([r.opening for r in rows[1]], [8388608, 67108864, 536870912])
            self.assertEqual([receipt(row[1]) for row in rows],
                             [None, None, 33554463, 33554475])

            self.assertEqual([receipt(row[2]) for row in rows],
                             [268435500, None, 100663327, 100663339])
            for row in rows[2:]:
                self.assertEqual(row[1].ray, row[2].ray)
                self.assertEqual(3*row[1].opening, row[2].opening)

            self.assertEqual([[e.raw for e in row] for row in rows],
                             [[8, 11, 14], [11, 11, 1], [11, 10, 10], [1, 10, 10]])
            self.assertEqual(replay(path, 1, 'scalar')[1], [row[:1] for row in rows])
