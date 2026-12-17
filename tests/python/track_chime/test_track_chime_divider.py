import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest

from research.track_chime.divider.track_chime_divider import compile_runner, receipt, replay


@unittest.skipUnless(shutil.which(os.getenv("CXX", "c++")), "C++ compiler required")
class DividerTest(unittest.TestCase):
    def test_free_running(self):
        with TemporaryDirectory() as d:
            path = Path(d)/"divider"
            compile_runner(path)
            _, rows = replay(path, 2)
            self.assertEqual(["".join(r.symbol for r in row) for row in rows],
                             ["10", "11", "0E", "0E"])
            self.assertEqual([r.opening for r in rows[0]], [165675008, 1308622848])
            self.assertEqual([r.opening for r in rows[1]], [165675008, 1325400064])
            self.assertEqual([receipt(row[1]) for row in rows],
                             [None, None, 2550136904, 2550136918])
