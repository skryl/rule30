import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest

from research.track_chime.sieve.track_chime_sieve import compile_runner, execute, replay


@unittest.skipUnless(shutil.which(os.getenv("CXX", "c++")), "C++ compiler required")
class SieveTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.directory = TemporaryDirectory()
        cls.runner = Path(cls.directory.name)/"sieve"
        compile_runner(cls.runner)

    @classmethod
    def tearDownClass(cls):
        cls.directory.cleanup()

    def test_unselected_expiries(self):
        for j in range(17):
            starts = [a << j for a in (1, 3, 5, 7)]
            _, expected = execute(self.runner, 1, "scalar", starts)
            _, actual = execute(self.runner, 1, "auto", starts)
            self.assertEqual(expected, actual)
            for start, (r,) in zip(starts, actual):
                self.assertEqual(r.opening, start)
                self.assertEqual(r.tag, j % 3)

    def test_no_head_timer(self):
        _, records = replay(self.runner, 2)
        self.assertEqual(["".join(r.symbol for r in row) for row in records],
                         ["10", "11", "0E", "0E"])
        self.assertEqual([r.ray for r in records[0]], [-39, -48])
        self.assertEqual([r.tick for r in records[0]], [165675061, 1308622910])
