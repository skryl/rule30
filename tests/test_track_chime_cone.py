import os
from pathlib import Path
import shutil
from subprocess import PIPE, Popen
from tempfile import TemporaryDirectory
import unittest

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track_chime.cone.track_chime_cone import JOBS, _lines, compile_runner, replay, seed
from research.track_chime.short.track_chime_short import loss


@unittest.skipUnless(shutil.which(os.getenv("CXX", "c++")), "C++ compiler required")
class ClockConeTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.directory = TemporaryDirectory()
        cls.runner = Path(cls.directory.name)/"cone"
        compile_runner(cls.runner)

    @classmethod
    def tearDownClass(cls):
        cls.directory.cleanup()

    def test_native_exact_suffix(self):
        seeds = [seed(*job) for job in JOBS]
        with Popen([self.runner, "scalar"], text=True, stdin=PIPE, stdout=PIPE) as proc:
            self.assertEqual(_lines(proc, [w for _, a, b in seeds for w in (a, b)], 1),
                             ["scalar"])
            primary = _lines(proc, [1, 25, 25, 25, 25], 8)
            secondary = _lines(proc, [0, 167, 167, 167, 167], 8)
            for i, (_, a, b) in enumerate(seeds):
                row = Row(f"{a+(b << 64):0128b}"[::-1], -112)
                w = [(t+u, t-1, 1) for t in (25, 167) for u in range(96)]
                _, data = sample(row, w, "python")
                self.assertEqual(primary[i]+secondary[i], "".join(data))
                u = loss(primary[i])
                edit = (25+u, 24) if u < 96 else None
                _, changed = sample(row, w[96:], "python", flip=edit)
                self.assertEqual(secondary[i+4], "".join(changed))

    def test_live_head(self):
        _, records = replay(self.runner, 2)
        self.assertEqual(["".join(r.symbol for r in word) for word in records],
                         ["10", "11", "0E", "0E"])
        for word in records:
            self.assertLess(word[0].second+96, word[1].first)
            for r in word:
                self.assertEqual(r.edited == r.b, r.symbol == "E")
