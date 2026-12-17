import os
from pathlib import Path
import shutil
from subprocess import PIPE, Popen
from tempfile import TemporaryDirectory
import unittest

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track_chime.cone.track_chime_cone import JOBS, _lines, compile_runner, seed
from research.track_chime.ray.track_chime_ray import replay


@unittest.skipUnless(shutil.which(os.getenv("CXX", "c++")), "C++ compiler required")
class RayTest(unittest.TestCase):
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
            lags = [1, 7, 13, 22]
            vertical = _lines(proc, [-1, 25, 25, 25, 25, *lags], 4)
            times = [190, 170, 164, 164]
            periods = [2, 3, 11, 14]
            rays = _lines(proc, [-2, *times, *lags, *periods], 4)
            for i, (_, a, b) in enumerate(seeds):
                row = Row(f"{a+(b << 64):0128b}"[::-1], -112)
                y = -1-lags[i]
                w = [(25+u, 25+y, 1) for u in range(96-lags[i])]
                w += [(t, t+y, 1) for t in (times[i]+k*periods[i] for k in (0, 2, 4))]
                _, data = sample(row, w, "python")
                self.assertEqual(vertical[i]+rays[i], "".join(data))

    def test_live_head(self):
        _, records = replay(self.runner, 2)
        self.assertEqual(["".join(r.symbol for r in word) for word in records],
                         ["10", "11", "0E", "0E"])
        for word in records:
            self.assertLess(word[0].sample, word[1].start)
            y = -1
            for r in word:
                self.assertGreater(r.wait, 0)
                self.assertEqual(y-r.wait, r.ray)
                y = r.ray
