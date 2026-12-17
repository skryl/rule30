import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest

from research.track_chime.flights.track_chime_flights import compile_runner, install
from research.track_chime.stencil.track_chime_stencil import ROOT, calibrate, compile_phase, decode, diagonal, replay, sample


@unittest.skipUnless(shutil.which(os.getenv("CXX", "c++")), "C++ compiler required")
class StencilTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.phase = Path(tmp.name)/"phase"
        cls.flights = Path(tmp.name)/"flights"
        cls.orbit = ROOT/"orbit_fast"
        compile_phase(cls.phase)
        compile_runner(cls.flights)

    def test_phase(self):
        stations = calibrate(self.phase, 0, 7)
        self.assertEqual([s.depth for s in stations], [3, 7, 16, 27, 36, 41, 49, 55])
        self.assertEqual([s.empty for s in stations],
                         ["011", "110", "010", "011", "111", "111", "010", "010"])
        for i, s in enumerate(stations):
            self.assertEqual((s.i, s.phase, s.unit), (i, 0, 8**i))
            self.assertEqual((s.one, s.zero), ("000", "100"))
            self.assertEqual(decode(s.empty), "E")

    @unittest.skipUnless((ROOT/"orbit_fast").exists(), "make orbit_fast first")
    def test_commands(self):
        _, rows = replay(self.phase, self.flights, self.orbit)
        self.assertEqual(["".join(c.head for c in row) for row in rows],
                         ["10E", "11111", "110E", "011E"])
        for row in rows:
            for a, b in zip(row, row[1:]):
                self.assertLess(a.tick+1, b.tick)
                self.assertLessEqual(abs(b.site+2-a.site), b.tick-a.tick)
                self.assertLessEqual(abs(b.site-a.site-2), b.tick-a.tick)
            for c in row:
                self.assertEqual(c.head, diagonal(c.diagonal))
        self.assertEqual([c.tick for c in rows[0]], [4, 76, 316])
        self.assertEqual([c.site for c in rows[0]], [16, 84, 315])
        self.assertEqual([c.triple for c in rows[0]], ["000", "100", "010"])
        self.assertEqual(replay(self.phase, self.flights, self.orbit, 4096, "scalar")[1],
                         replay(self.phase, self.flights, self.orbit, 4096)[1])

    @unittest.skipUnless((ROOT/"orbit_fast").exists(), "make orbit_fast first")
    def test_absolute_light_cone(self):
        station = calibrate(self.phase, 0, 0)[0]
        for tape in ("", "1", "0", "001", "110"):
            seed = install(tape)
            c, = sample(self.orbit, seed, [(station, 0)])
            direct = list(seed.cone(c.site, c.site+2, c.tick+1))
            self.assertEqual("".join(map(str, direct[c.tick])), c.triple)
            self.assertEqual(str(direct[c.tick+1][1]), c.diagonal[1])
            self.assertEqual(c.head, tape[:1] or "E")
