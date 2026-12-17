"""Exercise the free-input bound with direct, unscheduled Rule 30 runs."""
from research import REPO_ROOT
from pathlib import Path
from random import Random
from unittest import TestCase

from research.watch_head_canal.frontier import watch_head_canal_frontier as f
from research.general.orbits.orbits import EXE


class FrontierTest(TestCase):
    def test_table(self):
        table = REPO_ROOT.joinpath("Rule30") / "WatchHeadCanalFrontierTable.lean"
        self.assertEqual(f.lean(), table.read_text())
        self.assertEqual([len(f.certificate(i))-1 for i in range(1, 8)],
                         [77, 103, 116, 116, 116, 116, 129])
        self.assertEqual(sum(len(x.states) for x in f.certificate()), 1437)

    def test_arbitrary_patch(self):
        rng = Random(30)
        for n in (0, 1, 2, 8):
            self.assertIsNone(f.replay(n, "")[1])
            for _ in range(4):
                east = f"{rng.getrandbits(129*n+2):0{129*n+2}b}"
                self.assertIn(f.replay(n, east)[1], (None, 129*n))
                self.assertEqual(f.replay(n, f.PULSE + east)[1], 129*n)
        for n, east in ((-1, ""), (2, "10x")):
            with self.assertRaises(ValueError):
                f.replay(n, east)

    def test_regeneration(self):
        self.assertEqual(f.replay(4, backend="python"), ("python", 516))
        if EXE.is_file():
            self.assertEqual(f.replay(1000)[1], 129000)

    def test_all_phases(self):
        p = REPO_ROOT.joinpath("Rule30") / "WatchHeadCanalFrontierPhases.lean"
        self.assertEqual(f.phase_table(), p.read_text())
        rng = Random(533)
        for phase in range(13):
            for n in (1, 4):
                t = 129*n + 10 - (phase - 1) % 13
                self.assertEqual(f.phase_replay(n, phase)[1], t)
                east = f"{rng.getrandbits(320):0320b}"
                self.assertIn(f.phase_replay(n, phase, east)[1], (None, t))
        self.assertEqual(f.phase_replay(2, 0, backend="python"), ("python", 256))
        with self.assertRaises(ValueError):
            f.phase_replay(0, 12)
