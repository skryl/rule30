"""Exercise the free-input bound with direct, unscheduled Rule 30 runs."""
from pathlib import Path
from random import Random
from unittest import TestCase

import watch_head_canal_frontier as f
from orbits import EXE


class FrontierTest(TestCase):
    def test_table(self):
        table = Path(f.__file__).with_name("Rule30") / "WatchHeadCanalFrontierTable.lean"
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
