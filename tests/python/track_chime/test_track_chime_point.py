import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest

from research.track_chime.point.track_chime_point import ROOT, compile_phase, execute, replay
from research.track_chime.twins.track_chime_twins import classify


class ControllerTest(unittest.TestCase):
    def test_sensitive_to_raw_pair(self):
        def point(pair):
            calls = []

            def read(i, n, k, probe):
                calls.append((i, n, k, probe))
                return "01" if i else pair

            self.assertEqual(execute(("0",), read, width=1), "empty")
            return calls

        first = [(0, 0, 1, False)]
        self.assertEqual(point("01"), first)
        self.assertEqual(point("11"), first)
        self.assertEqual(point("10"), first+[(1, 2, 1, False)])
        self.assertEqual(point("00"), first+[(1, 44, 1, False)])

    def test_no_more_than_one_survey(self):
        calls = []

        def read(i, n, k, probe):
            calls.append((i, n, k, probe))
            return "01" if probe else "00"

        self.assertEqual(execute(("1",), read, 100), "command limit")
        self.assertEqual(sum(p for _, _, _, p in calls), 1)
        self.assertEqual(len(calls), 101)
        self.assertEqual(calls[:3], [(0, 0, 0, False), (1, 4, 0, True), (1, 28, 1, False)])


@unittest.skipUnless(shutil.which(os.getenv("CXX", "c++")) and (ROOT/"orbit_fast").exists(),
                     "C++ compiler and make orbit_fast required")
class PointTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.phase = Path(tmp.name)/"phase"
        cls.orbit = ROOT/"orbit_fast"
        compile_phase(cls.phase)

    def test_four_jobs(self):
        for sized in (False, True):
            rows = replay(self.phase, self.orbit, sized=sized)
            self.assertEqual([r for _, r in rows], ["empty", "command limit", "empty", "empty"])
            self.assertEqual(["".join(classify(x.pair) for x in log if not x.probe) for log, _ in rows],
                             ["10E", "111111", "110E", "011E"])
            for log, _ in rows:
                self.assertEqual(sum(r.probe for r in log), int(not sized))
                for a, b in zip(log, log[1:]):
                    self.assertLess(a.tick, b.tick)
                    if sized:
                        self.assertLessEqual(abs(a.east-b.east)+1, b.tick-a.tick)
                if sized:
                    self.assertTrue(all(r.attempt == 1 for r in log))
            self.assertEqual([r.tick for r in rows[0][0]], [4, 76, 316] if sized else [0, 4, 76, 316])
            self.assertEqual(replay(self.phase, self.orbit, 4096, 5, sized, "scalar"),
                             replay(self.phase, self.orbit, 4096, 5, sized))

    def test_longer_survey(self):
        jobs = [(("0", ""), "101"), (("0",), "000"), (("",), "")]
        a = replay(self.phase, self.orbit, jobs=jobs)
        b = replay(self.phase, self.orbit, sized=True, jobs=jobs)
        self.assertEqual([classify(r.pair) for r in a[0][0] if r.probe], ["0", "1", "E"])
        self.assertFalse(any(r.probe for row, _ in a[1:] for r in row))
        self.assertEqual([reason for _, reason in a], ["empty"]*3)
        for (u, _), (v, _) in zip(a, b):
            self.assertEqual([(r.i, r.launch, r.pair) for r in u if not r.probe],
                             [(r.i, r.launch, r.pair) for r in v])
