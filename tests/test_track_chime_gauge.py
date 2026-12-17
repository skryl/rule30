import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest

from research.general.rule30.rule30 import words
from research.track_chime.ribbon import track_chime_ribbon as ribbon
from research.track_chime.gauge.track_chime_gauge import compile_runner, install, replay, scan
from research.track_chime.twins.track_chime_twins import classify


@unittest.skipUnless(shutil.which(os.getenv("CXX", "c++")), "C++ compiler required")
class GaugeTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.exe = Path(tmp.name)/"gauge"
        cls.baseline = Path(tmp.name)/"ribbon"
        compile_runner(cls.exe)
        ribbon.compile_runner(cls.baseline)

    def test_jobs(self):
        rows = replay(self.exe)
        self.assertEqual([r.status for r in rows], ["empty", "command limit", "empty", "empty"])
        self.assertEqual(["".join(classify(s.pair) for s in r.samples) for r in rows],
                         ["10E", "111111", "110E", "011E"])
        self.assertEqual([s.arm for s in rows[0].samples], [8, 80, 320])
        self.assertEqual([s.recent for s in rows[2].samples], [0, 2, 2, 3])
        self.assertEqual([d for _, d in rows[0].marks], [1, 3, 4, 6, 7, 9, 15, 16, 24])
        for r in rows:
            self.assertEqual([t for t, _ in r.marks], [2**j for j in range(len(r.marks))])
            for s in r.samples:
                self.assertEqual(r.reference[s.i], 3*8**s.i)
                self.assertLessEqual(r.ready[s.i], s.arm)
                self.assertEqual(s.tick-s.arm, r.ready[s.i]-r.reference[s.i])

    def test_matches_dates_and_scalar(self):
        jobs = [(rules, w) for rules in [("",), ("00", ""), ("1", "0")] for w in words(3)]
        exact = ribbon.replay(self.baseline, jobs=jobs, until=1 << 15)
        dispatch = replay(self.exe, jobs=jobs, until=1 << 15)
        scalar = replay(self.exe, jobs=jobs, until=1 << 15, backend="scalar")
        for x, y, z in zip(exact, dispatch, scalar):
            self.assertEqual(x.wake, y.wake)
            self.assertEqual(x.status, y.status)
            self.assertEqual([(s.tick, s.east, s.pair) for s in x.samples],
                             [(s.tick, s.east, s.pair) for s in y.samples])
            self.assertEqual(y.samples, z.samples)
            self.assertEqual(y.marks, z.marks)
            self.assertEqual(y.reference, z.reference)
            self.assertEqual(y.ready, z.ready)

    def test_growing_queue(self):
        rules = ("11",)
        trace = scan(self.exe, install("11"), rules, 1 << 23, 4)
        self.assertEqual([s.recent for s in trace.samples], [1, 3, 5, 7])
        self.assertTrue(all(s.pair == "00" for s in trace.samples))

    def test_first_joint_returns(self):
        row = install("1")
        trace = scan(self.exe, row, ("0",), 320)
        # Independent, unaccelerated evaluation of every marked bit.
        all_rows = list(row.cone(-28, 80, 80))
        for j, (t, d) in enumerate(trace.marks[:7]):
            high = lambda s, a: all_rows[s][28+row.start+s-a]
            self.assertEqual(high(t, d), 1)
            self.assertTrue(all(not high(t, k) for k in range(1, d)))
            earlier = [a for _, a in trace.marks[:j]]
            self.assertTrue(all(any(high(s, k) for k in earlier) for s in range(1, t)))

    def test_finite_horizon(self):
        for t, why, n in [(0, "tick limit", 0), (4, "tick limit", 0), (8, "tick limit", 1),
                          (319, "tick limit", 2), (320, "empty", 3)]:
            r = scan(self.exe, install("1"), ("0",), t)
            self.assertEqual((r.status, len(r.samples)), (why, n))

    def test_split(self):
        jobs = [(rules, w) for rules in [("",), ("00", ""), ("1", "0")] for w in words(3)]
        paired = replay(self.exe, jobs=jobs, until=1 << 15)
        sparse = replay(self.exe, jobs=jobs, split=True, until=1 << 15)
        scalar = replay(self.exe, jobs=jobs, split=True, until=1 << 15, backend="scalar")
        for (rules, w), old, r, z in zip(jobs, paired, sparse, scalar):
            self.assertFalse(r.reference or r.ready)
            self.assertEqual(r.samples, z.samples)
            self.assertEqual(r.status, old.status)
            self.assertEqual([(s.arm, classify(s.pair)) for s in old.samples],
                             [(s.tick, classify(s.pair)) for s in r.samples])
            for s in r.samples:
                self.assertEqual(s.arm, s.tick)
                self.assertEqual(s.pair[1] == "1", w == "")
                self.assertLess(s.west, s.east)
                add = rules[s.i % len(rules)] if w[:1] == "1" else ""
                self.assertEqual(s.held, max(0, 3*len(w)-5) if add else 0)
                w = w[1:]+add

    def test_split_addresses(self):
        r = scan(self.exe, install("1"), ("0",), 320, split=True)
        self.assertEqual([(s.tick, s.west, s.east) for s in r.samples],
                         [(8, 3, 5), (80, 71, 72), (320, 302, 303)])
        for s in r.samples:
            strip = list(install("1").cone(s.west, s.east, s.tick))[-1]
            self.assertEqual(s.pair, str(strip[0])+str(strip[-1]))

    def test_split_capture_only_on_growth(self):
        r = scan(self.exe, install("11"), ("11",), 1 << 23, 4, split=True)
        self.assertEqual([s.held for s in r.samples], [1, 4, 7, 10])
        self.assertTrue(all(s.pair == "00" for s in r.samples))
