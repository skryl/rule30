import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest

from research.general.rule30.rule30 import words
from research.track_chime.ribbon.track_chime_ribbon import compile_runner, install, pack, replay, scan
from research.track_chime.twins.track_chime_twins import classify


class PatchTest(unittest.TestCase):
    def test_shape(self):
        self.assertEqual((install("").start, install("").data), (1, "1"))
        self.assertEqual((install("1").start, install("1").data), (-2, "101"))
        self.assertEqual((install("0").start, install("0").data), (-4, "10101"))
        self.assertEqual(len({install(w) for w in words(4)}), 31)

    def test_unshifted_first_pair(self):
        for word in words(2):
            row = install(word)
            age = 1+pack(word)
            cone = list(row.cone(-1, 0, age))
            self.assertEqual({r[-1] for r in cone[:-1]}, {row[0]})
            self.assertNotEqual(cone[-1][-1], row[0])
            self.assertEqual(classify("".join(map(str, cone[-1]))), word[:1] or "E")


@unittest.skipUnless(shutil.which(os.getenv("CXX", "c++")), "C++ compiler required")
class RibbonTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.exe = Path(tmp.name)/"ribbon"
        compile_runner(cls.exe)

    def test_controller(self):
        traces = replay(self.exe)
        self.assertEqual([r.status for r in traces], ["empty", "command limit", "empty", "empty"])
        self.assertEqual(["".join(classify(s.pair) for s in r.samples) for r in traces],
                         ["10E", "111111", "110E", "011E"])
        self.assertEqual([(s.tick, s.east, s.pair) for s in traces[0].samples],
                         [(8, 4, "00"), (80, 72, "10"), (320, 303, "01")])
        for r in traces:
            self.assertTrue(all(s.attempt == 1 and not s.probe for s in r.samples))
            for a, b in zip(r.samples, r.samples[1:]):
                self.assertLessEqual(abs(a.east-b.east)+1, b.tick-a.tick)
            for s in r.samples:
                d, h = r.stations[s.i]
                self.assertLess(3*8**s.i+h, s.tick)
                self.assertEqual(s.east, 3+s.tick-r.wake-d)

    def test_scalar_and_dispatch(self):
        jobs = [(("",), w) for w in words(4)]
        a = replay(self.exe, jobs=jobs)
        b = replay(self.exe, backend="scalar", jobs=jobs)
        for (_, word), r, scalar in zip(jobs, a, b):
            self.assertEqual(r.wake, 1+pack(word))
            self.assertEqual(r.epochs, len(word))
            self.assertEqual(r.status, "empty")
            self.assertEqual(r.stations, scalar.stations)
            self.assertEqual(r.samples, scalar.samples)
            self.assertEqual(len(r.samples), len(word)+1)

    def test_limit(self):
        for t, wake, size in [(0, None, 0), (3, None, 0), (4, 4, 0),
                              (8, 4, 1), (79, 4, 1), (80, 4, 2)]:
            r = scan(self.exe, install("1"), ("0",), t)
            self.assertEqual((r.wake, len(r.samples), r.status), (wake, size, "tick limit"))

    def test_full_rule30_cones(self):
        for w in ("", "1", "0", "10", "11"):
            row = install(w)
            r = scan(self.exe, row, ("",), 512)
            for s in r.samples:
                raw = list(row.cone(s.east-1, s.east, s.tick))[-1]
                self.assertEqual(s.pair, "".join(map(str, raw)))
            for i, (d, h) in enumerate(r.stations):
                f = 8**i
                p = row.start+2*f
                self.assertEqual(list(row.cone(p-d, p-1, 2*f))[-1], (1,)+(0,)*(d-1))
                for j in range(h+1):
                    a = row.start+3*f+j-d+1
                    self.assertEqual(list(row.cone(a, a, 3*f+j))[-1], (int(j == h),))
