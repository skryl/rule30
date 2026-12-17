import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest

from research.general.rule30.rule30 import Row
from research.track_chime.flights.track_chime_flights import JOBS, compile_runner, fly, install, observe, pack, replay


def physical(row, launches):
    # Direct absolute-site reference. No moving-frame update or rank lookup.
    lo, hi = -64, launches+15
    plane = list(row.cone(lo, hi, launches+62))
    result = []
    for n in range(launches):
        for k in range(1, 64):
            left = n+15-k-lo
            a, b = plane[n+k][left:left+2]
            if not a or not b:
                result.append(2*(k-1)+b)
                break
        else:
            raise AssertionError("reference flight left the test cone")
    return bytes(result)


@unittest.skipUnless(shutil.which(os.getenv("CXX", "c++")), "C++ compiler required")
class FlightsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.exe = Path(tmp.name)/"flights"
        compile_runner(cls.exe)

    def test_raw_rows(self):
        rows = [install(t) for t in ("", "1", "0", "10")]
        for row, tape in zip(rows, ("", "1", "0", "10")):
            m = 1+pack(tape)
            ordinary = list(Row("1", 15).cone(15-m, 15+m, m))[-1]
            self.assertEqual(row, Row("".join(map(str, ordinary)), 15-2*m))
        expected = tuple(physical(row, 96) for row in rows)
        for mode in ("scalar", "auto"):
            _, result = fly(self.exe, rows, 96, mode)
            self.assertEqual(result, expected)
        self.assertEqual(observe(("0",), expected[0])[1], "empty")

    def test_external_reader(self):
        _, rows = replay(self.exe)
        self.assertEqual([status for _, status in rows],
                         ["empty", "launch limit", "empty", "empty"])
        self.assertEqual(["".join(a.head for a in events) for events, _ in rows],
                         ["10E", "11111", "110E", "011E"])
        self.assertEqual([v.trial for v in rows[0][0]], [0, 44, 60])
        self.assertEqual([v.reply for v in rows[1][0]], [28, 252, 2044, 16380, 131068])
        self.assertEqual([v.selected for v in rows[2][0]], [344, 348, 380, None])
        self.assertEqual(len({install(w) for _, w in JOBS[:3]}), 1)
        for events, _ in rows:
            for v in events:
                self.assertEqual(v.end == v.tail, v.head == "E")
                if v.head != "E":
                    self.assertLess(v.selected, v.reply)
        self.assertEqual(replay(self.exe, 4096, 3, "scalar")[1], replay(self.exe, 4096, 3)[1])
