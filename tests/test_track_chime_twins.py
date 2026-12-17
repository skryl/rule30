import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest

from research.track_chime.flights.track_chime_flights import compile_runner, install
from research.track_chime.stencil.track_chime_stencil import ROOT, Station, calibrate, compile_phase
from research.track_chime.twins.track_chime_twins import appointment, check, classify, lead, replay


class DecodeTest(unittest.TestCase):
    def test_direct_pair(self):
        self.assertEqual([classify(p) for p in ("00", "10", "01", "11")],
                         ["1", "0", "E", "E"])

    def test_second_neighbor(self):
        # Reference result from 2*8**12 ticks. Do not rerun it in every test.
        s = Station(12, 8**12, 86, 0, "000", "100", "001")
        self.assertEqual(lead(s), 1)
        self.assertEqual(appointment(s, 1).delay, 1+4*8**12)


@unittest.skipUnless(shutil.which(os.getenv("CXX", "c++")) and (ROOT/"orbit_fast").exists(),
                     "C++ compiler and make orbit_fast required")
class TwinsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.phase = Path(tmp.name)/"phase"
        cls.flights = Path(tmp.name)/"flights"
        cls.orbit = ROOT/"orbit_fast"
        compile_phase(cls.phase)
        compile_runner(cls.flights)

    def test_four_jobs(self):
        _, rows = replay(self.phase, self.flights, self.orbit)
        self.assertEqual(["".join(v.head for v in row) for row in rows],
                         ["10E", "11111", "110E", "011E"])
        self.assertEqual([v.first_change for v in rows[0]], [1, 3, 0])
        self.assertEqual([v.crossing for v in rows[0]], [1, 3, 7])
        self.assertEqual([(a.tick, a.east, a.pair) for a in rows[0][-1].attempts],
                         [(60, 60, "01"), (316, 316, "01"), (572, 572, "01")])
        self.assertEqual(replay(self.phase, self.flights, self.orbit, 4096, 3, "scalar")[1],
                         replay(self.phase, self.flights, self.orbit, 4096, 3)[1])
        for row in rows:
            for a, b in zip(row, row[1:]):
                self.assertLess(a.attempts[0].tick, b.launch)
                p, q = a.attempts[1], b.attempts[1]
                self.assertLessEqual(abs(p.east-q.east)+1, q.tick-p.tick)
            for item in row:
                self.assertEqual([x.pair[1] == "1" for x in item.attempts],
                                 [item.head == "E"]*3)

    def test_first_twelve_retries(self):
        station = calibrate(self.phase, 0, 0)[0]
        for tape in ("", "1", "0", "011", "101"):
            event, = check(self.orbit, install(tape), [(station, 0)], retries=12)
            self.assertEqual(event.head, tape[:1] or "E")
            self.assertEqual([p.tick for p in event.attempts], list(range(0, 49, 4)))
            self.assertEqual(len({p.pair for p in event.attempts}), 1)
