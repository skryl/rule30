import unittest

from research.compass_queue.overview.compass_queue import body
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, words
from research.track_pair_read.overview.track_pair_read import written
from research.track_pair_read.overview.track_pair_read_serial import mark, proposal
from research.track_pair_read.station.track_pair_read_station import age, choice, epoch, install, read, reference, replay, start


class StationTest(unittest.TestCase):
    def test_choice(self):
        for p in (Program(("",)), Program(("11",)), Program(("0", "1", "110", ""))):
            for z in words(7):
                e = mark(z)-1
                h = proposal(z)
                v = written(p, h)
                d = body(h)-(body(v) << (3*max(0, len(h)-len(v))))
                key = d if len(v) <= len(h) and d >= 0 else None
                self.assertEqual(choice(p, e), key)
                if key is not None:
                    self.assertLessEqual(age(p, key), start(p, e))
                for t in (start(p, e), start(p, e+1)-1):
                    self.assertEqual(epoch(p, t), e)

    def test_observations(self):
        p = Program(("",))
        self.assertEqual(start(p, 0), 64)
        self.assertEqual(choice(p, 0), 0)
        self.assertEqual(replay(p, install(p, ""), 1), [4095])
        self.assertEqual(replay(p, install(p, "1"), 1), [])
        loop = Program(("1",))
        self.assertEqual(replay(loop, install(loop, "1"), 1), [])

    def test_actual_discrepancy(self):
        p = Program(("",))
        s = start(p, 0)
        ref = reference(p, 0)
        for w in ("", "0", "1", "00", "11", "000"):
            x = install(p, w)
            self.assertEqual(x.start, -3*age(p, body(w)))
            self.assertEqual(x.data[0], "1")
            pairs = sample(x, ((t, 0, 2) for t in range(s, 64*s)))[1]
            self.assertEqual(pairs == ref, not w)
        self.assertTrue(any(pair[0] == "1" for pair in ref[:18*s+1]))

    def test_latched_mismatch(self):
        self.assertEqual(read(False, "00", "00", True, False), (True, False))
        self.assertEqual(read(True, "10", "11", False, False), (False, False))
        self.assertEqual(read(False, "00", "00", False, True), (False, False))
        self.assertEqual(read(True, "00", None, True, True), (False, False))
        self.assertEqual(read(False, "11", "11", True, True), (True, True))

    def test_bad_dates(self):
        p = Program(("",))
        for f in (choice, epoch, start):
            with self.assertRaises(ValueError):
                f(p, -1)
