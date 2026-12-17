"""Every physical vote, including both old pending digits, and a full run."""

import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly.hidden_tile_holly import packet
from research.hidden_tile.holly_home.hidden_tile_holly_home import ARRIVE, LAND, load
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.tag_relay.permit.tag_relay_permit import (
    ANCHOR, APPENDANTS, CONTACT, LOOP, MARK, PERIOD, SITE, TAPES,
    board, commands, replay, source,
)


class Source(unittest.TestCase):
    def test_all_visits(self):
        self.assertEqual(source(800), LOOP*100+("1",))
        for n in (0, 1, 5, 42):
            for edit, stop in ((1, 3), (3, 8)):
                k = 8*n+edit
                self.assertEqual(APPENDANTS[edit], "01")
                self.assertEqual(LOOP[edit][1:], "1")
                z = source(8*n+12, flip=k)
                self.assertEqual(z.index(""), 8*n+stop)
                self.assertEqual(z[k+1], "1" if edit == 1 else "101")

    def test_commands(self):
        cards = [commands(a) for a in TAPES]
        self.assertTrue(all(len(c) == len(LAND)+792 for c in cards))
        self.assertEqual(len({c[:len(LAND)+230] for c in cards}), 1)
        self.assertEqual(len(set(cards)), 8)
        self.assertEqual(commands("011001"), commands(""))

    def test_errors(self):
        for kw in ({"turns": 0}, {"turns": 2, "flip": 2},
                   {"turns": 2, "initial": "10"}, {"turns": 1, "appendants": ()},
                   {"turns": 1, "initial": "111"}):
            with self.assertRaises(ValueError):
                source(**kw)
        with self.assertRaises(ValueError):
            commands("x")


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_all_receiver_cases(self):
        # Start at the first packet back from the eastward trip.
        # The launch and alarm are independently exercised below.
        for a in TAPES:
            lower = load(commands(a)[len(LAND):], "", "auto")
            for i, w in enumerate(TAPES):
                x = Row(lower+packet(ARRIVE[i]), 4752-len(lower), right="101101")
                for v in (0, 1):
                    cut = CONTACT-59241
                    flip = None if v == int(w.startswith("1")) else (cut, SITE)
                    _, (raw, result) = sample(x, [(cut, 3372, 9), (10296, 0, 11)], flip=flip)
                    self.assertEqual(raw[7], str(int(w.startswith("1"))))
                    self.assertEqual(raw[5], w.ljust(3, "0")[2])
                    self.assertEqual(raw[8] == "0" or raw[5] == "1" and raw[1] == "0",
                                     w.ljust(3, "0")[1] == "1")
                    z = w[1:]+a*v
                    if len(z) > 3:
                        z = w[1:]
                    self.assertTrue(result.startswith(packet(TAPES.index(z))), (a, w, v, result))

    def test_feedback(self):
        def read(flip=None):
            return replay(5, flip=flip, right="11001")
        normal, stop, force = read(), read(1), read(3)
        self.assertEqual(normal.tapes, LOOP[:6])
        self.assertEqual(normal.amounts, (2, 2, 0, 0, 1))
        self.assertEqual(stop.tapes, ("1", "11", "1", "", "", ""))
        self.assertEqual(force.tapes, ("1", "11", "101", "01", "101", "011"))
        self.assertEqual(stop.alarms, (3*PERIOD+ANCHOR, 4*PERIOD+ANCHOR))
        self.assertEqual(normal.alarms, ())
        self.assertEqual(force.sensor, normal.sensor)
        self.assertEqual([t for t, (a, b) in enumerate(zip(normal.sensor, stop.sensor)) if a != b],
                         [3*PERIOD+MARK, 4*PERIOD+MARK])
        other = board(5, initial="111", right="11001")
        original = board(5, right="11001")
        self.assertEqual(other.start, original.start)
        self.assertEqual(other.data[:-len(packet(TAPES.index("111")))],
                         original.data[:-len(packet(TAPES.index("1")))])


if __name__ == "__main__":
    unittest.main()
