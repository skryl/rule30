from unittest import TestCase

from research.compass_queue.overview.compass_queue import encode
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.track_pair_read.overview.track_pair_read_serial import panel
from research.track_quorum.fast.track_quorum_fast import deadline, replay as serial
from research.track_quorum.fast.track_quorum_raw import Detector, position, replay


class TestRaw(TestCase):
    def test_automaton(self):
        for start in (0, 1):
            for signals, state, hits in [
                ("0101", start, []), ("1011", 1, []),
                ("1101", 0, []), ("0000", 0, [1] if start else []),
            ]:
                detector = Detector(start)
                self.assertEqual([i for i, s in enumerate(signals)
                                  if detector.read(s == "1")], hits)
                self.assertEqual(detector.state, state)

    def test_raw_cones(self):
        prog = Program(("",))
        stop = 52*panel(prog).P
        windows = [(u, position(prog, u), 1) for u in range(stop)]
        for w in ("", "1", "0"):
            row = encode(prog, w, "python")
            _, raw = sample(row, windows, "python")
            self.assertEqual([b for b, hit in replay(prog, row, stop)],
                             [s == "1" for s in raw])

    def test_every_tick(self):
        for rule, w, first in [("", "1", 350177), ("1", "1", None), ("0", "1", None)]:
            p = Program((rule,))
            period = panel(p).P
            row = encode(p, w, "python")
            stops = [period*t+1 for t, (_, hit) in enumerate(serial(p, row, deadline(1)))
                     if hit]
            events = [u for u, (_, hit) in enumerate(replay(p, row, period*deadline(1)))
                      if hit]
            self.assertEqual(events, stops)
            self.assertEqual(events[0] if events else None, first)

    def test_coordinates(self):
        p = Program(("0",))
        self.assertEqual(position(p, 8748993), 8748997)
        with self.assertRaises(ValueError):
            position(p, -1)
