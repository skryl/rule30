"""Open-tail certificates, unbounded source layout and repeated timeout handoffs."""

from itertools import product
import unittest

from research.general.lamp_stop import octave_timeout as timeout
from research.general.lamp_stop.octave_timeout_replay import (
    EXE, PIN, fork, install, record, replay, timing,
)


class Timeout(unittest.TestCase):
    def test_module(self):
        self.assertEqual(timeout.lean(), timeout.CHECK.read_text())

    def test_open_tail(self):
        for positive, t in product((False, True), (0, 12, 34)):
            state, extra, proof = timeout.certificate(positive, t)
            self.assertEqual(state, "low" if t == (34 if positive else 0) else "high")
            self.assertGreaterEqual(extra, 6)
            self.assertGreater(proof, 0)

    def test_layout(self):
        self.assertEqual(timing("", ["Z1", "P1", "P"]), 34541)
        for stage in ("", "P2", "l", "ZC"):
            with self.assertRaises(ValueError):
                timing("", [stage])
        self.assertEqual(record("0", 4), fork.record(0))
        self.assertEqual(record("1", 4), fork.record(1))
        self.assertEqual(record("B", 4), fork.record(1))
        self.assertEqual(len(record("A", 4)), 12226)

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_placement(self):
        # No source address or bit enters the inverse initialization.
        a, dock = install("1", "1", ["Z1", "P1", "P"])
        b, other = install("01", "11", ["Z1", "P1", "P"])
        c, _ = install("0", "0", ["Z1", "P1", "P"])
        self.assertEqual(dock, other)
        self.assertEqual(a.start, b.start)
        self.assertEqual(b.start, c.start)
        prefix = len(a.data)-len(fork.install("1", "1").data)
        self.assertEqual(a.data[:prefix], b.data[:prefix])
        self.assertEqual(b.data[:prefix], c.data[:prefix])

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_live_handoff(self):
        stages = ("Z1", "P1", "P")
        for q, w, answer in [("1", "1", True), ("0", "1", False),
                             ("1", "0", False), ("00001", "10111", False)]:
            trace = replay(q, w, stages)
            self.assertEqual(trace.accept, answer)
            self.assertEqual(trace.contacts, (int(not answer), 1, 1, int(not answer)))
            self.assertEqual(trace.probes, ((13197, 388937, int(answer)),
                                            (24119, 385245, int(not answer))))
        for i in (0, 1):
            self.assertFalse(replay("1", "1", stages, flip=i).accept)
            self.assertTrue(replay("1", "0", stages, flip=i).accept)

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_charged_source(self):
        for q, w, positive in [("1", "1", False), ("1", "0", True),
                               ("0", "0", True), ("01", "11", True)]:
            self.assertEqual(replay(q, w, ["P"], initial="0").accept, positive)
            self.assertEqual(replay(q, w, ["Z"], initial="A").accept, not positive)


if __name__ == "__main__":
    unittest.main()
