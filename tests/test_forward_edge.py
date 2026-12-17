"""A real-time marker follows actual Queue writes and stays through pops."""
from dataclasses import replace
import unittest

from research.compass_queue.overview.compass_queue import encode, header
from research.compass.tally.compass_tally import Board
from research.forward.edge import forward_edge as edge
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, words


class ForwardEdge(unittest.TestCase):
    def read(self, rules, word, bound):
        p = Program(rules)
        trial = edge.observe(encode(p, word), len(rules), len(header(p)), bound)
        edge.validate(p, word, trial)
        self.assertEqual(len(trial.bells), 1)
        self.assertEqual(len(trial.marker.ports), len(word)+2+len(trial.writes))
        return trial

    def test_survey_and_park(self):
        for w in words(2):
            trial = self.read(("",), w, 4)
            self.assertEqual([e.value for e in trial.events], [int(b) for b in w]+[None])
            marker = trial.marker.ports[-1]
            self.assertEqual(marker.ray, -Board(0, "0").distance(3*len(w)+1))
            self.assertEqual(marker.kind, "initial")
            self.assertLess(marker.arrival, trial.events[0].start)
            self.assertFalse(any(v >> 2 for v in trial.edge_tail[marker.arrival:]))
            self.assertEqual(trial.turns, [])

    def test_real_zero(self):
        trial = self.read(("0",), "1", 3)
        self.assertEqual([e.value for e in trial.events], [1, 0, None])
        self.assertEqual(trial.writes,
                         [edge.Mark(8779, 19019, 68171, -27, 1, 1, 24140, 24145, -36)])
        self.assertEqual(trial.turns[-1], (trial.writes[0].release, 6))
        self.assertEqual(trial.marker.ports[-1].kind, "zero")

    def test_one_then_mark(self):
        trial = self.read(("1", ""), "1", 2)
        self.assertEqual([e.reports(1) for e in trial.events], [False, True])
        record, = trial.writes
        self.assertEqual(record.new_bit ^ record.old_bit, 1)
        self.assertGreater(record.release, trial.turns[-1][0])
        self.assertLess(record.arrival, trial.events[1].start)
        self.assertEqual(trial.marker.ports[-1].kind, "one")
        self.assertEqual(record.new_ray, trial.marker.ports[-1].ray)

    def test_corrupt_record(self):
        p = Program(("0",))
        trial = self.read(p.rules, "1", 1)
        record, = trial.writes
        trial.writes[0] = replace(record, read=record.read+1)
        with self.assertRaises(AssertionError):
            edge.validate(p, "1", trial)
        trial.writes[0] = record
        trial.edge_tail[record.read] ^= 1 if record.old_ray % 2 else 2
        with self.assertRaises(AssertionError):
            edge.validate(p, "1", trial)

    def test_bad_count(self):
        p = Program(("",))
        with self.assertRaises(ValueError):
            edge.observe(encode(p, ""), 1, 1, 0)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the native cross-check")
    def test_independent_replay(self):
        p = Program(("0",))
        trial = self.read(p.rules, "1", 2)
        self.assertNotEqual(edge.verify(p, "1", trial), "python")
