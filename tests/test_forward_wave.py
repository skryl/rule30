"""Causal Queue initialization from the cells of westward pulses."""
import unittest

from research.compass_queue.overview.compass_queue import encode, header
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, words
from research.forward.wave.forward_wave import Matcher, Trial, path, source, validate, verify


class ForwardWave(unittest.TestCase):
    def play(self, rules, tape):
        p = Program(rules)
        run = Trial(encode(p, tape), header(p)).play()
        validate(p, tape, run)
        return run

    def test_every_small_tape(self):
        for tape in ["", "0", "1", *words(2)]:
            run = self.play(("",), tape)
            self.assertEqual(sum(e.action == "start" for e in run.events), len(tape)+2)
            self.assertEqual(sum(e.action == "forward" for e in run.events), tape.count("0")+1)
            reads = [e for e in run.events if e.action in ("1", "0", "end")]
            self.assertEqual([e.tint for e in reads], [int(b == "0") for b in tape]+[1, 2])

    def test_both_contact_sides(self):
        run = self.play(("0",), "")
        self.assertEqual(len(run.collisions), 15)
        self.assertEqual(len(list(path(run))), 59)
        self.assertEqual({r & 1 for _, r, _ in run.collisions}, {0, 1})
        self.assertEqual(run.events[-1].tick, 972)
        self.assertEqual(run.events[-1].ray, -27)

    def test_match_and_one_corrupted_reading(self):
        for payload in ("0", "01", "11", "1101"):
            s = source(payload)
            self.assertIn(s.eye-s.rail, (1, 2))
            trace = [int(b) for b in f"{s.pattern:0{s.period}b}"]
            for i in range(s.period):
                eye = Matcher(s)
                changed = trace.copy()
                changed[i] ^= 1
                self.assertFalse(any(eye.feed(b) for b in changed))
            eye = Matcher(s)
            self.assertEqual([i+1 for i, b in enumerate(trace*3) if eye.feed(b)],
                             [s.period, 2*s.period, 3*s.period])

    def test_sparse_tints(self):
        run = self.play(("1",), "00")
        positions = [e.ray for e in run.events if e.action in ("start", "power")]
        self.assertEqual(positions, sorted(set(positions), reverse=True))
        for e in run.events:
            if e.action in ("1", "0", "end"):
                self.assertEqual(e.tint, sum(r > e.ray for r in run.cells) % 3)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for independent replay")
    def test_native(self):
        run = self.play(("1", "0"), "10")
        name, count = verify(run)
        self.assertNotEqual(name, "python")
        self.assertEqual((len(run.collisions), len(run.cells), count), (985, 11, 2660))
        self.assertEqual((run.events[-1].tick, run.events[-1].ray), (252179, -41))
