"""Replay live pairs, walk the origin flag and check actual Queue reports."""
import itertools
import unittest

from research.compass_queue.overview.compass_queue import encode, header
from research.forward.bounce import forward_bounce as bounce
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, Row


class ForwardBounce(unittest.TestCase):
    def read(self, rules, word, bound):
        p = Program(rules)
        trial = bounce.observe(encode(p, word), len(rules), len(header(p)), bound)
        bounce.validate(p, word, trial)
        times = [t for t, _, _ in trial.strip.samples]
        self.assertEqual(times, sorted(times))
        self.assertIs(trial.rear.strip, trial.front.strip)
        self.assertEqual(trial.x, 0)
        self.assertEqual(len(trial.front.records), len(trial.front.contacts))
        self.assertEqual(trial.strip.tick, trial.events[-1].finish)
        for step, m in enumerate(trial.motion):
            if step == 2 or step > 2 and (step-2) % 4 == 0:
                self.assertLess(m.start_x, 0)
                self.assertEqual(m.end_x, 0)
                self.assertEqual(m.speed, 16)
            else:
                self.assertIn(m.end, trial.bells)
                self.assertFalse(any(m.start < b < m.end for b in trial.bells))
        return trial

    def test_adjacent_writes(self):
        trial = self.read(("1", "0"), "1", 4)
        self.assertEqual([r.residue for r in trial.front.records], [1, 1, 2, 1, 2, 4])
        self.assertEqual([m.speed for m in trial.motion],
                         [16, -16, 16, 16, -11, 0, 16, 16, -10, 0, 16])
        self.assertEqual([e.value for e in trial.events], [1, 1, 0, None])
        self.assertEqual([e.seen for e in trial.events], [35072, 293120, 2357504, 3143936])
        self.assertEqual([e.reports(1) for e in trial.events], [False, True, False, False])
        self.assertEqual([e.reports(None) for e in trial.events], [False, False, False, True])
        self.assertEqual(len(trial.strip.samples), 16361)
        self.assertEqual(trial.bells, [14592, 30976, 63744, 129280, 260352, 522496,
                                      1046784, 2095360])

    def test_empty_and_short_words(self):
        for length in range(4):
            for bits in itertools.product("01", repeat=length):
                word = "".join(bits)
                trial = self.read(("",), word, length+1)
                self.assertEqual([e.value for e in trial.events], [int(b) for b in word]+[None])
                self.assertEqual(len(trial.bells), 2)
                self.assertEqual([m.speed for m in trial.motion], [16, -16, 16])

    def test_survivor_and_ignored_zero(self):
        trial = self.read(("", "0"), "01", 5)
        self.assertEqual([e.value for e in trial.events], [0, 1, 0, None])
        trial = self.read(("0",), "10", 2)
        self.assertEqual([e.value for e in trial.events], [1, 0])
        self.assertEqual(trial.events[1].seen, trial.events[1].finish)

    def test_empty_appendant_mark(self):
        trial = self.read(("1", ""), "1", 3)
        self.assertTrue(trial.events[1].reports(1))
        self.assertEqual(trial.events[1].finish, trial.events[1].seen)

    def test_multiple_writes(self):
        trial = self.read(("10",), "1", 1)
        self.assertEqual([m.speed for m in trial.motion[-8:]], [16, -11, 0, 16, 16, -10, 0, 16])

    def test_bad_dimensions(self):
        with self.assertRaises(ValueError):
            bounce.observe(Row(""), 2, 1, 1)
        with self.assertRaises(ValueError):
            bounce.observe(Row(""), 1, 1, 0)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the native cross-check")
    def test_unmodified_orbit(self):
        p = Program(("1", "0"))
        t = self.read(p.rules, "1", 4)
        bounce.verify(p, "1", t)
