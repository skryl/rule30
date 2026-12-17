"""Detect Queue halt by one front reading on the first armed return."""
import unittest

from research.compass_queue.overview.compass_queue import encode, header
from research.forward.knock import forward_knock as knock
from research.forward.rhythm import forward_rhythm as rhythm
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, words


class ForwardKnock(unittest.TestCase):
    def observe(self, rules, word, bound, **kw):
        p = Program(rules)
        trial = knock.observe(encode(p, word), len(rules), len(header(p)), bound, **kw)
        knock.validate(p, word, trial)
        self.assertTrue(all(abs(v) <= 512 for v in trial.speeds))
        self.assertEqual(len(trial.position), 4)
        return trial

    def test_all_terminal_pairs(self):
        seen = set()
        for rules, w in [(("1",), ""), (("",), ""), (("",), "0")]:
            trial = self.observe(rules, w, len(w)+2)
            arm, gate = trial.checks
            seen.add(gate.args[0])
            self.assertEqual(trial.alarms, [gate.tick])
            self.assertEqual(trial.strip.tick, gate.tick)
            self.assertGreater(gate.tick, arm.tick)
        self.assertEqual(seen, {0, 1, 3})

    def test_empty_production(self):
        for w in words(2):
            trial = self.observe(("",), w, len(w)+2)
            self.assertEqual(len(trial.checks), 2)
            self.assertEqual([e.args[1] for e in trial.commands], list(map(int, w))+[0])

    def test_same_speed(self):
        trial = self.observe(("0",), "1", 4)
        start, arm, gate, back = trial.checks[:4]
        self.assertEqual(start.args, (1, 4096, 0))
        self.assertEqual(gate.args, (2, False, 0, -4096))
        self.assertEqual(back.args[-2:], (4096, 0))
        self.assertLess(arm.tick, gate.tick)
        self.assertEqual(trial.alarms, [835153])

    def test_double_speed_and_restoration(self):
        trial = self.observe(("1", "", ""), "1", 1)
        start, arm, gate, back = trial.checks
        self.assertEqual(start.args, (2, 65536, 0))
        self.assertEqual(gate.args, (2, False, 0, -32768))
        self.assertEqual(back.args[-2:], (65536, 0))
        self.assertIn(-30, trial.speeds)
        self.assertEqual(trial.alarms, [])
        self.assertLess(arm.tick, gate.tick)

    def test_old_commands_unchanged(self):
        p = Program(("0",))
        trial = self.observe(p.rules, "1", 4, echo=True)
        old = rhythm.observe(encode(p, "1"), len(p.rules), len(header(p)), 4)
        self.assertEqual(trial.events, old.events)
        self.assertEqual(trial.position, old.position)
        self.assertEqual(trial.touches, old.touches)
        self.assertLess(trial.alarms[0], old.strip.tick)

    def test_single_tick_equivalence(self):
        slow = self.observe(("",), "0", 3, single=True)
        fast = self.observe(("",), "0", 3)
        self.assertEqual(slow.checks, fast.checks)
        self.assertEqual(slow.position, fast.position)
        self.assertEqual(slow.strip.samples, fast.strip.samples)

    def test_replay_cap(self):
        trial = self.observe(("",), "", 1)
        self.assertEqual(trial.checks, [])
        self.assertEqual(trial.alarms, [])
        with self.assertRaises(ValueError):
            knock.observe(None, 1, 1, 0)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the native cross-check")
    def test_direct(self):
        p = Program(("0",))
        trial = self.observe(p.rules, "1", 4)
        self.assertNotEqual(knock.verify(p, "1", trial), "python")
