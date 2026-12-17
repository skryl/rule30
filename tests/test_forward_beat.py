"""A temporal pair transition sampled on successive short handoffs."""
import unittest

from research.compass_queue.overview.compass_queue import encode, header
from research.forward.beat import forward_beat as beat
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, words


class ForwardBeat(unittest.TestCase):
    def observe(self, rules, word, limit, **kw):
        p = Program(rules)
        trial = beat.observe(encode(p, word), len(rules), len(header(p)), limit, **kw)
        beat.validate(p, word, trial)
        self.assertTrue(all(abs(v) <= 512 for v in trial.speeds))
        self.assertEqual(len(trial.position), 4)
        return trial

    def test_three_contact_forms(self):
        seen = set()
        for rules, word in [(("1",), ""), (("",), ""), (("",), "0")]:
            trial = self.observe(rules, word, len(word)+2)
            a, b = trial.probes
            self.assertEqual(trial.touches, [a.tick])
            self.assertEqual(trial.alarms, [b.tick])
            self.assertEqual(b.args, (2, True))
            seen.add(a.args[0])
        self.assertEqual(seen, {0, 1, 3})

    def test_no_write_until_empty(self):
        for word in words(2):
            trial = self.observe(("",), word, len(word)+2)
            self.assertEqual(len(trial.probes), 2)
            self.assertEqual(trial.alarms, [trial.strip.tick])
            self.assertEqual([e.args[1] for e in trial.commands], list(map(int, word))+[0])

    def test_write_same_bits(self):
        trial = self.observe(("0",), "1", 4)
        self.assertEqual([e.args for e in trial.probes], [(2,), (2, False), (3,), (2, True)])
        self.assertEqual(trial.alarms, [589393])
        contacts = [e for e in trial.events if e.tag == "contact" and e.args[0] == "front"]
        self.assertEqual(contacts[-2].front, contacts[-1].front)
        self.assertNotEqual(contacts[-2].args[1], contacts[-1].args[1])

    def test_real_one_continues(self):
        trial = self.observe(("1",), "1", 2)
        self.assertEqual(len(trial.probes), 4)
        self.assertEqual(trial.touches, [])
        self.assertEqual(trial.alarms, [])

    def test_continue_to_echo(self):
        early = self.observe(("0",), "1", 4)
        full = self.observe(("0",), "1", 4, echo=True)
        self.assertEqual(full.probes, early.probes)
        self.assertEqual(full.alarms, early.alarms)
        self.assertEqual(full.events[:len(early.events)], early.events)
        self.assertEqual(full.strip.tick, 900689)
        self.assertLess(early.strip.tick, full.strip.tick)

    def test_single_tick(self):
        slow = self.observe(("",), "1", 3, single=True)
        fast = self.observe(("",), "1", 3)
        self.assertEqual(slow.events, fast.events)
        self.assertEqual(slow.position, fast.position)
        self.assertEqual(slow.probes, fast.probes)
        self.assertEqual(slow.strip.samples, fast.strip.samples)

    def test_replay_cap(self):
        trial = self.observe(("",), "", 1)
        self.assertEqual(trial.probes, [])
        self.assertEqual(trial.alarms, [])
        with self.assertRaises(ValueError):
            beat.observe(None, 1, 1, 0)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the native cross-check")
    def test_direct(self):
        p = Program(("0",))
        trial = self.observe(p.rules, "1", 4)
        self.assertNotEqual(beat.verify(p, "1", trial), "python")
