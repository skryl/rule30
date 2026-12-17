"""Continuously active local alarm on two probes sharing one zero."""
import unittest

from research.compass_queue.overview.compass_queue import encode, header
from research.compass.tally.compass_tally import period
from research.forward.join import forward_join as join
from research.forward.rhythm import forward_rhythm as rhythm
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, words


class ForwardJoin(unittest.TestCase):
    def observe(self, rules, word, limit, **kw):
        p = Program(rules)
        trial = join.observe(encode(p, word), len(rules), len(header(p)), limit, **kw)
        join.validate(p, word, trial)
        self.assertTrue(all(abs(v) <= 512 for v in trial.speeds))
        self.assertEqual(len(trial.position), 4)
        return trial

    def test_header_motion_and_contact(self):
        for d in range(1, 8):
            p = 16*period(d)
            start = 2*period(d)-1
            front, rear = [], []
            for t in range(p+1):
                a, b = join.header_rays(d, t)
                front.append(a+t)
                rear.append(b+t)
                self.assertEqual(a == b, t == p)
            self.assertTrue(all(abs(x-y) <= 1 for x, y in zip(front, front[1:])))
            self.assertEqual(front[start:start+d+1], [d+1+start]*(d+1))
            self.assertEqual(front[-1], rear[-1])

    def test_immediate_exit_on_tentative_zero(self):
        trial = self.observe(("0",), "1", 4)
        self.assertEqual(trial.joint, [join.Joint(64, 62, 1), join.Joint(532049, 532013, 0)])
        self.assertEqual(trial.alarms, [532049])
        self.assertEqual(trial.strip.tick, 532049)
        self.assertEqual(trial.touches, [])
        self.assertEqual([e.args[1] for e in trial.commands], [1, 0])

    def test_rising_contact_clears_next_tick(self):
        trial = self.observe(("",), "1", 3)
        self.assertEqual(trial.joint[-2:],
                         [join.Joint(35628, 35602, 1), join.Joint(35629, 35603, 0)])

    def test_no_writes(self):
        for w in words(2):
            trial = self.observe(("",), w, len(w)+2)
            self.assertEqual(trial.alarms, [trial.strip.tick])
            self.assertEqual(trial.rays["front"], trial.rays["rear"])

    def test_active_one(self):
        trial = self.observe(("1",), "1", 2)
        self.assertEqual(trial.joint, [join.Joint(64, 62, 1)])
        self.assertEqual(trial.alarms, [])

    def test_single_tick(self):
        slow = self.observe(("",), "0", 3, single=True)
        fast = self.observe(("",), "0", 3)
        self.assertEqual(slow.events, fast.events)
        self.assertEqual(slow.position, fast.position)
        self.assertEqual(slow.joint, fast.joint)
        self.assertEqual(slow.strip.samples, fast.strip.samples)

    def test_original_steering(self):
        p = Program(("0",))
        full = self.observe(p.rules, "1", 4, echo=True)
        old = rhythm.observe(encode(p, "1"), 1, len(header(p)), 4)
        self.assertEqual(full.events, old.events)
        self.assertEqual(full.position, old.position)
        self.assertEqual(full.alarms, [532049])
        self.assertEqual(full.strip.tick, 900689)

    def test_replay_bound(self):
        trial = self.observe(("",), "", 1)
        self.assertEqual(trial.alarms, [])
        with self.assertRaises(ValueError):
            join.observe(None, 1, 1, 0)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the native cross-check")
    def test_direct(self):
        p = Program(("0",))
        run = self.observe(p.rules, "1", 4)
        self.assertNotEqual(join.verify(p, "1", run), "python")
