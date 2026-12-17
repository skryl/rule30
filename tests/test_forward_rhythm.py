"""Queue progress using only persistent probes and origin walkers."""
import unittest

from research.compass_queue.overview.compass_queue import encode, header
from research.forward.rhythm import forward_rhythm as rhythm
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, words


class ForwardRhythm(unittest.TestCase):
    def run_example(self, rules, word, bound, single=False):
        p = Program(rules)
        trial = rhythm.observe(encode(p, word), len(rules), len(header(p)), bound, single)
        rhythm.validate(p, word, trial)
        self.assertTrue(all(abs(v) <= 512 for v in trial.speeds))
        self.assertEqual(len(trial.position), 4)
        return trial

    def test_tentative_zero_and_halt(self):
        for w in words(2):
            trial = self.run_example(("",), w, len(w)+2)
            self.assertEqual([event.args[1] for event in trial.commands],
                             list(map(int, w))+[0, None])
            contact, = trial.touches
            self.assertLessEqual(trial.commands[-2].tick, contact)
            self.assertLess(contact, trial.commands[-1].tick)
            self.assertEqual(len([e for e in trial.events if e.tag == "park"]), 1)

    def test_single_tick_equivalence(self):
        slow = self.run_example(("",), "1", 3, True)
        fast = self.run_example(("",), "1", 3)
        self.assertEqual(slow.events, fast.events)
        self.assertEqual(slow.touches, fast.touches)
        self.assertEqual(slow.position, fast.position)
        self.assertEqual(slow.strip.samples, fast.strip.samples)

    def test_zero_and_near_miss(self):
        trial = self.run_example(("0",), "1", 4)
        self.assertEqual([e.tick for e in trial.commands], [526923, 532044, 573009, 900689])
        self.assertEqual(trial.touches, [573009])
        contacts = [e for e in trial.events if e.tag == "contact" and e.args[0] == "front"]
        # The last two contacts use the same physical pair with different sides.
        self.assertEqual(contacts[-2].front, contacts[-1].front)
        self.assertNotEqual(contacts[-2].args[1], contacts[-1].args[1])
        self.assertIn(512, trial.speeds)

    def test_current_one(self):
        trial = self.run_example(("1",), "1", 1)
        self.assertEqual([e.args[1] for e in trial.events if e.tag == "back"], [1])
        self.assertEqual(trial.touches, [])
        self.assertIn(-413, trial.speeds)

    def test_generated_mark(self):
        trial = self.run_example(("1", ""), "1", 2)
        self.assertEqual([e.args for e in trial.commands], [(0, 1), (1, 1)])
        self.assertEqual(trial.touches, [])

    def test_dimensions(self):
        for size, d, bound in ((1, 1, 0), (0, 1, 1), (2, 3, 1)):
            with self.assertRaises(ValueError):
                rhythm.observe(None, size, d, bound)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the native cross-check")
    def test_direct(self):
        p = Program(("0",))
        trial = self.run_example(p.rules, "1", 4)
        self.assertNotEqual(rhythm.verify(p, "1", trial), "python")
