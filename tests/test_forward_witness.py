"""Physical origin and two live front cells give the entire alarm."""
import unittest

from research.compass_queue.overview.compass_queue import encode, header
from research.forward.rhythm import forward_rhythm as rhythm
from research.forward.witness import forward_witness as witness
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, words


class ForwardWitness(unittest.TestCase):
    def observe(self, rules, word, bound, **kw):
        p = Program(rules)
        run = witness.observe(encode(p, word), len(rules), len(header(p)), bound, **kw)
        witness.validate(p, word, run)
        self.assertTrue(all(abs(v) <= 512 for v in run.speeds))
        self.assertEqual(len(run.position), 4)
        return run

    def test_early_flash(self):
        run = self.observe(("0",), "1", 4)
        self.assertEqual(run.alarms, [573009])
        self.assertEqual(run.position[witness.WITNESS], 0)
        self.assertEqual([(e.tick, e.args) for e in run.visits],
                         [(532044, (2, False)), (573009, (3, True))])
        self.assertEqual(run.strip.tick, run.alarms[0])
        self.assertEqual(run.rays["front"], run.rays["rear"])

    def test_late_flash(self):
        run = self.observe(("1",), "", 2)
        self.assertEqual(run.alarms, [14023])
        self.assertEqual([e.args for e in run.visits], [(2, False), (0, True)])
        self.assertLess(run.touches[0], run.alarms[0])

    def test_all_words(self):
        for w in words(2):
            run = self.observe(("",), w, len(w)+2)
            self.assertEqual(run.alarms, [run.strip.tick])
            self.assertTrue(all(e.args == (2, False) for e in run.visits[:-1]))

    def test_repeated_writes(self):
        run = self.observe(("1",), "1", 2)
        self.assertEqual(run.visits, [])
        self.assertEqual(run.alarms, [])
        self.assertEqual([shape for tag, shape, _ in run.paths if tag == "back"],
                         ["together", "free"])

    def test_continue_through_both_flashes(self):
        p = Program(("0",))
        trial = self.observe(p.rules, "1", 4, echo=True)
        old = rhythm.observe(encode(p, "1"), len(p.rules), len(header(p)), 4)
        self.assertEqual(trial.events, old.events)
        self.assertEqual(trial.alarms, [573009, 900689])
        self.assertEqual(trial.touches, old.touches)

    def test_single_tick(self):
        fast = self.observe(("",), "0", 3)
        slow = self.observe(("",), "0", 3, single=True)
        self.assertEqual(slow.visits, fast.visits)
        self.assertEqual(slow.paths, fast.paths)
        self.assertEqual(slow.position, fast.position)
        self.assertEqual(slow.strip.samples, fast.strip.samples)

    def test_replay_bound(self):
        run = self.observe(("1",), "", 1)
        self.assertEqual(run.alarms, [])
        self.assertEqual(len(run.visits), 1)
        with self.assertRaises(ValueError):
            witness.observe(None, 1, 1, 0)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the native cross-check")
    def test_direct(self):
        p = Program(("0",))
        run = self.observe(p.rules, "1", 4)
        self.assertNotEqual(witness.verify(p, "1", run), "python")
