"""A single adjacent sensing pair and three reusable origin walkers."""
from dataclasses import replace
import unittest

from research.compass.axle import compass_axle as axle
from research.compass_queue.overview.compass_queue import encode, header
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, words


class CompassAxle(unittest.TestCase):
    def run_example(self, rules, word, events, single=False):
        p = Program(rules)
        trial = axle.observe(encode(p, word), len(rules), len(header(p)), events, single)
        axle.validate(p, word, trial)
        self.assertEqual(len(trial.site), 3)
        self.assertEqual(trial.denominator, 784*trial.strip.p)
        self.assertTrue(all(abs(v) <= trial.denominator for v in trial.speeds))
        self.assertTrue(all(0 <= v < trial.denominator for v in trial.part))
        self.assertEqual(sorted(trial.control.roles), [0, 1, 2])
        return trial

    def test_empty_and_tentative_zero(self):
        for word in words(2):
            trial = self.run_example(("",), word, len(word)+3)
            self.assertEqual([e.args[1] for e in trial.commands], [*map(int, word), 0, None])
            self.assertEqual([e.tick for e in trial.events if e.reports()],
                             [trial.commands[-1].tick])
            self.assertFalse(any(e.tag == "survey" for e in trial.events))

    def test_generated_mark(self):
        trial = self.run_example(("1", ""), "1", 2)
        self.assertEqual([e.tick for e in trial.commands], [1046795, 2095378])
        self.assertEqual([e.tick for e in trial.events if e.reports(1)], [2095378])
        self.assertEqual([e.tick for e in trial.events if e.reports(0)], [2312])
        self.assertFalse(any(e.reports() for e in trial.events))
        self.assertEqual([e.tick for e in trial.events if e.tag == "drop"], [870923, 1021451])

    def test_nonempty_survey(self):
        trial = self.run_example(("0",), "10", 1)
        self.assertEqual(trial.commands[0].tick, 9958993)
        self.assertEqual([e.tick for e in trial.events if e.tag == "lift"], [4847185])
        self.assertEqual([e.args[1] for e in trial.events if e.tag == "read"],
                         [1, 0, 0, None])
        self.assertEqual(sum(e.reports(0) for e in trial.events), 1)
        self.assertFalse(any(e.reports() for e in trial.events))

    def test_tick_equivalence(self):
        fast = self.run_example(("0",), "1", 1)
        slow = self.run_example(("0",), "1", 1, single=True)
        self.assertEqual(fast.events, slow.events)
        self.assertEqual(fast.strip.samples, slow.strip.samples)
        self.assertEqual(fast.site, slow.site)
        self.assertEqual(fast.part, slow.part)
        self.assertEqual(fast.strip.tick, 196173)
        self.assertIn(-512, fast.speeds)

    def test_corrupt_timing(self):
        trial = self.run_example(("0",), "1", 1)
        i = next(i for i, e in enumerate(trial.events) if e.tag == "capture")
        trial.events[i] = replace(trial.events[i], tick=trial.events[i].tick+1)
        with self.assertRaises(AssertionError):
            axle.validate(Program(("0",)), "1", trial)

    def test_budgets(self):
        for dims in ((0, 1, 1), (1, 1, 0), (2, 3, 1)):
            with self.assertRaises(ValueError):
                axle.observe(None, *dims)
        p = Program(("1",))
        with self.assertRaises(TimeoutError):
            axle.observe(encode(p, "1"), 1, len(header(p)), 1, limit=1000)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for a native cross-check")
    def test_raw_samples(self):
        p = Program(("0",))
        trial = self.run_example(p.rules, "1", 2)
        self.assertNotEqual(axle.verify(p, "1", trial), "python")


if __name__ == "__main__":
    unittest.main()
