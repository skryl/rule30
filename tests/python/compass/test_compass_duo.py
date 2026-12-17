"""Physical origin flags throughout the complete three-walker path."""
from dataclasses import replace
import unittest

from research.compass.duo import compass_duo as duo
from research.compass_queue.overview.compass_queue import encode, header
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, words


class CompassDuo(unittest.TestCase):
    def run_example(self, rules, word, events, single=False):
        p = Program(rules)
        trial = duo.observe(encode(p, word), len(rules), len(header(p)), events, single)
        duo.validate(p, word, trial)
        self.assertTrue(all(abs(v) <= trial.denominator for v in trial.speeds))
        self.assertTrue(all(0 <= v < trial.denominator for v in trial.part))
        return trial

    def test_physical_gate(self):
        for i in range(8):
            flags = tuple(bool(i >> k & 1) for k in range(3))
            for raw in range(4):
                self.assertEqual(duo.flash(flags, raw), i.bit_count() >= 2 and raw != 2)

    def test_interval_endpoints(self):
        c = 9
        for x in range(-2*c, 2*c+1):
            for v in range(-c, c+1):
                lo, hi = duo.zero_interval(x, v, c, 15)
                brute = [t for t in range(1, 16) if -((-x-v*t)//c) == 0]
                self.assertEqual(list(range(lo, hi+1)), brute)

    def test_halt_and_true_zero(self):
        for w in words(1):
            run = self.run_example(("",), w, len(w)+2)
            self.assertTrue(run.readings[-1].lit)
            self.assertEqual(len(run.readings), w.count("0")+2)
            self.assertFalse(any(r.lit for r in run.readings[:w.count("0")]))

    def test_two_positive_ticks_on_empty(self):
        run = self.run_example(("",)*6, "", 2)
        self.assertEqual([r.tick for r in run.readings if r.lit], [11271, 93191])
        self.assertEqual([e.args[1] for e in run.commands], [0, None])

    def test_nonempty_capture(self):
        run = self.run_example(("0",), "1", 2)
        self.assertEqual([e.tick for e in run.commands], [196173, 523859])
        self.assertEqual([r.tick for r in run.readings], [523859])
        self.assertFalse(run.readings[0].lit)
        self.assertIn(-8934, run.speeds)
        self.assertIn(191, run.speeds)

    def test_single_tick_guard(self):
        for rules, word, count in ((("",), "0", 3), (("0",), "1", 1)):
            fast = self.run_example(rules, word, count)
            slow = self.run_example(rules, word, count, single=True)
            self.assertEqual(fast.site, slow.site)
            self.assertEqual(fast.part, slow.part)
            self.assertEqual(fast.readings, slow.readings)
            self.assertEqual(fast.events, slow.events)
            self.assertEqual(fast.strip.samples, slow.strip.samples)

    def test_false_positive(self):
        run = self.run_example(("",), "0", 3)
        run.readings[0] = replace(run.readings[0], raw=3)
        with self.assertRaises(AssertionError):
            duo.validate(Program(("",)), "0", run)

    def test_budgets(self):
        for dims in ((0, 1, 1), (1, 1, 0), (2, 3, 1)):
            with self.assertRaises(ValueError):
                duo.observe(None, *dims)
        p = Program(("1",))
        with self.assertRaises(TimeoutError):
            duo.observe(encode(p, "1"), 1, len(header(p)), 1, limit=1000)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for a native cross-check")
    def test_native(self):
        p = Program(("",))
        trial = self.run_example(p.rules, "01", 4)
        self.assertNotEqual(duo.verify(p, "01", trial), "python")


if __name__ == "__main__":
    unittest.main()
