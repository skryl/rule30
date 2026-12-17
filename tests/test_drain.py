"""Compare the compiler, binary execution and the original marked table."""

from itertools import product
from pathlib import Path
import shutil
import subprocess
import unittest

from research.compass_bell.overview.compass_bell import Target
from research.general.drain import drain
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, words


def compiler(rules, mark=0, width=None):
    return drain.Compiler(Target(Program(tuple(rules)), mark, width))


class DrainTest(unittest.TestCase):
    def test_generated_one(self):
        c = compiler(("1", ""), 1)
        out = drain.replay(c, "10", 3)
        self.assertEqual([x.word for x in out.visits], ["10", "1", "1"])
        self.assertEqual([x.pop for x in out.visits], [0, 28560, 89462])
        self.assertEqual((out.first_mark, out.terminal, out.pops), (3, 111179, 111180))
        self.assertEqual(out.pops % c.period, 0)

    def test_even_mark_multiplicities(self):
        c = compiler(("",))
        for n in range(1, 18):
            out = drain.replay(c, "1"*n)
            self.assertEqual(out.first_mark, 0)
            self.assertEqual(out.terminal+1, out.pops)
            self.assertEqual(out.counts, tuple(n >> k for k in range((n & -n).bit_length())))
        self.assertEqual(drain.replay(c, "1111").pops, 12040)

    def test_empty_source_does_not_fire(self):
        c = compiler(("",))
        for word in ["", "0", "00"]:
            out = drain.replay(c, word, 4)
            self.assertEqual([x.word for x in out.visits], [word, "", "", "", ""])
            self.assertIsNone(out.terminal)
            self.assertIsNone(out.first_mark)
            self.assertFalse(any(out.counts))

    def test_non_power_width(self):
        c = compiler(("001", "1", ""), 2, 5)
        self.assertEqual(c.growth, 8)
        out = drain.replay(c, "1", 2)
        self.assertEqual(out.visits[1].clocks, 8)
        self.assertEqual(out.visits[1].word, "001")
        self.assertIsNone(out.terminal)

    def test_single_pop_interpreter(self):
        for c, word in [(compiler(("",)), "1111"), (compiler(("1", ""), 1), "1"),
                        (compiler(("1", ""), 1), "0")]:
            out = drain.replay(c, word, 2)
            pulses, singletons = [], []
            for i, (phase, v) in enumerate(c.program.states(c.seed(word), out.pops)):
                if v == "1":
                    singletons.append(i)
                if phase+1 == c.period and v.startswith("1"):
                    pulses.append(i)
            self.assertEqual((i, phase, not v), (out.pops, out.pops % c.period, out.terminal is not None))
            self.assertEqual(singletons, pulses)
            self.assertEqual(pulses, [] if out.terminal is None else [out.terminal])

    def test_every_short_table(self):
        for rules in product(words(1), repeat=2):
            for mark in range(2):
                c = compiler(rules, mark)
                for w in words(3):
                    out = drain.replay(c, w, 2)
                    phase, v, step = 0, w, 0
                    hits = []
                    for _ in range(2):
                        for _ in range(len(v)):
                            if phase == mark and v[0] == "1":
                                hits.append(step)
                            v = v[1:]+(rules[phase] if v.startswith("1") else "")
                            step += 1
                            phase = 1-phase
                    self.assertEqual(out.first_mark, hits[0] if hits else None)
                    self.assertEqual(out.terminal is not None, bool(hits))

    def test_input_validation(self):
        c = compiler(("1",))
        with self.assertRaises(ValueError):
            c.seed("!")
        with self.assertRaises(ValueError):
            drain.replay(c, "0", -1)
        with self.assertRaises(ValueError):
            compiler(("", ""), 2)

    @unittest.skipUnless(shutil.which("lake") and
                         Path(".lake/build/lib/lean/Rule30/DrainCompiled.olean").is_file(),
                         "build the Lean library for a cross-check")
    def test_lean_table(self):
        c = compiler(("1", ""), 1)
        raw = subprocess.check_output(["lake", "env", "lean", "--run", "tests/DrainReplay.lean"])
        self.assertEqual(raw.decode().splitlines(), [*c.program.rules, c.seed("10")])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for a native cross-check")
    def test_small_terminal_operation(self):
        used, joints = drain.illustration()
        self.assertNotEqual(used, "python")
        self.assertEqual([(e.tick, e.site, e.bit) for e in joints],
                         [(32, 30, 1), (35628, 35602, 1), (35629, 35603, 0)])


if __name__ == "__main__":
    unittest.main()
