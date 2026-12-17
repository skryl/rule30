from unittest import TestCase

from research.compass_bell.overview.compass_bell import Target
from research.compass.seal.compass_seal import measure, replay, serial
from research.compass.seal_control.compass_seal_control import STRIPE, at, control
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.watch_head.pilot.watch_head_pilot import seed


class SealControlTest(TestCase):
    def test_entire_trace_against_rule30(self):
        # All possible phases. Compare the two actual edges and raw gate
        # every tick over more than three cycles, from full measured rows.
        for s in range(13):
            steps = 42
            bound = 64*s+6+steps
            _, windows = sample(seed(s), [(t, -bound, 2*bound+144) for t in range(steps+1)])
            seen = [measure(row, -bound) for row in windows]
            self.assertEqual(seen, list(control(s, steps)))
            self.assertEqual(seen, [at(s, t) for t in range(steps+1)])
            if not s:
                self.assertEqual("".join(str(int(q.bit)) for q in seen[:39]), STRIPE*3)

    def test_packed_empty(self):
        p = Target(Program(("",)), 0)
        s = serial(p, "", "")
        ticks = [0, 1, 2, 97]
        _, observations = replay(p, "", ticks, full=True)
        views = [v for t, v in enumerate(control(s, 97)) if t in ticks]
        self.assertEqual(views, observations)
        self.assertTrue(views[-1].bit)
        self.assertFalse(any(q.alarm() for q in views))

    def test_delayed_command(self):
        p = Target(Program(("1", "", "", "")), 1)
        ticks = [1, 232138298145, 467966448417]
        s = serial(p, "", "1")
        views = [at(s, t) for t in ticks]
        _, observations = replay(p, "1", ticks)
        self.assertEqual(views, observations)
        self.assertEqual([q.alarm() for q in views], [False, False, True])
        self.assertEqual(views[-1].command().tape, "1")
