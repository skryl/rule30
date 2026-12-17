"""Simulation, stationary empty signal and phase-free detector."""

import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_six.hidden_tile_holly_six import (
    ANCHOR, MARK, PERIOD, RULES, SPATIAL, TAPES, VERTICAL, command, replay, source,
)
from research.general.orbits.orbits import EXE


class Program(unittest.TestCase):
    def test_all_inputs(self):
        for i, tape in enumerate(TAPES):
            states = source(tape, 15)
            self.assertEqual(states[3], states[15])
            for k, (w, v) in enumerate(zip(states, states[1:])):
                result = command(RULES[k % 6])[TAPES.index(w)]
                self.assertEqual(TAPES[result], v)
            stop = (1, 3, None, None, 0, 3, None, None)[i]
            if stop is None:
                self.assertEqual(set(states[3:15]), set(TAPES)-{""})
            else:
                self.assertEqual(states.index(""), stop)
        with self.assertRaises(ValueError):
            source("10", 1)

    def test_words(self):
        self.assertEqual(len(SPATIAL), 18447)
        self.assertEqual(len(VERTICAL), 18080)
        self.assertEqual(VERTICAL[MARK-ANCHOR], "0")


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs orbit_fast and preload_fast")
class Orbit(unittest.TestCase):
    def test_same_clock_with_one_generated_miss(self):
        live = replay("111", 4, right="11001")
        halt = replay("101", 4, right="11001")
        self.assertEqual(live.tapes, ("111", "11", "101", "01", "1"))
        self.assertEqual(halt.tapes, ("101", "01", "1", "", ""))
        self.assertEqual(live.alarms, ())
        self.assertEqual(halt.alarms, (3*PERIOD+ANCHOR,))
        mismatches = [k for k, (a, b) in enumerate(zip(live.sensor, halt.sensor)) if a != b]
        self.assertEqual(mismatches, [3*PERIOD+MARK])


if __name__ == "__main__":
    unittest.main()
