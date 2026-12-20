"""The same 193 cells distinguish ordinary runs from a tick-155 intervention."""

import unittest

from research.general.grid_revisit import grid_revisit_phase_alarm as alarm
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN


class Timing(unittest.TestCase):
    def test_alignment(self):
        for n in range(40):
            for delay, phase in ((0, 18), (4213, 55)):
                dock = alarm.Dock(delay+8650*n, phase+156*n)
                self.assertEqual((dock.phase+dock.deadline) % 34, 18)
                self.assertEqual(dock.seam+dock.deadline, dock.port)
                self.assertGreater(dock.date, dock.deadline+78)

    def test_errors(self):
        with self.assertRaises(ValueError):
            alarm.install("1", "", "1")
        with self.assertRaises(ValueError):
            alarm.replay(flip=True)


@unittest.skipUnless(EXE.is_file() and PIN.is_file(), "needs orbit_fast and hidden_tile_pin")
class Physical(unittest.TestCase):
    def test_continuous(self):
        trial = alarm.replay(scan=True)
        self.assertEqual(trial.reports, (11446,))
        self.assertEqual((trial.input_bit, trial.inverted), (0, 1))
        self.assertIsNone(trial.controller)

    def test_live_control(self):
        source = (0, 0, 1, 1)
        row, dock = alarm.install(source=source)
        other, other_dock = alarm.install(source=(1, 0, 1, 1))
        self.assertEqual(dock, other_dock)
        self.assertEqual((row.left, row.right), ("01", "0"))
        self.assertEqual((dock.seam, dock.date), (43905, 330771))
        self.assertEqual(row.data[:dock.seam-row.start], other.data[:dock.seam-other.start])
        natural = alarm.replay(source=source)
        changed = alarm.replay(source=source, flip=True)
        self.assertEqual((natural.controller, changed.controller), ((0, 0), (0, 1)))
        self.assertEqual((natural.input_bit, changed.input_bit), (0, 1))
        self.assertEqual((natural.reports, changed.reports), ((330771,), ()))


if __name__ == "__main__":
    unittest.main()
