"""A separate READ marker that ignores internal arithmetic."""

import unittest

from research.general.lamp_stop import borrow_toggle_read as read
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN


class Read(unittest.TestCase):
    def test_read_truth_table(self):
        for state in (0, 1):
            result = read.replay("R", state, backend="python")
            self.assertEqual(result.register, str(state)*2)
            self.assertEqual(result.reports, (96,)*state)

    def test_internal_flips(self):
        for state in (0, 1):
            result = read.replay("FFF", state, east="01101", extra=142)
            self.assertFalse(result.reports)
            self.assertEqual(result.register, ("0101", "1010")[state])

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_repeated_reads_and_one_cell_intervention(self):
        script = "FFHFRRFRHF"
        plain = read.replay(script, extra=425)
        edited = read.replay(script, flip=(142, -10), extra=425)
        changed = read.replay(script, 1)
        self.assertEqual(plain.register, "01001110001")
        self.assertEqual(plain.reports, (1248, 1536))
        self.assertEqual(edited.reports, (2112,))
        self.assertEqual(edited.register[1:], changed.register[1:])
        self.assertEqual(edited.reports, changed.reports)

    def test_empty_and_guard(self):
        self.assertFalse(read.replay("", 1).reports)
        with self.assertRaises(ValueError):
            read.replay("A")
        with self.assertRaises(ValueError):
            read.replay("R", extra=-1)
