"""All observations on finite installations with a common exterior."""
import unittest

from research.general.lamp_stop import borrow_toggle as toggle, borrow_toggle_read as read
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import words
from research.hidden_tile.restart.hidden_tile_restart import PIN


class Closed(unittest.TestCase):
    def test_prefix_and_end(self):
        for ops in words(2):
            for state in (0, 1):
                row = toggle.install(ops, state, closed=True, east="1101")
                self.assertEqual(row.start, -23-384*len(ops))
                self.assertEqual(row.left, "10")
                self.assertEqual(row.right, "1101")
                self.assertEqual(row[row.start-1], 1)
                self.assertTrue(row.data.endswith(toggle.install(ops, state).data))
                end = 96*len(ops)
                _, raw = sample(row, [(end, -151, 128), (end, -19, 1)], "python")
                self.assertEqual(raw, ["01"*64, str((state+ops.count("1")) % 2)])

    def test_remains_quiet(self):
        for state in (0, 1):
            for script in ("", "H", "F", "R", "RR", "FRF"):
                actual = read.replay(script, state, closed=True, east="1101", extra=80)
                s = state
                bits = str(s)
                marks = []
                for i, op in enumerate(script):
                    if op == "R" and s:
                        marks.append(288*i+96)
                    s ^= op == "F"
                    bits += str(s)
                self.assertEqual(actual.register, bits)
                self.assertEqual(actual.reports, tuple(marks))

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_markers_and_intervention(self):
        script = "FFHFRRFRHF"
        ops = read.instructions(script)
        normal = toggle.install(ops, closed=True)
        opposite = toggle.install(ops, 1, closed=True)
        self.assertEqual(normal.data[:-24], opposite.data[:-24])
        end = 288*len(script)
        _, values = sample(normal, [(t, toggle.REGISTER, 7) for t in range(end+4097)])
        self.assertEqual(tuple(t for t, v in enumerate(values) if v == toggle.WORD),
                         toggle.replay(ops).reports)
        self.assertEqual(read.replay(script, closed=True, extra=4096).reports, (1248, 1536))
        edited = read.replay(script, closed=True, extra=4096, flip=(142, -10))
        self.assertEqual(edited.reports, (2112,))
        self.assertEqual(edited.register[1:], read.replay(script, 1, closed=True).register[1:])
