"""One generated cell changes the full projected suffix and verdict."""
import unittest

from research.general.lamp_stop import shuttle, switch
from research.general.rule30.rule30 import words


class LampStopSwitch(unittest.TestCase):
    def test_all_local_contexts(self):
        modes = set()
        for w in words(2):
            for j, b in enumerate(w):
                r = switch.replay(w, j, periods=2)
                mode = switch.select(r.cursors[j], b)
                modes.add((r.cursors[j], b, mode))
                self.assertEqual(r.letter_cut[0]-r.cursor_cut[0], 216*mode)
                self.assertEqual(r.cursor_cut[1]-r.letter_cut[1], 110*mode)
                self.assertEqual(r.fresh, "00"+switch.toggle(b))
                self.assertEqual(bool(r.changed), not r.hits)
        self.assertEqual(modes, {("0", "0", 14), ("0", "1", 0),
                                 ("1", "0", 0), ("1", "1", 8)})

    def test_mixed_suffix(self):
        r = switch.replay("01011", 2)
        self.assertEqual((r.cursors, r.inverted), ("10011", "10000"))
        self.assertEqual((r.cursor_cut, r.letter_cut), ((10586, 5287), (13610, 3747)))
        self.assertEqual(r.ordinary, shuttle.source("01011")[3])
        self.assertEqual(r.altered, shuttle.source("01111")[3])
        self.assertEqual((r.hits, r.changed), ((), (20973, 20990, 21007)))

    def test_tape_and_phase_change(self):
        r = switch.replay("01011", 1)
        self.assertEqual(r.cursor_cut, r.letter_cut)
        self.assertEqual(tuple(map(len, (r.ordinary[0], r.altered[0]))), (160, 128))
        self.assertEqual((r.ordinary[1], r.altered[1]), (4, 0))

    def test_bounds(self):
        for w, j in (("", 0), ("10", -1), ("10", 2)):
            with self.assertRaises(ValueError):
                switch.replay(w, j)


if __name__ == "__main__":
    unittest.main()
