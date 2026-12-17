import unittest
from pathlib import Path

from research.double_relay.watch_beat.double_relay_watch_beat import first_break
from research.double_tape_pent.tag.double_tape_pent_tag import (Geometry, MAPS, PROGRAM, TICKS, WORDS, install,
                                 replay, start)

ROOT = Path(__file__).resolve().parents[1]
FAST = all((ROOT/name).is_file() for name in ("orbit_fast", "preload_fast"))


class PentTag(unittest.TestCase):
    def test_closed(self):
        for i, mapping in enumerate(MAPS):
            for w, q in zip(WORDS[i], mapping):
                popped = w[1:]+(PROGRAM.rules[i] if w.startswith("1") else "")
                self.assertEqual(WORDS[(i+1) % 4][q], popped)
        for w, n in (("00", 2), ("10", 3), ("11", 4), ("01", None)):
            states = list(PROGRAM.states(w, 400))
            self.assertEqual(WORDS[0][start(w)], w)
            if n is None:
                self.assertEqual(states[::4], [(0, "01")]*101)
            else:
                self.assertEqual((len(states)-1, states[-1][1]), (n, ""))

    def test_dimensions(self):
        g = Geometry()
        self.assertEqual((g.age, g.pin, g.date), (26264, 227685, 481629))
        self.assertEqual(g.edit(0), (13132, g.pin))
        for bad in (0, 1.5, -1, True):
            with self.assertRaises(ValueError):
                Geometry(bad)
        for bad in ("", "0", "001", "1x"):
            with self.assertRaises(ValueError):
                start(bad)
        for bad in (-1, 1, True):
            with self.assertRaises(ValueError):
                g.edit(bad)
        with self.assertRaises(ValueError):
            replay("11", edit=0)

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast for the physical replay")
    def test_physical(self):
        g = Geometry()
        a, b = install("01"), install("11")
        self.assertEqual((a.start, a.left, a.right), (b.start, b.left, b.right))
        self.assertEqual(a.start+len(a.data), g.pin+46)
        self.assertEqual([j for j, (x, y) in enumerate(zip(a.data, b.data), a.start)
                          if x != y], [g.pin])
        for word in ("00", "10", "11", "01"):
            run = replay(word)
            states = [w for _, w in PROGRAM.states(word, 4)]
            self.assertEqual(run.residuals, tuple(states+[""]*(5-len(states))))
            self.assertEqual(run.first_pair_end, None if word == "01" else g.date+1)
            self.assertEqual(run.pins[-1], "0" if word == "01" else "1")

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast for the physical replay")
    def test_edited_column(self):
        g = Geometry()
        raw = replay("01", full=True)
        edit = replay("01", edit=0, full=True)
        self.assertEqual(raw.labels, (0, 0, 4, 4, 0))
        self.assertEqual(edit.labels, (0, 0, 4, 3, 3))
        self.assertEqual(raw.pins[:3], "001")
        self.assertEqual(edit.pins[:3], "001")
        self.assertEqual(raw.column, ("01111011111"*len(raw.column))[:len(raw.column)])
        self.assertEqual(edit.column[:g.date+1], raw.column[:g.date+1])
        self.assertEqual((first_break(edit.column), edit.first_pair_end), (g.date+1,)*2)

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast for the physical replay")
    def test_second_reuse(self):
        g = Geometry(2)
        self.assertEqual(g.edit(1), (6*TICKS, g.pin))
        self.assertEqual(replay("01", 2, edit=1).residuals,
                         ("01", "1", "1", "001", "01", "1", "1", "", ""))


if __name__ == "__main__":
    unittest.main()
