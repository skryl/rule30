import itertools
import os
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_span.hidden_tile_holly_span import TAPES, controls, replay, source
from research.general.orbits.orbits import EXE


class SpanTests(unittest.TestCase):
    def test_all_decisions(self):
        for j in range(8):
            bits = f"{j:03b}"
            for ds in itertools.product("01", repeat=3):
                p = controls(ds, 24)
                tapes = source(bits, ds, len(p))
                s = j ^ 1
                marked = []
                for k, f in enumerate(p):
                    marked.append(s == 0)
                    if k >= 21:
                        self.assertEqual(TAPES[(k-21) % 6][s], tapes[k])
                    s = (s*2 % 8) + (f >> s & 1)
                for k in range(len(p)-3):
                    self.assertEqual(marked[k] and marked[k+3], tapes[k] == "")
                self.assertEqual(bool(tapes[-1]), j == 3)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_empty(self):
        r, tapes, starts = replay("000", extra=4)
        self.assertEqual(tapes[3], "")
        self.assertEqual(starts, (209576,))
        self.assertEqual(r.pins[:3], (0, 0, 0))

    @unittest.skipUnless(os.getenv("SPAN_FULL") == "1", "set SPAN_FULL=1 for a long live run")
    def test_live(self):
        r, tapes, hits = replay("011", "1")
        self.assertEqual(tapes[9], tapes[15])
        self.assertEqual(r.packets[9:], ("011", "110", "101", "010", "100", "001", "011"))
        self.assertEqual(hits, ())


if __name__ == "__main__":
    unittest.main()
