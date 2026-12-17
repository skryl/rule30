import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.forward_loom.carousel.forward_loom_carousel import (
    GATE, SWEEP, board, date, instructions, interventions, latency, replay, source, update,
)


class CarouselTests(unittest.TestCase):
    def test_widths(self):
        self.assertEqual(len(SWEEP), 504)
        self.assertEqual(len(GATE), 1767)
        for depth in range(3):
            span = 2*depth+1
            self.assertEqual(len(source("1"*span, depth)), latency(depth))
        self.assertEqual(len(list(instructions("00101", 1))), 9562)
        self.assertEqual(date(1, 0), 7756)

    def test_contexts(self):
        for old in map("".join, product("01", repeat=3)):
            for new in map("".join, product("01", repeat=3)):
                edits = tuple(interventions(7756, old, new))
                self.assertEqual(len(edits), sum(a != b for a, b in zip(old, new)))
                self.assertEqual(edits, tuple(sorted(edits)))

    def test_small_orbit(self):
        self.assertEqual(replay("101", 0).second, "1")

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs native replay")
    def test_generated(self):
        t = replay("00101")
        self.assertEqual((t.first, t.second, t.locations), ("111", "0", ((123799, -57131),)))
        self.assertEqual(board("00101").start, -181678)
        for new in map("".join, product("01", repeat=3)):
            q = replay("00101", edit=(0, new))
            self.assertEqual(q.second, update(new))
            self.assertEqual(len(q.edits), new.count("0"))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs native replay")
    def test_next_windows(self):
        raw = "0010100"
        t = replay(raw)
        self.assertEqual(t.first, update(raw))
        self.assertEqual(t.second, update(update(raw)))
        altered = replay(raw, edit=(0, "010"))
        self.assertEqual(altered.second, update("010"+t.first[3:]))

    def test_errors(self):
        for bits in ("", "0", "0010", "1010x"):
            with self.assertRaises(ValueError):
                replay(bits)
        with self.assertRaises(ValueError):
            tuple(interventions(10, "001", "00"))


if __name__ == "__main__":
    unittest.main()
