"""Reference checks in unshifted physical coordinates for the selector loop."""
from itertools import product
import unittest

from research.general.loop.loop import discover, replay, seed, selected


class LoopTests(unittest.TestCase):
    def test_discover(self):
        self.assertEqual(list(discover()), [("11100", "01")])

    def test_entire_orbit(self):
        for case in product("01", repeat=3):
            bits = "".join(case)
            r, c, d = map(int, bits)
            b = selected(bits)
            for right in ["0", "1", "1011", "1110001"]:
                initial = seed(bits, right)
                self.assertEqual(initial.data, "01"+bits)
                self.assertEqual("".join(str(initial[j]) for j in range(-12, -2)), "1110011100")
                events = list(replay(bits, 22, right))
                self.assertEqual(events[0]["bit"], 1-(r & (c | d)))
                self.assertEqual(events[1]["bit"], b)
                rows = list(initial.cone(-40, 3, 72))
                for e in events:
                    self.assertEqual(e["bit"], rows[e["tick"]][40+e["site"]])
                for k in range(22):
                    j = -2-k
                    s = b ^ (k & 1)
                    t = 6+3*k
                    self.assertEqual(rows[t][40+j-7:40+j+2], (1, 1, 1, 0, 0, 0, 1, s, 1))
                    self.assertEqual(rows[t+1][40+j+1], 1-s)
                    self.assertEqual(rows[t+2][40+j], s)
                    self.assertEqual(rows[t+3][40+j-1], 1-s)

    def test_multiple_interventions(self):
        for case in product("01", repeat=3):
            bits = "".join(case)
            for flips in [set(), {0}, {1, 6, 7, 9}, set(range(11))]:
                trace = list(replay(bits, 11, "10110", flips))
                b = selected(bits)
                for k in range(11):
                    written, reread, stored = trace[2+3*k:5+3*k]
                    self.assertEqual(written["flip"], k in flips)
                    self.assertEqual(written["bit"], 1-b)
                    b = (1-b) ^ (k in flips)
                    self.assertEqual(reread["bit"], 1-b)
                    self.assertEqual(stored["bit"], b)

    def test_invalid(self):
        for bits in ["", "2", "1001", "01", "0.1"]:
            with self.assertRaises(ValueError):
                seed(bits)
        with self.assertRaises(ValueError):
            list(replay("111", 4, "0", [4]))
        with self.assertRaises(ValueError):
            list(replay("111", -1))
