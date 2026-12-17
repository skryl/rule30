from itertools import product
import unittest

from research.track.brake.track_brake import (
    board, clock, decode, depth, intervention, pitch, place, replay,
)
from research.track.signal.track_signal import encode


class BrakeTests(unittest.TestCase):
    def test_layout(self):
        w, d = "011001110011", 2
        row = board(w, d)
        zeros = board("0"*len(w), d)
        self.assertEqual(len(row.data), 12*len(w)*pitch(d))
        self.assertEqual((row[-1], row[len(row.data)]), (0, 0))
        changed = {j for j, (a, b) in enumerate(zip(row.data, zeros.data)) if a != b}
        self.assertEqual(changed, {place(d, i, r) for i, a in enumerate(w)
                                   if a == "1" for r in (2, 3)})

    def test_every_short_word(self):
        for n, d in [(0, 2), (1, 0), (2, 1), (3, 0), (4, 2)]:
            for w in map("".join, product("01", repeat=n)):
                visits = replay(w, d, payload="11001", backend="python")
                self.assertEqual(visits[-1].tick, clock(2*d+2))
                self.assertEqual(visits[-1].tape, encode(w[::2**(d+1)]))
                for k, v in enumerate(visits):
                    self.assertEqual([i for i, slot in enumerate(v.slots) if slot],
                                     list(range(0, n, 1 << (k//2))))

    def test_all_initial_sweeps(self):
        w = "1001011000110101"
        visits = replay(w, 4, backend="python")
        self.assertEqual([len(v.tape) for v in visits],
                         [128, 192, 64, 96, 32, 48, 16, 24, 8, 12, 8])
        self.assertEqual((visits[-1].pops, visits[-1].cursor), (620, 4))
        for i in range(len(w)):
            for k in range(2*depth(i, 5)+2, 11):
                self.assertEqual(visits[k].slots[i], "")

    def test_carrier_cuts(self):
        for w in ("0101", "1010"):
            for k in range(6):
                normal, test = intervention(w, 2, 0, k, backend="python")
                self.assertEqual(normal, ("110", "101")[::1-2*(k % 2)])
                self.assertEqual(test, (normal[0], "000"))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay("010", 1)
        with self.assertRaises(ValueError):
            board("011", -1)
        with self.assertRaises(ValueError):
            decode(["0"*37])
        with self.assertRaises(ValueError):
            intervention("1100", 2, 1, 1)


if __name__ == "__main__":
    unittest.main()
