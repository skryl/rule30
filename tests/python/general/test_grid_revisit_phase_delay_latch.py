"""Independent request and data pins, stationary first answers and causal copies."""

import unittest

from research.general.grid_revisit import grid_revisit_phase_delay_latch as latch
from research.general.orbits.orbits import EXE


class Stock(unittest.TestCase):
    def test_layout(self):
        x = latch.install("0000", "0000")
        y = latch.install("1001", "1110")
        z = latch.install("01", "11")
        self.assertEqual((len(x.left), len(x.right)), (40596, 702))
        self.assertEqual((x.left, x.right), (z.left, z.right))
        self.assertEqual(len(y.data), 764+4*702)
        diff = [i for i, (a, b) in enumerate(zip(x.data, y.data)) if a != b]
        self.assertEqual(diff, [1101, 1106, 1803, 2505, 3212])
        for k in range(4):
            self.assertEqual(y.data[latch.query(k)], "1001"[k])
            self.assertEqual(y.data[latch.data(k)], "1110"[k])

    def test_reject(self):
        with self.assertRaises(ValueError):
            latch.install("0", "00")
        with self.assertRaises(ValueError):
            latch.replay("1", "1", count=0)
        with self.assertRaises(ValueError):
            latch.replay("1", "1", count=2, flip=1)


@unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
class Orbit(unittest.TestCase):
    def check(self, f, w, flip=None):
        k = f.index("1")
        result = latch.replay(f, w, count=6, flip=flip)
        self.assertEqual(len(result.visits), 6)
        for n, visit in enumerate(result.visits):
            d = int(w[k]) ^ (flip is not None and n > flip)
            self.assertEqual(visit.tick, 4025+2388*k+1776*n)
            self.assertEqual(visit.site, -216-612*n)
            self.assertEqual(visit.cell, str(d))
            if n != flip:
                self.assertEqual(visit.word, latch.ANSWERS[d])

    def test_first_only(self):
        for payload in ("0", "1"):
            self.check("1", payload)
            self.check("001110", "01"+payload+"110")
            self.check("00000000001", "1001010111"+payload)

    def test_silent(self):
        self.assertFalse(latch.replay("00000", "10101").visits)

    def test_diagnostic(self):
        for payload in ("0", "1"):
            for index in (0, 2, 4):
                self.check("010", "0"+payload+"1", flip=index)


if __name__ == "__main__":
    unittest.main()
