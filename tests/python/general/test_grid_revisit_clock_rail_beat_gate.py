"""Three samples distinguish a finite result at a single physical site."""

import unittest
from itertools import product

from research.general.grid_revisit import grid_revisit_clock_rail_beat_gate as g


class BeatGate(unittest.TestCase):
    def test_idle(self):
        for t, x in product(range(12), range(60)):
            a, b, c = (g.idle(t, x+j) for j in (-1, 0, 1))
            self.assertEqual(a ^ (b | c), g.idle(t+1, x))
        period = "".join(str(g.idle(t, 0)) for t in range(12))
        self.assertEqual(period, "100010011001")
        self.assertNotIn("101", period*2)
        for w in ("00", "01", "10", "11"):
            self.assertIn(w, period*2)

    @unittest.skipUnless(g.EXE.is_file(), "needs orbit_fast")
    def test_nand(self):
        for m, a, b in product((0, 1, 9), (0, 1), (0, 1)):
            x = g.switch(m, a, b)
            first = 124+60*m
            self.assertEqual([j for j in range(-15, first+73) if x[j] != g.idle(0, j)],
                             [j for j in (first, first+5) if not x[j]])
            self.assertEqual((x[first], x[first+5]), (a, b))
            out = g.nand(m, a, b)
            self.assertEqual(out.rang, not (a and b))
            if out.rang:
                self.assertEqual(out.start, 368+180*m+12*a)
                self.assertEqual(g.sample(x, [(out.start, 4, 1)])[1], [str(1-b)])

    @unittest.skipUnless(g.EXE.is_file() and g.PIN.is_file(), "needs native runners")
    def test_threshold(self):
        for p, a, q in [("", 0, 0), ("", 1, 1), ("E", 0, 2), ("O", 1, 3), ("EE", 0, 4)]:
            for z in range(5):
                with self.subTest(p=p, a=a, z=z):
                    r, row = g.install(p, a, z)
                    self.assertEqual((row.start, row.left, row.right), (-4*r-2, "01", "0"))
                    out = g.watch(row, r+300)
                    self.assertEqual(out.rang, q <= z)
                    if out.rang:
                        self.assertEqual(out.start, 47084+60*((q+1-z % 2)//2))
                    else:
                        _, bits = g.sample(row, [(r+t, -100, 101) for t in (0, 1, 299)])
                        self.assertEqual(bits, ["10"*50+"1"]*3)

    @unittest.skipUnless(g.EXE.is_file() and g.PIN.is_file(), "needs native runners")
    def test_trigger_changes_one_input(self):
        r, x = g.install("~E~O", 0)
        _, y = g.install("~E~O", 1)
        self.assertEqual(sum(a != b for a, b in zip(x.data, y.data, strict=True)), 1)
        self.assertEqual(g.watch(x, r).start, 88364)
        self.assertIsNone(g.watch(y, r+1000).start)

    def test_reject_bad_parameters(self):
        for args in [(-1, 1, 1), (1, 1, 2)]:
            with self.assertRaises(ValueError):
                g.switch(*args)
        with self.assertRaises(ValueError):
            g.install("", 1, -1)


if __name__ == "__main__":
    unittest.main()
