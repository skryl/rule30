import unittest

from research.general.branches.branch import INVERSE_EXE
from research.forward_loom_bobbin.overview.forward_loom_bobbin import (ANCHOR, P, PERIOD, PHASE, STRIDE, X, Y, Z,
                                 halt, reference, replay, seed, span)
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import packet
from research.general.orbits.orbits import EXE


class BobbinTests(unittest.TestCase):
    def test_source(self):
        for d in range(9):
            h = span(d)
            n = h-1
            self.assertEqual(5*halt(d), 26*n+22)
            self.assertEqual(reference(d, "x", h).left, P*n+Y)
            self.assertEqual(reference(d, "w", h).left, P*n+Z)
            self.assertEqual(reference(d, "x", 8*h).left, P*n+X)
            self.assertEqual(reference(d, "w", halt(d)-1).left, "00000")
            self.assertEqual(reference(d, "w", halt(d)).left, "")
            for tag, bit, expected in (("x", "0", ()), ("w", "1", (ANCHOR+STRIDE*halt(d),))):
                z = reference(d, tag, halt(d)+1)
                self.assertEqual(z.alarms, expected)
                self.assertEqual(z.heads[5*(2*h-1)+3], bit)
                self.assertEqual(z.writes[5*(2*h-1)+3], "" if bit == "0" else "0")
                self.assertEqual(z.writes[5*n+(1 if tag == "x" else 4)], Y if tag == "x" else Z)
                for j in range(h):
                    self.assertEqual(packet(z.phases[7*(h+j)])[7], bit)

    def test_generated_edits(self):
        for d in range(4):
            h = span(d)
            for laps in (0, 1, 3):
                skip = 2*h*laps
                n = skip+halt(d)+2
                original = reference(d, "x", n)
                target = reference(d, "w", n-skip)
                self.assertFalse(original.alarms)
                for age in range(h):
                    k = skip+h+age
                    changed = reference(d, "x", n, k)
                    self.assertEqual(changed.phases[:7*k], original.phases[:7*k])
                    self.assertEqual(changed.phases[7*k:], target.phases[7*(k-skip):])
                    self.assertEqual(changed.heads[5*k:], target.heads[5*(k-skip):])
                    self.assertEqual(changed.writes[5*k:], target.writes[5*(k-skip):])
                    self.assertEqual(changed.alarms, tuple(STRIDE*skip+t for t in target.alarms))

    def test_single_site(self):
        self.assertEqual([j for j, (a, b) in enumerate(zip(seed("x"), seed("w"))) if a != b], [5])
        self.assertTrue(seed("w").startswith(packet(0)))
        self.assertTrue(seed("x").startswith(packet(6)))
        self.assertEqual(packet(PHASE["y"])[:7], packet(PHASE["z"])[:7])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs native replay")
    def test_short(self):
        for tag in ("x", "w"):
            z = replay(0, tag, 2, load=True)
            self.assertEqual(z.ticks, 2*PERIOD+2*STRIDE)
            self.assertFalse(z.alarms)
            self.assertGreater(z.checks, 8192)

    def test_invalid(self):
        for args in ((-1, "x", 1), (0, "y", 1), (0, "w", 12, 10), (0, "x", 0),
                     (0, "x", 12, 1), (0, "x", 12, 12), (0, "x", 50, 18)):
            with self.assertRaises(ValueError):
                reference(*args)


if __name__ == "__main__":
    unittest.main()
