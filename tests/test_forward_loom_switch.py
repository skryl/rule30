import unittest
from itertools import product

from research.forward_loom.switch import forward_loom_switch as switch
from research.general.orbits.orbits import cone


class SwitchTest(unittest.TestCase):
    def test_full_transformation_monoid(self):
        self.assertEqual(set(switch.BLOCK), set(product(range(3), repeat=3)))
        for f in switch.BLOCK:
            ops = switch.build([f])
            self.assertEqual(len(ops), 4)
            self.assertEqual(tuple(switch.evaluate(ops, b) for b in range(3)), f)

    def test_west(self):
        for ticks in (0, 1, 2, 11, 12, 89):
            raw = switch.west(ticks, 100)
            for k in reversed(range(1, ticks+1)):
                raw = raw+switch.plate(124-40*k, 2)
                raw = "".join(str(int(a) ^ (int(b) | int(c)))
                              for a, b, c in zip(raw, raw[1:], raw[2:]))
            self.assertEqual(raw, switch.plate(24, 98)+"00")

    def test_upper_only(self):
        rows = [switch.encode("smc", i, through=16500) for i in range(3)]
        self.assertEqual(len({r.data[:-10] for r in rows}), 1)
        self.assertEqual(len({r.data[-10:] for r in rows}), 3)
        self.assertEqual(len({(r.left, r.start) for r in rows}), 1)
        row = switch.encode("", 1)
        self.assertEqual(row.left, switch.LEFT)
        self.assertEqual(cone(row, -2, 18), switch.encode("", 1, through=0).data)

    def test_orbits(self):
        for ops in ("", "s", "c", "m", "mc", "sscc"):
            for b in range(3):
                expected = switch.evaluate(ops, b)
                _, state, first = switch.replay(ops, b, "00100000110010101")
                self.assertEqual(state, expected)
                self.assertEqual(first, 5434*len(ops)+16 if expected == 0 else None)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            switch.encode("c", 3)
        with self.assertRaises(ValueError):
            switch.encode("x", 0)
        with self.assertRaises(ValueError):
            switch.encode("s", 0, through=0)
