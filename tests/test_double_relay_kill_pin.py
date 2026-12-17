"""The same raw contact both controls and reveals stationary restart."""
from itertools import product
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay.kill_pin.double_relay_kill_pin import (DRAIN, LABELS, NAND, _code, cycle, install, intervention,
                                   logic, pins, replay, source, start)
from research.general.orbits.orbits import EXE


class Local(unittest.TestCase):
    def test_every_route(self):
        for route in product((None, *LABELS[1:]), repeat=4):
            operations = cycle("10", route)
            self.assertEqual(len(operations), 24)
            for pair, target in zip(LABELS[1:], route):
                q = _code("10", 0, pair)
                for i, op in enumerate(operations):
                    self.assertEqual(q, _code("10", i, pair))
                    self.assertNotEqual(q, 0)
                    q = op[q]
                self.assertEqual(q, _code("01", 0, target))
                states = list(source("01", route).states(start("10", pair), 16))
                self.assertEqual(states[-1], (0, start("01", target) if target else ""))

    def test_all_truth_tables(self):
        for mask in range(16):
            for pair, target in zip(LABELS[1:], logic(mask)):
                expected = "01" if (mask >> int(pair, 2)) & 1 else None
                self.assertEqual(target, expected)

    def test_timing(self):
        self.assertEqual(intervention("1", 0, "contact"), (131979, -303))
        self.assertEqual(intervention("1", 0, "last"), (125417, -301))
        for bad in (-1, 16):
            with self.assertRaises(ValueError):
                logic(bad)
        with self.assertRaises(ValueError):
            cycle("", ("01",))
        with self.assertRaises(ValueError):
            install("1", "", "11", 3)


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_upstream(self):
        for z, bit in (("11", 0), ("01", 1)):
            initial = install("1", "0", z, 22)
            for mode in (None, "last", "contact"):
                y = replay("1", "0", z, 22, DRAIN, flip=mode)
                self.assertEqual(pins(y.written[19])[0], (1-bit) ^ (mode == "last"))
                result = bit ^ (mode is not None)
                self.assertEqual((y.contact[20], y.high[20]), (result, result))
                self.assertEqual(y.station[21], 2*result)
                self.assertEqual(y.events, () if result else (137354, 143920))
            self.assertEqual(initial.row.data[:-82], install("1", "0", "11", 22).row.data[:-82])

    def test_nand(self):
        for z, flip in (("11", None), ("10", None), ("01", None), ("00", None),
                        ("11", "A"), ("11", "B")):
            y = replay("1", "0", z, 21, NAND, flip=flip)
            a, b = (pins(y.written[i])[0] for i in (2, 5))
            self.assertEqual(tuple(map(int, z)), (a ^ (flip == "A"), b ^ (flip == "B")))
            self.assertEqual(y.contact[20], 1-(a & b))
            self.assertEqual(y.events, (137354,) if a and b else ())
            self.assertEqual((pins(y.written[11])[0], pins(y.written[12])[0]), (a, b))
            self.assertEqual(pins(y.written[6])[0] ^ pins(y.written[7])[0], 1)

    def test_later_round(self):
        y = replay("", "", "01", 33, flip="contact", k=1)
        self.assertEqual(y.events, (6566*32+6034,))
        self.assertEqual((y.contact[16], y.contact[32]), (1, 0))


if __name__ == "__main__":
    unittest.main()
