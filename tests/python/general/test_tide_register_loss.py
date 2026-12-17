import unittest
from itertools import product

from research.general.tide_register.tide_register import expanded
from research.general.tide_register_loss.tide_register_loss import IDLE, REQUEST, WIDTHS, advance_packet, certificate, replay, visit
from research.general.tide_watch.tide_watch import TONE


class TideRegisterLoss(unittest.TestCase):
    def test_idle_and_fire(self):
        self.assertEqual(f"{IDLE:08b}"[::-1], "10101011")
        self.assertEqual(f"{REQUEST:08b}"[::-1], "00101011")
        states = expanded()[11]
        z = next(iter(states))
        for b in (0, 1):
            self.assertIn(advance_packet(z, IDLE) | (b << 35), states)
        self.assertTrue(all(x >> 27 & 1 for x in states))
        trail = list(certificate())
        self.assertEqual(len(trail), 102)
        self.assertEqual(sum(len(s) for w, s in trail), 376)
        self.assertEqual(trail[0], (35, {advance_packet(z, REQUEST)}))
        self.assertTrue(all(a >= b for a, b in zip(WIDTHS, WIDTHS[1:])))
        self.assertEqual(WIDTHS[22], 32)
        self.assertEqual(WIDTHS[44], 27)
        self.assertEqual({x & 1 for x in trail[-1][1]}, {1})
        self.assertEqual(TONE[(11+101) % 22], "0")

    def test_lost_and_repeated(self):
        _, mark, flips = replay("-"*19+"1"*6)
        self.assertEqual(mark, 904)
        self.assertEqual([p for p in flips if p[0] <= 803], [(803, 33)])
        self.assertTrue(any(803 < t < 904 for t, i in flips))

    def test_loss_patterns(self):
        for suffix in product("-01", repeat=3):
            wire = "".join(suffix)
            _, mark, _ = replay(wire, noise=True)
            expected = visit(wire.index("1"))+101 if "1" in wire else None
            self.assertEqual(mark, expected)
        for wire in ("0-"*19, "0"*16+"-1--0--1", "-1"*12, "1"*22):
            _, mark, _ = replay(wire)
            self.assertEqual(mark is not None, "1" in wire)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay("1x")


if __name__ == "__main__":
    unittest.main()
