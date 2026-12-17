from itertools import product
from unittest import TestCase

from research.copper.weft.copper_weft import commands, field, interleave, positions, pull, replay
from research.forward_loom.switch.forward_loom_switch import KEY, invert, plate


class TestWeft(TestCase):
    def test_rewind(self):
        for n in (0, 1, 11, 78, 143, 156, 7176):
            self.assertEqual(pull("101001100", n), invert("101001100", n))

    def test_positions(self):
        self.assertEqual(list(positions(4)), [0, 4, 96, 2212, 50880])
        self.assertEqual(interleave("001", "110"), "010110")
        with self.assertRaises(ValueError):
            interleave("", "1")

    def test_disjoint(self):
        base = field("00")
        rows = [field(u) for u in ("10", "01", "11")]
        delta = [{i for i, (x, y) in enumerate(zip(base.data, row.data)) if x != y}
                 for row in rows]
        self.assertTrue(delta[0])
        self.assertTrue(delta[1])
        self.assertFalse(delta[0] & delta[1])
        self.assertEqual(delta[0] | delta[1], delta[2])

    def test_serial_reference(self):
        # Independent inverse of each raw operation on one continuous strip.
        ops = commands(False, "1") + "s"*88 + commands(True, "0")
        raw = ""
        for op in reversed(ops):
            key = KEY[op]
            raw = invert(raw, 78)+plate(124-117, 117-len(key))+key
        self.assertEqual(field("10").data[:-10], raw)

    def test_native(self):
        self.assertEqual(replay("", "", stationary=True)[1:], ([0], 16))
        for a, b in product("01", repeat=2):
            self.assertEqual(replay(a, b)[1], [0, 2*int(a), int(a != b)])
