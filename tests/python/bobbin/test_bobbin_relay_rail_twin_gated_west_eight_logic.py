"""Live multiplexing and reuse of a computed result on fixed cycles."""

import unittest
from itertools import product

from research.bobbin.relay import bobbin_relay_rail_twin_gated_west_eight_logic as logic
from research.bobbin.relay.bobbin_relay_rail_twin_gated_west_eight_loop import compile_cycle


class LogicTests(unittest.TestCase):
    def test_prefix(self):
        for code in [(4,), (6, 8), logic.MUX]:
            phases = compile_cycle(code, limit=30000)
            self.assertEqual(logic.prefix(code, 5000), tuple(p.bits(5000) for p in phases))

    def test_masks(self):
        self.assertEqual(tuple(m.bit_count() for m in logic.masks()), (41, 31, 45, 4, 9))

    def test_zero(self):
        self.assertEqual(logic.check_cycle(61, "python"), ("python", 8, 8, 3294))

    def test_wires(self):
        for a, b, c in product(range(2), repeat=3):
            w = logic.mux_word(a, b, c, 517)
            _, s = logic.replay(logic.CLOCK, w, 4, "python")
            self.assertEqual((s[2] & 1, logic.bit(s[2], 4), logic.bit(s[2], 6)), (a, b, c))
            self.assertEqual(s[3] & 1, b if c else 1-a)

    def test_nand(self):
        for c, d in product(range(2), repeat=2):
            w = logic.nand_word(c, d, 127)
            _, s = logic.replay(logic.CLOCK, w, 4, "python")
            self.assertEqual(s[3] & 255, (86, 159, 182, 183)[c+2*d])
            self.assertEqual(s[4] & 1, 1-(c & d))

    def test_return(self):
        for c, d in product(range(2), repeat=2):
            for tail in (0, (1 << 80)+77):
                words = [logic.check_return(c, d, e, tail, "python")[1] for e in range(2)]
                a, b = words
                self.assertEqual(a[0] ^ b[0], 1 << 35)
                self.assertEqual(a[4] & 127, b[4] & 127)
                self.assertEqual(a[9] & 1, 1)
                self.assertEqual(b[9] & 1, 1-(c & d))

    def test_four(self):
        for c, d, e in product(range(2), repeat=3):
            tail = (1 << 65) + 13
            a, b = [logic.check_four(c, d, e, f, tail, "python")[1] for f in range(2)]
            self.assertEqual(a[0] ^ b[0], 1 << 52)
            for t in (3, 9):
                self.assertEqual(a[t] & 255, b[t] & 255)
            if c and d and e:
                self.assertEqual(a[15] & 255, 224)
                self.assertEqual(b[15] & 255, 192)
                self.assertEqual((a[16] & 1, b[16] & 1), (1, 0))

    def test_fifth(self):
        for c, d, e, f in product(range(2), repeat=4):
            a, b = [logic.check_fifth(c, d, e, f, g, 123, "python")[1] for g in range(2)]
            self.assertEqual(a[0] ^ b[0], 1 << 63)
            self.assertEqual(a[20] & 255, b[20] & 255)
            self.assertEqual((a[22] ^ b[22]) & 1, c & d & e & f)
