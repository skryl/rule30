"""Two independently varying timers, a conditional write and a physical return."""

from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_loop as loop


class StripCompareLoopTest(TestCase):
    def test_first_ports(self):
        for a, b, d in product((0, 1), repeat=3):
            row = loop.compare.layout(a, b, 1, d, "")
            item = next(loop.walk(row))
            self.assertEqual((item.p, item.q), (a, b))
            self.assertEqual(item.ports, f"{a ^ b}{b | d}")
            self.assertEqual(item.write, f"{a}{a}" if b else f"{d}{d ^ a}")

    def test_restoration_to_both_branches(self):
        for a, b in ((0, 0), (0, 4), (5, 0), (1, 1), (4, 7), (8, 3)):
            for d in range(2):
                v = ("", "001", "100010", "1010101")[(a+b+d) % 4]
                _, steps, size = loop.replay(a, b, d, v)
                self.assertEqual(len(steps), 1+max(a, b))
                self.assertEqual((steps[-1].tick, steps[-1].site), (32*a+16*b, 16*(b-a)))
                self.assertEqual(size, len(v)+48*a+24*b)
                self.assertEqual(steps[-1].write, str(d)*2)
                cross = steps[min(a, b)]
                self.assertEqual((cross.tick, cross.site), (48*min(a, b), 0))
                self.assertEqual((cross.p, cross.q), (b < a, a < b))
                self.assertEqual(int(cross.write[0]), 0 if a < b else d)

    def test_native_delayed_both_directions(self):
        for a, b in ((28, 57), (49, 26)):
            _, steps, _ = loop.replay(a, b, 1, "010011")
            moves = [(r.tick-l.tick, r.site-l.site) for l, r in zip(steps, steps[1:])]
            self.assertEqual(moves, [(48, 0)]*min(a, b) + [(32, -16)]*max(a-b, 0)
                             + [(16, 16)]*max(b-a, 0))
