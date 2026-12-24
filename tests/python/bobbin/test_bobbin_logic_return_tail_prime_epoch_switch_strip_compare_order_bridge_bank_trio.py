"""Check nonlinear contacts in a raw orbit and the finite phase selector."""

from itertools import product
from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_trio as trio
from research.general.orbits.orbits import EXE


class StripCompareOrderBridgeBankTrioTest(TestCase):
    def test_mark(self):
        for word in product(range(2), repeat=16):
            if not sum(word) % 2:
                continue
            values = word*2
            i = trio.mark(values)
            self.assertLess(i, 16)
            self.assertEqual((values[i], values[i+8]), (1, 0))
            self.assertEqual(sum(values[i:i+16:4]) % 2, 1)
        with self.assertRaises(ValueError):
            trio.mark((0,)*32)

    @skipUnless(EXE.is_file(), "build orbit_fast to replay the registers")
    def test_earlier_write(self):
        link = trio.trace(trio.relay.inputs(1, 1, counts=True), 1, 1)
        self.assertEqual((link.gate, link.first, link.delay), (214124, 3977, 8))
        self.assertEqual((link.exception, link.sign), ((1, 0), 0))
        times = [v.time for v in link.visits]
        self.assertEqual(times, list(range(432835, 432899, 4)))
        self.assertEqual({(*v.pair, v.old) for v in link.visits[:8]},
                         set(product(range(2), repeat=3)))
        for v in link.visits:
            a, b = v.pair
            self.assertEqual(v.new, v.old ^ (a & (1-b)))
