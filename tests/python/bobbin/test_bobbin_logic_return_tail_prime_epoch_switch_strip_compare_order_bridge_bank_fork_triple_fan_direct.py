"""Early phase of the exact 87867 transmission."""

from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_triple_fan_direct as direct


class StripCompareOrderBridgeBankForkTripleFanDirectTest(TestCase):
    def test_input_loading(self):
        frames = [(d, -d, 70) for d in range(0, 32, 4)]
        _, rows = direct.bank.sample(direct.fan.fork.row(0, 0, 0), frames)
        for a, b, z in direct.fan.fork.TRIPLES:
            data = direct.inputs(a, b, z).data
            self.assertEqual(data.ljust(70, "0"), rows[a+2*(1-b)+4*z])
        with self.assertRaises(ValueError):
            direct.inputs(1, 2, 1)
        with self.assertRaises(ValueError):
            direct.run(0, 1, 0, -1)

    def test_latch_chain(self):
        for a, b, z in direct.fan.fork.TRIPLES:
            _, first, modes, latch = direct.short(a, b, z, 749)
            self.assertEqual((first, modes, latch),
                             direct.short(a, b, z, 749, backend="python")[1:])
            self.assertEqual(first.new, modes[0])
            self.assertEqual(modes, (a ^ (1-b), b, b))
            self.assertEqual(latch, (a & (1-b), a ^ (1-b), (1-a) & b, a & b))
