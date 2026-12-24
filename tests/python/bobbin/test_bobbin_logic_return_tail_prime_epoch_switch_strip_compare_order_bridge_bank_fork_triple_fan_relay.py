"""Cross-check the 32-tick strip and all direct truth-table offsets."""

from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_triple_fan_relay as relay


class StripCompareOrderBridgeBankForkTripleFanRelayTest(TestCase):
    def test_every_row(self):
        data = relay.wave()
        relay.short(data)
        self.assertEqual(relay.WEST+len(data)-1, 92120)
        word = sum(relay.at(data, 0, j) << j for j in range(len(data)))
        mask = (1 << len(data))-1
        for t in range(1, 33):
            word = ((word << 2) ^ (word | (word << 1))) & (mask-3)
            word |= 2*relay.at(data, t, 1)
            self.assertEqual(word, sum(relay.at(data, t, j) << j for j in range(len(data))))

    def test_lookup(self):
        data = relay.wave()
        table = relay.catalog(data)
        self.assertEqual(sum(map(len, table.values())), 2048)
        self.assertEqual(max(map(max, table.values())), 2126)
        for (first, t), offsets in table.items():
            for truth, d in enumerate(offsets):
                for i in range(8):
                    self.assertEqual(relay.at(data, t+d+4*i, first+2*d), (truth >> i) & 1)
