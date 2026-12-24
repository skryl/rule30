"""Finite cross-checks of the short front and direct flight offsets."""

from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_triple_fan as fan


class StripCompareOrderBridgeBankForkTripleFanTest(TestCase):
    def test_phase_rows(self):
        windows = [(t, -t, 70) for t in range(0, 32, 4)]
        _, data = fan.bank.sample(fan.fork.row(0, 0, 0), windows, "python")
        for r, s, extra in fan.fork.TRIPLES:
            row = fan.row(r, s, extra)
            self.assertEqual(row.data.ljust(70, "0"), data[r+2*s+4*extra])
            self.assertLessEqual(len(row.data), 38+32*extra)
        with self.assertRaises(ValueError):
            fan.row(2, 0)

    def test_gate_words(self):
        _, picks = fan.grid()
        self.assertEqual(fan.grid(backend="python")[1], picks)
        self.assertEqual(len(picks), 32)
        for offsets in picks.values():
            self.assertEqual(len(set(offsets)), 16)
            self.assertTrue(all(0 <= d < 96 for d in offsets))
        # Pulse table 1011 in input order, low bit first.
        self.assertEqual(picks[401, 1][0b1101], 2)
        self.assertEqual(picks[401, 1][0b0010], 1)

    def test_initial_flight(self):
        for r, s, extra in fan.fork.TRIPLES:
            _, recorded = fan.first(r, s, extra)
            self.assertEqual(fan.first(r, s, extra, backend="python")[1], recorded)
            self.assertEqual((recorded.sent, recorded.mask, recorded.old, recorded.new),
                             (r, 0, s, r ^ s))
