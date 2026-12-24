"""The same higher register accepts either output at the same scheduled ticks."""

from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_shield as shield


class StripCompareOrderBridgeBankShieldTest(TestCase):
    def test_clock(self):
        for i in range(8):
            k, d, phase, sign, records = shield.program(i)
            self.assertEqual((k, d, phase, sign), (118, 1632, 6 if i % 4 == 3 else 7, int(i % 4 < 2)))
            self.assertEqual(records[0][phase] ^ records[1][phase], 1)
            self.assertEqual(records[0][phase+1:], records[1][phase+1:])

    def test_comparison(self):
        for a, b in ((1, 2), (2, 1)):
            case = shield.bank.comparison(a, b)
            _, u, states = shield.replay(case, int(a <= b))
            self.assertEqual(u, 3969)
            self.assertEqual(states, ((1, int(a > b)), (0, int(a <= b))) * 8)

    def test_pin(self):
        for e in (0, 1):
            case = shield.bank.direct(e)
            _, u, states = shield.replay(case, e)
            self.assertEqual(u, 1744)
            self.assertEqual(states, ((0, 1-e), (1, e)) * 8)
            self.assertEqual((u, states), shield.replay(case, e, backend="python")[1:])

    def test_eastern_variants(self):
        for e in (0, 1):
            r, *meta = shield.bank.direct(e)
            for bits in ("1"*87, "100110"*15):
                x = shield.bank.Row(r.data.ljust(32-r.start, "0")+bits, r.start, r.left)
                _, u, states = shield.replay((x, *meta), e)
                self.assertEqual(u, 1744)
                self.assertEqual(set(states), {(0, 1-e), (1, e)})
