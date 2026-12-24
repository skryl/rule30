import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin as pin


class LiteralWrites(unittest.TestCase):
    def test_odd_contact(self):
        _, bias, samples = pin.replay(pin.H+72, "python")
        self.assertEqual(bias, {0: 0, 1: 0})
        for (a, b, v), (old, new, result) in samples.items():
            self.assertEqual(old, v)
            self.assertEqual(new, b ^ (a | v))
            self.assertEqual(result, (b ^ v) if a else (1 ^ new))

    def test_even_contact(self):
        _, bias, samples = pin.replay(pin.H+71, "python")
        self.assertEqual(bias, {0: 1, 1: 0})
        for (a, b, v), (old, new, result) in samples.items():
            self.assertEqual(old, v)
            self.assertEqual(new, (1 ^ b) if a else (1 ^ b ^ v))
            self.assertEqual(result, (b ^ v) if a else (1 ^ new))


if __name__ == "__main__":
    unittest.main()
