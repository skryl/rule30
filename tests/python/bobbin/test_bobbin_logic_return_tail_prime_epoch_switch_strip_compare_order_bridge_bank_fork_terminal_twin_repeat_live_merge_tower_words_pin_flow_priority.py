import unittest
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority as priority


class PriorityTests(unittest.TestCase):
    def test_all_short_tapes(self):
        for w in product((None, 0, 1), repeat=3):
            for v in (0, 1):
                _, result = priority.read(w, v, "1111", "python")
                slots = [i for i, b in enumerate(w) if b is not None]
                if not slots:
                    self.assertIsNone(result)
                    continue
                k = min(slots)
                b = w[k]
                self.assertEqual(result, (4*k+5, b, int(v == b), f"{1-(v|b)}{v^b}{v}"))

    def test_parity(self):
        self.assertEqual(priority.parity(4, "python"), ("python", [1]*9))


if __name__ == "__main__":
    unittest.main()
