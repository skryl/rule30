import unittest
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_nor as relay


class WriteTests(unittest.TestCase):
    def test_all_initial_triples(self):
        for w, k, b in product((0, 1), repeat=3):
            name, count, bits = relay.replay(w, k, b, 1, "python")
            self.assertEqual(name, "python")
            self.assertEqual(count[0], 2*w + 4*(k ^ (1-w)))
            self.assertEqual(bits, [b, b])

    def test_reject_nonbinary(self):
        with self.assertRaises(ValueError):
            relay.prepare(0, 2, 0)


if __name__ == "__main__":
    unittest.main()
