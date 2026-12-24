import unittest
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing_nor_mux as mux


class SelectorTests(unittest.TestCase):
    def test_single_pin(self):
        a, b = mux.preset(1, 0, 1, 0), mux.preset(1, 0, 1, 1)
        self.assertNotEqual(a.data[0], b.data[0])
        self.assertEqual(a.data[1:], b.data[1:])

    def test_choice(self):
        for w, k, b, c in product((0, 1), repeat=4):
            t = 16746+8580
            _, bit = mux.sample(mux.preset(w, k, b, c), [(t, t-49, 1)], "python")
            self.assertEqual(int(bit[0]), c ^ (1-(k if w else b)))

    def test_binary(self):
        with self.assertRaises(ValueError):
            mux.preset(1, 0, 1, -1)


if __name__ == "__main__":
    unittest.main()
