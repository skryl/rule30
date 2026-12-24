import unittest
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send_swing as swing


class LiveStationTests(unittest.TestCase):
    def test_pair(self):
        for x, high in product((0, 1), repeat=2):
            name, states = swing.replay(x, high, 1, "python")
            self.assertEqual(name, "python")
            self.assertEqual(states, [2*high+x, 2*(high ^ x)+1])

    def test_separation(self):
        row = swing.preset(0, 0)
        self.assertEqual(swing.sweep(row, 524650), [362, 16746, 524650])

    def test_reject_empty_run(self):
        with self.assertRaises(ValueError):
            swing.replay(0, 0, 0)


if __name__ == "__main__":
    unittest.main()
