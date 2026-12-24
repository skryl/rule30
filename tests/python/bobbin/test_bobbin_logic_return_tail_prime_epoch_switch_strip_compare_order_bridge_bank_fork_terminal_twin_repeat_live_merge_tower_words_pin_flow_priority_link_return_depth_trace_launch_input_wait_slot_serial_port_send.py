import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait_slot_serial_port_send as send


class TransmissionTests(unittest.TestCase):
    def test_far(self):
        name, a, b = send.pair((1, 0, 0), backend="python")
        self.assertEqual((name, a, b), ("python", (12, 1, 1, None), (8, 0, 0, None)))

    def test_masked(self):
        _, _, row = send.transmit(1, (0, 1, 1), 2, 16, "python")
        self.assertEqual(row, (8, 1, 0, None))

    def test_too_short(self):
        with self.assertRaises(ValueError):
            send.pair((0,), backend="python")


if __name__ == "__main__":
    unittest.main()
